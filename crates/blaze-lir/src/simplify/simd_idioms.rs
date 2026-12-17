//! SIMD Data-Parallel Idiom Lowering for Apple Silicon / AArch64 NEON:
//!
//! 1. **Byte-Table / LUT Loop Vectorization (`lower_byte_lut_loops`)**: detects counted loops
//!    `for i in init..n` that load `b = src[i]` (`i8`), mask/shift into a 16-byte or 64-byte
//!    immutable data table (`b & 15`, `b & 63`, or `b >> 4`), load `out = lut[idx]`, and
//!    either store `dst[i] = out` (with wraparound-safe runtime alias guards against `src` and
//!    `lut`) or accumulate `acc += zext(out)` / `acc ^= out`. Rewrites into a 4x-unrolled
//!    (64 bytes/iter) NEON `TBL` (`"blaze.neon.tbl16"` / `"blaze.neon.tbl64"`) loop with scalar
//!    tail for `n % 64`.
//! 2. **Widening `i8`/`u8` Dot-Product Vectorization (`lower_dotprod_loops`)**: detects counted
//!    reduction loops `acc += sext(a[i]) * sext(b[i])` or `acc += zext(a[i]) * zext(b[i])` into
//!    `i32` or `i64` accumulators and rewrites into a 4x-unrolled (64 MACs/iter) `FEAT_DotProd`
//!    NEON `SDOT`/`UDOT` (`"blaze.neon.sdot"` / `"blaze.neon.udot"`) loop with 4 independent
//!    `<4 x i32>` accumulators (and overflow-free 16,384-element outer chunking for `i64`),
//!    horizontal `Op::ReduceAdd`, and exact scalar tail.
//! 3. **Branchless Compare-Exchange Sorting Networks (`lower_sorting_networks`)**: canonicalizes
//!    both `Select`-based compare-swap pairs and conditional compare-and-swap CFG diamonds
//!    (`if a > b { swap(a, b) }`) into branchless `Smin`/`Smax` or `Umin`/`Umax` (lowering to
//!    1-cycle CSSC `smin`/`smax` or NEON `smin.4s`/`smax.4s`), plus verified branchless
//!    constant-width builders [`emit_sort4_network`] (5 comparators, depth 3) and
//!    [`emit_sort8_network`] (19 comparators, depth 6).
//! 4. **Hardware `FEAT_CRC32` Reflected-Table Auto-Acceleration (`lower_crc32_table_loops`)**:
//!    detects reflected 256-entry `u32` lookup-table CRC-32 byte loops
//!    (`crc = table[(crc as u8 ^ b) as usize] ^ (crc >> 8)`), proves at runtime that all 256
//!    table entries equal `crc32b(0, i)` (IEEE 802.3 `0xEDB8_8320`) or `crc32cb(0, i)`
//!    (Castagnoli `0x82F6_3B78`), and executes a 4x-unrolled 32 B/iter + 8 B/iter hardware
//!    `crc32x`/`crc32cx` fast path with the original scalar loop as both `< 8` B tail and exact
//!    sound fallback for any non-matching table.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), bounded (Rule 18), explicit
//! allocator only.

use core::alloc::Allocator;


use super::{
    decode::{BoolMode, IntMode::Narrow, const_i64},
    SimplifyError,
    alias::provably_noalias_bases,
    dce::{
        EmitVal, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, dead,
        for_each_use, push_bin_emit, push_br_emit, push_emit_val, push_icmp_emit,
        push_jump_emit, push_mapped_extra, push_unary_emit,
        push_bin, push_br, push_icmp, push_iconst, push_inst,
    },
    at, set_at, to_idx, to_u32,
};
use crate::{
    Block, BlockKind, Flags, Func, IntCond, Op, Scalar, Ty, Value, View,
    builder::{Builder, Full, Param, Sink, Variadic},
    cfg::CfgAnalysis,
    func::{Conv, Ext, IntrinsicId, IntrinsicRec, ParamKind, ParamRec, RefKind, SigRec},
    verify,
};

/// 1-register NEON `tbl.16b` intrinsic: `(tbl: <16 x i8>, idx: <16 x i8>) -> <16 x i8>`.
pub const NEON_TBL16_INTRINSIC: &str = "blaze.neon.tbl16";

/// 4-register NEON `tbl.16b {v0..v3}` intrinsic:
/// `(t0: <16 x i8>, t1: <16 x i8>, t2: <16 x i8>, t3: <16 x i8>, idx: <16 x i8>) -> <16 x i8>`.
pub const NEON_TBL64_INTRINSIC: &str = "blaze.neon.tbl64";

/// `FEAT_DotProd` signed `sdot.4s` intrinsic:
/// `(acc: <4 x i32>, a: <16 x i8>, b: <16 x i8>) -> <4 x i32>`.
pub const NEON_SDOT_INTRINSIC: &str = "blaze.neon.sdot";

/// `FEAT_DotProd` unsigned `udot.4s` intrinsic:
/// `(acc: <4 x i32>, a: <16 x i8>, b: <16 x i8>) -> <4 x i32>`.
pub const NEON_UDOT_INTRINSIC: &str = "blaze.neon.udot";

/// `FEAT_CRC32` IEEE 802.3 byte step (`crc32b wd, wn, wm`): `(crc: i32, byte: i32) -> i32`.
pub const A64_CRC32B_INTRINSIC: &str = "blaze.a64.crc32b";

/// `FEAT_CRC32` IEEE 802.3 64-bit step (`crc32x wd, wn, xm`): `(crc: i32, word: i64) -> i32`.
pub const A64_CRC32X_INTRINSIC: &str = "blaze.a64.crc32x";

/// `FEAT_CRC32` Castagnoli CRC-32C byte step (`crc32cb wd, wn, wm`): `(crc: i32, byte: i32) -> i32`.
pub const A64_CRC32CB_INTRINSIC: &str = "blaze.a64.crc32cb";

/// `FEAT_CRC32` Castagnoli CRC-32C 64-bit step (`crc32cx wd, wn, xm`): `(crc: i32, word: i64) -> i32`.
pub const A64_CRC32CX_INTRINSIC: &str = "blaze.a64.crc32cx";

/// Bounded maximum number of loops transformed per idiom pass in a single function (Rule 18).
const MAX_LOOPS_PER_FUNC: usize = 8;

/// Outer chunk size (elements) for `i64` widening reductions accumulated in `<4 x i32>`.
///
/// 16,384 elements = 256 iterations of 64 bytes:
/// - Signed `i8 * i8`: worst-case total sum is in `[-266_338_304, +268_435_456]`, well inside `i32`.
/// - Unsigned `u8 * u8`: worst-case total sum is `1_065_369_600`, well inside `u32` (and `i32`).
/// - Unsigned `u8` sum (`lut` + `udot` with 1s): worst-case total sum is `4_177_920`, well inside `u32`.
const I64_ACC_CHUNK_ELEMS: u64 = 16_384;

/// Configuration for [`lower_simd_idioms`] (Rule 83: single options struct).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SimdIdiomOpts {
    pub enable_tbl: bool,
    pub enable_dotprod: bool,
    pub enable_sort_net: bool,
    pub enable_crc32: bool,
}

impl SimdIdiomOpts {
    /// Enables all Apple Silicon NEON / `FEAT_DotProd` / `FEAT_CRC32` / CSSC idiom lowerings.
    pub const fn apple_silicon() -> Self {
        Self {
            enable_tbl: true,
            enable_dotprod: true,
            enable_sort_net: true,
            enable_crc32: true,
        }
    }
}

impl Default for SimdIdiomOpts {
    fn default() -> Self {
        Self::apple_silicon()
    }
}

/// Telemetry returned by [`lower_simd_idioms`] and individual idiom passes.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct SimdIdiomStats {
    pub tbl_loops: u32,
    pub dotprod_loops: u32,
    pub sort_swaps_canonicalized: u32,
    /// CRC regions lowered, including unrolled bytes (the driver uses this as a change signal).
    pub crc32_loops: u32,
}

/// Output of [`lower_simd_idioms`] and individual idiom passes.
#[derive(Debug)]
pub struct SimdIdiomOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: SimdIdiomStats,
}

// ============================================================================
// Ratchet-Clean Low-Level Helpers (zero panics, zero `as`, zero unchecked [])
// ============================================================================

#[inline]
fn to_u16(v: usize) -> u16 {
    u16::try_from(v).unwrap_or(u16::MAX)
}

fn push_unary<A: Allocator>(func: &mut Func<A>, op: Op, ty: Ty, a: u32) -> u32 {
    push_inst(func, op, Flags::NONE, ty, a, 0)
}

fn push_load<A: Allocator>(func: &mut Func<A>, ty: Ty, ptr: u32, off: i32, attr: u32) -> u32 {
    let idx = to_u32(func.extra.len());
    func.extra.push(ptr);
    func.extra.push(u32::from_ne_bytes(off.to_ne_bytes()));
    push_inst(func, Op::Load, Flags::NONE, ty, idx, attr)
}

fn push_load_emit<A: Allocator>(
    func: &mut Func<A>,
    ty: Ty,
    ptr: EmitVal,
    off: i32,
    attr: u32,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    let idx = to_u32(func.extra.len());
    push_emit_val(func, ptr, fixups);
    func.extra.push(u32::from_ne_bytes(off.to_ne_bytes()));
    push_inst(func, Op::Load, Flags::NONE, ty, idx, attr)
}

fn push_store<A: Allocator>(func: &mut Func<A>, val: u32, ptr: u32, off: i32, attr: u32) -> u32 {
    let idx = to_u32(func.extra.len());
    func.extra.push(val);
    func.extra.push(ptr);
    func.extra.push(u32::from_ne_bytes(off.to_ne_bytes()));
    push_inst(func, Op::Store, Flags::NONE, Ty::NONE, idx, attr)
}

fn push_jump<A: Allocator>(func: &mut Func<A>, target: u32, args: &[u32]) -> u32 {
    let idx = to_u32(func.extra.len());
    func.extra.push(target);
    func.extra.push(to_u32(args.len()));
    for &arg in args {
        func.extra.push(arg);
    }
    push_inst(func, Op::Jump, Flags::NONE, Ty::NONE, idx, 0)
}

fn push_target_intrinsic<A: Allocator>(
    func: &mut Func<A>,
    id: IntrinsicId,
    ret_ty: Ty,
    args: &[u32],
) -> u32 {
    let idx = to_u32(func.extra.len());
    func.extra.push(id.0);
    func.extra.push(to_u32(args.len()));
    for &arg in args {
        func.extra.push(arg);
    }
    push_inst(func, Op::TargetIntrinsic, Flags::NONE, ret_ty, idx, 0)
}

fn clear_func_code<A: Allocator>(func: &mut Func<A>) {
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();
}

/// Ensures target intrinsic `name` with signature `(params...) -> ret` exists in `func.intrinsics`,
/// preserving canonical CSR tiling of `sigs`/`sig_params` and `intrinsics`/`names`.
fn ensure_intrinsic<A: Allocator>(
    func: &mut Func<A>,
    name: &str,
    params: &[Ty],
    ret: Ty,
) -> IntrinsicId {
    let want = name.as_bytes();
    let want_params_u16 = to_u16(params.len());
    let c_conv = Conv::C.to_byte();
    let no_ext = Ext::None.to_byte();
    let val_kind = ParamKind::Value.to_byte();

    let sig_matches = |sig: SigRec, sig_params: &[ParamRec]| -> bool {
        if sig.conv != c_conv || sig.bits != 0 || sig.params != want_params_u16 || sig.rets != 1 {
            return false;
        }
        let first = to_idx(sig.first);
        let Some(total) = params.len().checked_add(1) else {
            return false;
        };
        let Some(end) = first.checked_add(total) else {
            return false;
        };
        let Some(slice) = sig_params.get(first..end) else {
            return false;
        };
        for (idx, &p_ty) in params.iter().enumerate() {
            let expected = ParamRec { facts: 0, ty: p_ty.0, ext: no_ext, kind: val_kind };
            if slice.get(idx).copied() != Some(expected) {
                return false;
            }
        }
        let expected_ret = ParamRec { facts: 0, ty: ret.0, ext: no_ext, kind: val_kind };
        slice.get(params.len()).copied() == Some(expected_ret)
    };

    for (row, rec) in func.intrinsics.iter().enumerate() {
        let start = to_idx(rec.name_first);
        let Some(end) = start.checked_add(to_idx(rec.name_len)) else {
            continue;
        };
        if func.names.get(start..end) == Some(want)
            && func.sigs.get(to_idx(rec.sig)).is_some_and(|&sig| sig_matches(sig, &func.sig_params))
        {
            return IntrinsicId(to_u32(row));
        }
    }

    let existing_sig = func.sigs.iter().enumerate().find_map(|(r, &s)| {
        sig_matches(s, &func.sig_params).then_some(to_u32(r))
    });
    let sig_row = match existing_sig {
        Some(row) => row,
        None => {
            let first = to_u32(func.sig_params.len());
            for &p_ty in params {
                func.sig_params.push(ParamRec {
                    facts: 0,
                    ty: p_ty.0,
                    ext: no_ext,
                    kind: val_kind,
                });
            }
            func.sig_params.push(ParamRec {
                facts: 0,
                ty: ret.0,
                ext: no_ext,
                kind: val_kind,
            });
            let row = to_u32(func.sigs.len());
            func.sigs.push(SigRec {
                first,
                params: want_params_u16,
                rets: 1,
                conv: c_conv,
                bits: 0,
                pad: [0; 2],
            });
            row
        }
    };

    let name_first = to_u32(func.names.len());
    func.names.extend_from_slice(want);
    let id = to_u32(func.intrinsics.len());
    func.intrinsics.push(IntrinsicRec {
        name_first,
        name_len: to_u32(want.len()),
        sig: sig_row,
    });
    IntrinsicId(id)
}

/// Checks that SSA value `val` is defined in a block dominating `target_blk` (forward references in
/// non-RPO layouts are patched via `ValFixup`).
fn is_ready_invariant(
    inst_block: &[u32],
    cfg: &CfgAnalysis<impl Allocator>,
    val: u32,
    target_blk: u32,
) -> bool {
    let def_blk = at(inst_block, to_idx(val));
    cfg.dominates(def_blk, target_blk)
}

// ============================================================================
// Shared Counted-Loop Header / Latch Analysis (used by Idioms 1 & 2)
// ============================================================================

/// Distinct values defined in a block and used in other blocks. CRC can
/// remap one such value, even when it has multiple outside users.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Escapes {
    None,
    One(u32),
    Multiple,
}

struct CfgInfo<'a, A: Allocator> {
    inst_block: crate::GuardedVec<'a, u32>,
    escapes: crate::GuardedVec<'a, Escapes>,
    cfg: CfgAnalysis<A>,
}

fn build_cfg_info<'a, A: Allocator + Copy>(
    view: &View<'_>,
    alloc: &A,
    wave_alloc: blaze_own::Alloc<'a>,
) -> Result<CfgInfo<'a, A>, SimplifyError> {
    let blocks = view.blocks();
    let len = view.len();
    let mut inst_block = super::scratch_filled(len, 0u32, wave_alloc);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        for inst in view.block(Block(b_u32)) {
            set_at(&mut inst_block, inst, b_u32);
        }
    }
    // Finish the owner map before indexing uses, including forward references.
    let mut escapes = super::scratch_filled(blocks, Escapes::None, wave_alloc);
    for inst in 0..len {
        let user = at(&inst_block, inst);
        let mut invalid_owner = false;
        for_each_use(view, inst, |v| {
            let Some(&owner) = inst_block.get(to_idx(v)) else {
                invalid_owner = true;
                return;
            };
            if owner != user {
                let Some(entry) = escapes.get_mut(to_idx(owner)) else {
                    invalid_owner = true;
                    return;
                };
                *entry = match *entry {
                    Escapes::None => Escapes::One(v),
                    Escapes::One(prev) if prev == v => Escapes::One(v),
                    Escapes::One(_) | Escapes::Multiple => Escapes::Multiple,
                };
            }
        });
        if invalid_owner {
            return Err(SimplifyError::Refused { inst, what: "invalid SIMD operand owner" });
        }
    }
    let cfg = CfgAnalysis::build(view, *alloc);
    Ok(CfgInfo { inst_block, escapes, cfg })
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LoopShape {
    HeaderBody,
    SingleBlock { exit: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LoopIvKind {
    /// Counted `Ty::I64` IV (`iv += 1`, bounded by `bound`).
    Counted,
    /// Running `Ty::PTR` IV (`p0 += 1`, bounded by `bound = end_ptr`), plus optional lockstep `p1 += 1`.
    Pointer {
        sec_ptr_pos: Option<usize>,
        sec_ptr_inst: u32,
        sec_ptr_init: u32,
    },
}

/// Structural header/body/latch skeleton of a counted or pointer-IV byte loop.
#[derive(Clone, Copy)]
struct CountedLoop {
    shape: LoopShape,
    iv_kind: LoopIvKind,
    preheader: u32,
    header: u32,
    body: u32,
    param_count: usize,
    iv_pos: usize,
    iv_inst: u32,
    iv_init: u32,
    bound: u32,
    /// Optional scalar accumulator parameter metadata.
    acc_pos: Option<usize>,
    acc_inst: u32,
    acc_init: u32,
    acc_next: u32,
    acc_ty: Ty,
    single_exit_argc: usize,
    single_exit_args: [u32; 4],
}

#[inline]
fn unwrap_ptr_addr(view: &View<'_>, v: u32) -> u32 {
    let vi = to_idx(v);
    if view.op(vi) == Op::PtrAddr {
        at(view.data, vi)
    } else {
        v
    }
}

/// Strips up to 2 unit-scale `Mul(x, 1)` / `Mul(1, x)` wrappers (e.g. `blaze-build`'s `stride = 1`
/// slice-index offset before egraph folding).
fn unwrap_unit_scale(view: &View<'_>, cfg: &CfgInfo<'_, impl Allocator>, mut v: u32, body: u32) -> u32 {
    for _ in 0..2 {
        let vi = to_idx(v);
        if at(&cfg.inst_block, vi) != body || view.op(vi) != Op::Mul {
            break;
        }
        let mat = to_idx(at(view.data, vi));
        let (l, r) = (at(view.extra, mat), at(view.extra, mat + 1));
        if Narrow.const_u64(view, to_idx(r)) == Some(1) {
            v = l;
        } else if Narrow.const_u64(view, to_idx(l)) == Some(1) {
            v = r;
        } else {
            break;
        }
    }
    v
}

#[inline]
fn is_ptr_step1(view: &View<'_>, cfg: &CfgInfo<'_, impl Allocator>, body: u32, step_v: u32, ptr_iv: u32) -> bool {
    let si = to_idx(step_v);
    if at(&cfg.inst_block, si) != body || view.op(si) != Op::PtrAdd {
        return false;
    }
    let idx = to_idx(at(view.data, si));
    at(view.extra, idx) == ptr_iv && const_i64(view, to_idx(at(view.extra, idx + 1))) == Some(1)
}

#[inline]
fn is_int_step1(view: &View<'_>, cfg: &CfgInfo<'_, impl Allocator>, body: u32, step_v: u32, iv: u32) -> bool {
    let si = to_idx(step_v);
    if at(&cfg.inst_block, si) != body || view.op(si) != Op::Add {
        return false;
    }
    let idx = to_idx(at(view.data, si));
    let (al, ar) = (at(view.extra, idx), at(view.extra, idx + 1));
    (al == iv && Narrow.const_u64(view, to_idx(ar)) == Some(1))
        || (ar == iv && Narrow.const_u64(view, to_idx(al)) == Some(1))
}

/// Matches a counted or pointer-IV byte loop (`HeaderBody` or `SingleBlock`) with 1..=3 params:
/// - Counted `Ty::I64` IV (`iv += 1`, `iv < bound` or `iv != bound` from 0) + optional `acc`.
/// - Pointer `Ty::PTR` IV (`p0 += 1`, `p0 != end` / `p0 < end`) + optional lockstep `p1 += 1` + optional `acc`.
fn match_counted_loop(view: &View<'_>, cfg: &CfgInfo<'_, impl Allocator>, header: u32) -> Option<CountedLoop> {
    if view.block_kind(Block(header)) != BlockKind::Normal {
        return None;
    }
    let &[p0, p1] = cfg.cfg.preds(header) else { return None; };
    let (preheader, body) = if cfg.cfg.dominates(header, p1) && !cfg.cfg.dominates(header, p0) {
        (p0, p1)
    } else if cfg.cfg.dominates(header, p0) && !cfg.cfg.dominates(header, p1) {
        (p1, p0)
    } else {
        return None;
    };
    if preheader == header || preheader == body {
        return None;
    }
    if view.block_kind(Block(body)) != BlockKind::Normal {
        return None;
    }

    // `preheader` must end with `Jump(header, pre_args)`.
    let pre_term = view.terminator(Block(preheader));
    if view.op(pre_term) != Op::Jump {
        return None;
    }
    let pre_at = to_idx(at(view.data, pre_term));
    let h_params = view.params(Block(header));
    let param_count = h_params.len();
    if param_count == 0 || param_count > 3 {
        return None;
    }
    if at(view.extra, pre_at) != header || to_idx(at(view.extra, pre_at + 1)) != param_count {
        return None;
    }

    let h_range = view.block(Block(header));
    let h_term = h_range.end.checked_sub(1)?;
    if view.op(h_term) != Op::Br {
        return None;
    }
    let h_at = to_idx(at(view.data, h_term));
    let raw_cmp_val = at(view.extra, h_at);
    let t_blk = at(view.extra, h_at + 1);
    let t_argc = to_idx(at(view.extra, h_at + 2));
    let f_at = h_at + 3 + t_argc;
    let f_blk = at(view.extra, f_at);
    let f_argc = to_idx(at(view.extra, f_at + 1));

    let (shape, latch_args_at, stay_on_true, single_exit_argc, single_exit_args) = if body == header {
        let mut ex_args = [0u32; 4];
        if t_blk == header && f_blk != header && t_argc == param_count && f_argc <= 4 {
            for k in 0..f_argc {
                set_at(&mut ex_args, k, at(view.extra, f_at + 2 + k));
            }
            (LoopShape::SingleBlock { exit: f_blk }, h_at + 3, true, f_argc, ex_args)
        } else if f_blk == header && t_blk != header && f_argc == param_count && t_argc <= 4 {
            for k in 0..t_argc {
                set_at(&mut ex_args, k, at(view.extra, h_at + 3 + k));
            }
            (LoopShape::SingleBlock { exit: t_blk }, f_at + 2, false, t_argc, ex_args)
        } else {
            return None;
        }
    } else {
        // 2-block `HeaderBody`: `body` has 1 pred (`header`), 0 params, and ends with `Jump(header, latch_args)`.
        if cfg.cfg.preds(body).len() != 1
            || !view.params(Block(body)).is_empty()
        {
            return None;
        }
        let b_term = view.terminator(Block(body));
        if view.op(b_term) != Op::Jump {
            return None;
        }
        let latch_at = to_idx(at(view.data, b_term));
        if at(view.extra, latch_at) != header || to_idx(at(view.extra, latch_at + 1)) != param_count {
            return None;
        }
        // Only allow pure compare/bool/ptr_addr/constant helpers in `header`.
        for inst in h_range.start..h_term {
            if !matches!(
                view.op(inst),
                Op::Param | Op::Icmp | Op::PtrAddr | Op::Not | Op::Xor | Op::Zext | Op::Iconst | Op::IconstWide
            ) {
                return None;
            }
        }
        let body_on_true = if t_blk == body && t_argc == 0 && f_blk != body && f_blk != header {
            true
        } else if f_blk == body && f_argc == 0 && t_blk != body && t_blk != header {
            false
        } else {
            return None;
        };
        (LoopShape::HeaderBody, latch_at + 2, body_on_true, 0, [0u32; 4])
    };

    let (inner_cmp, flipped) = BoolMode::Basic.unwrap_bool_cond(view, raw_cmp_val);
    let stay_cond = stay_on_true ^ flipped;
    let cmp_inst = to_idx(inner_cmp);
    if view.op(cmp_inst) != Op::Icmp {
        return None;
    }
    let cmp_at = to_idx(at(view.data, cmp_inst));
    let cond = IntCond::from_word(at(view.extra, cmp_at))?;
    let cmp_a = at(view.extra, cmp_at + 1);
    let cmp_b = at(view.extra, cmp_at + 2);

    // Try matching the primary IV (counted `Ty::I64` or pointer `Ty::PTR`).
    let mut found_primary: Option<(usize, u32, u32, u32, bool)> = None;
    for pos in 0..param_count {
        let p_idx = h_params.start + pos;
        let p_inst = to_u32(p_idx);
        let p_ty = Ty(at(view.tys, p_idx));
        let p_init = at(view.extra, pre_at + 2 + pos);
        let p_next = at(view.extra, latch_args_at + pos);
        if !is_ready_invariant(&cfg.inst_block, &cfg.cfg, p_init, preheader) {
            continue;
        }
        let cmp_target = match shape {
            LoopShape::HeaderBody => p_inst,
            LoopShape::SingleBlock { .. } => p_next,
        };
        if p_ty == Ty::I64 && is_int_step1(view, cfg, body, p_next, p_inst) {
            let start_zero = Narrow.const_u64(view, to_idx(p_init)) == Some(0);
            let bound_opt = if stay_cond {
                if cmp_a == cmp_target && (cond == IntCond::Ult || (start_zero && cond == IntCond::Ne)) {
                    Some(cmp_b)
                } else if cmp_b == cmp_target && (cond == IntCond::Ugt || (start_zero && cond == IntCond::Ne)) {
                    Some(cmp_a)
                } else {
                    None
                }
            } else if cmp_a == cmp_target && (cond == IntCond::Uge || (start_zero && cond == IntCond::Eq)) {
                Some(cmp_b)
            } else if cmp_b == cmp_target && (cond == IntCond::Ule || (start_zero && cond == IntCond::Eq)) {
                Some(cmp_a)
            } else {
                None
            };
            let Some(bnd) = bound_opt else { continue; };
            if Ty(at(view.tys, to_idx(bnd))) == Ty::I64
                && is_ready_invariant(&cfg.inst_block, &cfg.cfg, bnd, preheader)
            {
                found_primary = Some((pos, p_inst, p_init, bnd, false));
                break;
            }
        } else if p_ty == Ty::PTR && is_ptr_step1(view, cfg, body, p_next, p_inst) {
            let ua = unwrap_ptr_addr(view, cmp_a);
            let ub = unwrap_ptr_addr(view, cmp_b);
            let end_opt = if stay_cond {
                if ua == cmp_target && matches!(cond, IntCond::Ult | IntCond::Ne) {
                    Some(ub)
                } else if ub == cmp_target && matches!(cond, IntCond::Ugt | IntCond::Ne) {
                    Some(ua)
                } else {
                    None
                }
            } else if ua == cmp_target && matches!(cond, IntCond::Uge | IntCond::Eq) {
                Some(ub)
            } else if ub == cmp_target && matches!(cond, IntCond::Ule | IntCond::Eq) {
                Some(ua)
            } else {
                None
            };
            let Some(end_ptr) = end_opt else { continue; };
            if Ty(at(view.tys, to_idx(end_ptr))) == Ty::PTR
                && is_ready_invariant(&cfg.inst_block, &cfg.cfg, end_ptr, preheader)
            {
                found_primary = Some((pos, p_inst, p_init, end_ptr, true));
                break;
            }
        }
    }
    let (iv_pos, iv_inst, iv_init, bound, is_ptr_iv) = found_primary?;

    // Classify remaining header params (at most 1 secondary lockstep `Ty::PTR` IV for pointer loops,
    // and at most 1 scalar accumulator `acc`).
    let mut sec_ptr_pos: Option<usize> = None;
    let mut sec_ptr_inst = NONE;
    let mut sec_ptr_init = NONE;
    let mut acc_pos: Option<usize> = None;
    let mut acc_inst = NONE;
    let mut acc_init = NONE;
    let mut acc_next = NONE;
    let mut acc_ty = Ty::NONE;

    for pos in 0..param_count {
        if pos == iv_pos {
            continue;
        }
        let p_idx = h_params.start + pos;
        let p_inst = to_u32(p_idx);
        let p_ty = Ty(at(view.tys, p_idx));
        let p_init = at(view.extra, pre_at + 2 + pos);
        let p_next = at(view.extra, latch_args_at + pos);
        if !is_ready_invariant(&cfg.inst_block, &cfg.cfg, p_init, preheader) {
            return None;
        }
        if is_ptr_iv && p_ty == Ty::PTR && is_ptr_step1(view, cfg, body, p_next, p_inst) {
            if sec_ptr_pos.is_some() {
                return None;
            }
            sec_ptr_pos = Some(pos);
            sec_ptr_inst = p_inst;
            sec_ptr_init = p_init;
        } else {
            if acc_pos.is_some() {
                return None;
            }
            acc_pos = Some(pos);
            acc_inst = p_inst;
            acc_init = p_init;
            acc_next = p_next;
            acc_ty = p_ty;
        }
    }

    // For `SingleBlock`, ensure no instruction in `header` escapes directly to outside blocks and
    // every exit argument is either `acc_next` or ready invariant at `preheader`.
    if matches!(shape, LoopShape::SingleBlock { .. }) {
        if *cfg.escapes.get(to_idx(header))? != Escapes::None {
            return None;
        }
        for k in 0..single_exit_argc {
            let ea = at(&single_exit_args, k);
            let is_acc_upd = acc_pos.is_some() && ea == acc_next;
            if !is_acc_upd && !is_ready_invariant(&cfg.inst_block, &cfg.cfg, ea, preheader) {
                return None;
            }
        }
    }

    let iv_kind = if is_ptr_iv {
        LoopIvKind::Pointer { sec_ptr_pos, sec_ptr_inst, sec_ptr_init }
    } else {
        LoopIvKind::Counted
    };

    Some(CountedLoop {
        shape,
        iv_kind,
        preheader,
        header,
        body,
        param_count,
        iv_pos,
        iv_inst,
        iv_init,
        bound,
        acc_pos,
        acc_inst,
        acc_init,
        acc_next,
        acc_ty,
        single_exit_argc,
        single_exit_args,
    })
}

/// Checks that `ptr_v + off` addresses a unit-stride byte stream for `lp` (counted `PtrAdd(base, iv)`
/// or `PtrAdd(base, Mul(iv, 1))`, or pointer-IV `p0`/`p1` with optional constant byte offset).
fn match_unit_i8_ptr(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    lp: CountedLoop,
    ptr_v: u32,
    off: i32,
) -> Option<(u32, i32)> {
    match lp.iv_kind {
        LoopIvKind::Counted => {
            let pi = to_idx(ptr_v);
            if view.op(pi) != Op::PtrAdd {
                return None;
            }
            let pat = to_idx(at(view.data, pi));
            let base = at(view.extra, pat);
            let idx = unwrap_unit_scale(view, cfg, at(view.extra, pat + 1), lp.body);
            if idx != lp.iv_inst || !is_ready_invariant(&cfg.inst_block, &cfg.cfg, base, lp.preheader) {
                return None;
            }
            Some((base, off))
        }
        LoopIvKind::Pointer { sec_ptr_inst, sec_ptr_init, .. } => {
            let mut cur = ptr_v;
            let mut total_off = off;
            for _ in 0..2 {
                if cur == lp.iv_inst {
                    return Some((lp.iv_init, total_off));
                }
                if sec_ptr_inst != NONE && cur == sec_ptr_inst {
                    return Some((sec_ptr_init, total_off));
                }
                let ci = to_idx(cur);
                if view.op(ci) == Op::PtrAdd {
                    let pat = to_idx(at(view.data, ci));
                    let (base, by) = (at(view.extra, pat), at(view.extra, pat + 1));
                    let Some(c) = const_i64(view, to_idx(by)) else { break; };
                    let Ok(c32) = i32::try_from(c) else { break; };
                    let Some(sum) = total_off.checked_add(c32) else { break; };
                    cur = base;
                    total_off = sum;
                    continue;
                }
                break;
            }
            None
        }
    }
}

/// Checks that `load_inst` is a non-volatile `Ty::I8` unit-stride load for `lp`.
fn match_unit_i8_load(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    load_inst: usize,
    lp: CountedLoop,
) -> Option<(u32, i32)> {
    if at(&cfg.inst_block, load_inst) != lp.body
        || view.op(load_inst) != Op::Load
        || Ty(at(view.tys, load_inst)) != Ty::I8
        || Flags(at(view.flags, load_inst)).contains(Flags::VOLATILE)
    {
        return None;
    }
    let lat = to_idx(at(view.data, load_inst));
    let ptr_v = at(view.extra, lat);
    let off = i32::from_ne_bytes(at(view.extra, lat + 1).to_ne_bytes());
    match_unit_i8_ptr(view, cfg, lp, ptr_v, off)
}

fn emit_offset_base<A: Allocator>(
    func: &mut Func<A>,
    base: EmitVal,
    off: i32,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> EmitVal {
    if off == 0 {
        base
    } else {
        let koff = push_iconst(func, Ty::I64, u64::from_ne_bytes(i64::from(off).to_ne_bytes()));
        EmitVal::New(push_bin_emit(func, Op::PtrAdd, Flags::NONE, Ty::PTR, base, EmitVal::New(koff), fixups))
    }
}

/// Builds a 1..=3 element argument list for `orig_header` in the exact original parameter order.
fn ordered_header_args(
    lp: CountedLoop,
    iv_val: EmitVal,
    sec_ptr_val: EmitVal,
    acc_val: EmitVal,
) -> ([EmitVal; 3], usize) {
    let mut buf = [EmitVal::New(0); 3];
    set_at(&mut buf, lp.iv_pos, iv_val);
    if let LoopIvKind::Pointer { sec_ptr_pos: Some(sp), .. } = lp.iv_kind {
        set_at(&mut buf, sp, sec_ptr_val);
    }
    if let Some(ap) = lp.acc_pos {
        set_at(&mut buf, ap, acc_val);
    }
    (buf, lp.param_count)
}

/// Scalar continuation shared by LUT and dot-product vector loops.
struct VectorExit<'a> {
    lp: CountedLoop,
    val_map: &'a [u32],
    orig_iv_init: EmitVal,
    orig_sec_init: Option<EmitVal>,
    tail_bound: EmitVal,
    orig_hdr_new: u32,
    orig_exit_new: u32,
    vchunk_blk: u32,
    vtail_blk: u32,
    vend: u32,
}

fn emit_tail_jump<A: Allocator>(
    func: &mut Func<A>,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
    exit: &VectorExit<'_>,
    mut iv_done: u32,
    mut acc_done: u32,
) {
    let lp = exit.lp;
    // A single-block loop needs a separate tail test after the last chunk.
    // Header/body loops can branch directly to the original header.
    let mut next_chunk = None;
    if exit.vchunk_blk != NONE {
        let more = push_icmp(func, IntCond::Ult, iv_done, exit.vend);
        if exit.vtail_blk != NONE {
            let args = [iv_done, acc_done];
            push_br(func, more, exit.vchunk_blk, &args, exit.vtail_blk, &args);
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            iv_done = push_inst(func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
            acc_done = push_inst(func, Op::Param, Flags::NONE, lp.acc_ty, 0, 0);
        } else {
            next_chunk = Some(more);
        }
    }

    let iv = EmitVal::New(iv_done);
    let acc = EmitVal::New(acc_done);
    let mut iv_hdr = iv;
    let mut sec_hdr = EmitVal::New(NONE);
    if matches!(lp.iv_kind, LoopIvKind::Pointer { .. }) {
        iv_hdr = EmitVal::New(push_bin_emit(
            func, Op::PtrAdd, Flags::NONE, Ty::PTR, exit.orig_iv_init, iv, fixups,
        ));
        if let Some(sec) = exit.orig_sec_init {
            sec_hdr = EmitVal::New(push_bin_emit(
                func, Op::PtrAdd, Flags::NONE, Ty::PTR, sec, iv, fixups,
            ));
        }
    }
    let (tail_args, tail_argc) = ordered_header_args(lp, iv_hdr, sec_hdr, acc);
    let tail_slice = tail_args.get(..tail_argc).unwrap_or(&[]);
    if let Some(more) = next_chunk {
        push_br_emit(
            func, EmitVal::New(more), exit.vchunk_blk, &[iv, acc],
            exit.orig_hdr_new, tail_slice, fixups,
        );
    } else if exit.orig_exit_new != NONE {
        let has_tail = push_icmp_emit(func, IntCond::Ult, iv, exit.tail_bound, fixups);
        let mut ex_buf = [EmitVal::New(0); 4];
        for k in 0..lp.single_exit_argc {
            let ea = at(&lp.single_exit_args, k);
            let mapped = if lp.acc_pos.is_some() && ea == lp.acc_next {
                acc
            } else {
                EmitVal::resolve(exit.val_map, ea)
            };
            set_at(&mut ex_buf, k, mapped);
        }
        let ex_slice = ex_buf.get(..lp.single_exit_argc).unwrap_or(&[]);
        push_br_emit(
            func, EmitVal::New(has_tail), exit.orig_hdr_new, tail_slice,
            exit.orig_exit_new, ex_slice, fixups,
        );
    } else {
        push_jump_emit(func, exit.orig_hdr_new, tail_slice, fixups);
    }
}

// ============================================================================
// Idiom 1: Byte-Table / LUT Loop Vectorization (`NEON TBL` 16-way / 64-way)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LutIndexMode {
    /// `b & 15` -> 16-byte LUT (`tbl.16b` 1 register).
    Mask16,
    /// `b & 63` -> 64-byte LUT (`tbl.16b` 4 registers).
    Mask64,
    /// `b >> 4` -> 16-byte LUT (`tbl.16b` 1 register, high nibble).
    ShiftRight4,
}

impl LutIndexMode {
    const fn table_bytes(self) -> u64 {
        match self {
            LutIndexMode::Mask16 | LutIndexMode::ShiftRight4 => 16,
            LutIndexMode::Mask64 => 64,
        }
    }

    const fn is_64(self) -> bool {
        matches!(self, LutIndexMode::Mask64)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LutSink {
    /// `dst[i] = out` (map loop).
    Store { dst_base: u32, dst_off: i32 },
    /// `acc = acc + zext(out)` (or `acc + out` for `Ty::I8`).
    ReduceAdd,
    /// `acc = acc ^ zext(out)` (or `acc ^ out` for `Ty::I8`).
    ReduceXor,
}

/// Both lowerings read entries the scalar loop may never visit. Require
/// immutable local data covering the entire adjusted table.
#[derive(Clone, Copy)]
struct StaticTable {
    base: u32,
    off: i32,
}

impl StaticTable {
    fn checked(view: &View<'_>, base: u32, off: i32, bytes: u64) -> Option<Self> {
        let inst = to_idx(base);
        if view.op(inst) != Op::DataAddr {
            return None;
        }
        let reference = view.refs.get(to_idx(at(view.data, inst)))?;
        if RefKind::from_word(reference.kind) != Some(RefKind::Data) {
            return None;
        }
        let data = view.datas.get(to_idx(reference.place))?;
        let Ok(start) = u64::try_from(off) else { return None; };
        let end = start.checked_add(bytes)?;
        (end <= u64::from(data.bytes_len)).then_some(Self { base, off })
    }
}

#[derive(Clone, Copy)]
struct LutPlan {
    lp: CountedLoop,
    src_base: u32,
    src_off: i32,
    table: StaticTable,
    mode: LutIndexMode,
    sink: LutSink,
}

/// Traces `idx_val` feeding `PtrAdd(lut_base, idx_val)` back to `(src_load_inst, LutIndexMode)`.
/// Handles both `(inp[i] & 15) as usize` (`Zext(And(load i8, 15))`) and `(inp[i] as usize) & 15`
/// (`And(Zext(load i8), 15)`), as well as optional `Mul(_, 1)` and `Sext` for `& 15`/`& 63`.
fn match_lut_index_expr(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    idx_val: u32,
    body: u32,
) -> Option<(usize, LutIndexMode)> {
    let mut cur = to_idx(unwrap_unit_scale(view, cfg, idx_val, body));
    // Strip at most two leading `Zext`/`Sext` layers (e.g. `i8 -> i32 -> i64` or `i8 -> i64`).
    let mut saw_outer_sext = false;
    for _ in 0..2 {
        if at(&cfg.inst_block, cur) == body && matches!(view.op(cur), Op::Zext | Op::Sext) {
            if view.op(cur) == Op::Sext {
                saw_outer_sext = true;
            }
            cur = to_idx(at(view.data, cur));
        } else {
            break;
        }
    }
    if at(&cfg.inst_block, cur) != body {
        return None;
    }

    let op = view.op(cur);
    if !matches!(op, Op::And | Op::Lshr) {
        return None;
    }
    let pos = to_idx(at(view.data, cur));
    let (l, r) = (at(view.extra, pos), at(view.extra, pos + 1));
    let (src_expr, mode) = if op == Op::And {
        let (src, mask) = if let Some(c) = Narrow.const_u64(view, to_idx(r)) {
            (l, c)
        } else {
            (r, Narrow.const_u64(view, to_idx(l))?)
        };
        if mask == 15 {
            (src, LutIndexMode::Mask16)
        } else if mask == 63 {
            (src, LutIndexMode::Mask64)
        } else {
            return None;
        }
    } else {
        if saw_outer_sext || Narrow.const_u64(view, to_idx(r)) != Some(4) {
            return None;
        }
        (l, LutIndexMode::ShiftRight4)
    };

    // `src_expr` is either the `Ty::I8` load directly, `Zext(Ty::I8 load)`, or (for bitmasks
    // `& 15` / `& 63` which preserve only the low 4/6 bits) `Sext(Ty::I8 load)`.
    let allow_sext = matches!(mode, LutIndexMode::Mask16 | LutIndexMode::Mask64);
    let mut load_cand = to_idx(src_expr);
    for _ in 0..2 {
        if at(&cfg.inst_block, load_cand) == body
            && (view.op(load_cand) == Op::Zext || (allow_sext && view.op(load_cand) == Op::Sext))
        {
            load_cand = to_idx(at(view.data, load_cand));
        } else {
            break;
        }
    }
    // For `Lshr(Zext(b), 4)` on an `i8` byte, unsigned shift right by 4 is identical to `b >> 4`
    // because zero-extension fills upper bits with 0!
    if at(&cfg.inst_block, load_cand) != body
        || view.op(load_cand) != Op::Load
        || Ty(at(view.tys, load_cand)) != Ty::I8
    {
        return None;
    }
    Some((load_cand, mode))
}

fn find_lut_plan(view: &View<'_>, cfg: &CfgInfo<'_, impl Allocator>, enable_dotprod: bool) -> Option<LutPlan> {
    for h in 1..view.blocks() {
        let Some(lp) = match_counted_loop(view, cfg, to_u32(h)) else {
            continue;
        };
        let b_range = view.block(Block(lp.body));
        let b_term = b_range.end.saturating_sub(1);

        // Identify the sink: either a single unit-stride `i8` store (`acc_pos.is_none()`) or an
        // `Add`/`Xor` reduction into `acc` (`acc_pos.is_some()`).
        let (lut_load_inst, store_inst, sink) = if lp.acc_pos.is_none() {
            // Must have exactly 1 `Op::Store` in `body`, storing `Ty::I8` at a unit-stride stream.
            let mut found_store: Option<usize> = None;
            let mut bad = false;
            for inst in b_range.start..b_term {
                if view.op(inst) == Op::Store {
                    if found_store.is_some() {
                        bad = true;
                        break;
                    }
                    found_store = Some(inst);
                }
            }
            let Some(st) = found_store else { continue };
            if bad || Flags(at(view.flags, st)).contains(Flags::VOLATILE) {
                continue;
            }
            let sat = to_idx(at(view.data, st));
            let val_v = at(view.extra, sat);
            let dst_ptr = at(view.extra, sat + 1);
            let dst_off = i32::from_ne_bytes(at(view.extra, sat + 2).to_ne_bytes());
            if Ty(at(view.tys, to_idx(val_v))) != Ty::I8 {
                continue;
            }
            let Some((dst_base, dst_off)) = match_unit_i8_ptr(view, cfg, lp, dst_ptr, dst_off) else {
                continue;
            };
            (to_idx(val_v), Some(st), LutSink::Store { dst_base, dst_off })
        } else {
            // Reduction loop: `acc_ty` must be `I8`, `I32`, or `I64`.
            if !matches!(lp.acc_ty, Ty::I8 | Ty::I32 | Ty::I64) {
                continue;
            }
            let upd = to_idx(lp.acc_next);
            if at(&cfg.inst_block, upd) != lp.body {
                continue;
            }
            let sink = if view.op(upd) == Op::Add {
                // Widening sums use UDOT with a vector of ones, even for a pure lookup loop.
                if lp.acc_ty != Ty::I8 && !enable_dotprod {
                    continue;
                }
                LutSink::ReduceAdd
            } else if view.op(upd) == Op::Xor {
                LutSink::ReduceXor
            } else {
                continue;
            };
            let uat = to_idx(at(view.data, upd));
            let (ul, ur) = (at(view.extra, uat), at(view.extra, uat + 1));
            let elem_v = if ul == lp.acc_inst {
                ur
            } else if ur == lp.acc_inst {
                ul
            } else {
                continue;
            };
            let lut_inst = if lp.acc_ty == Ty::I8 {
                to_idx(elem_v)
            } else {
                let ei = to_idx(elem_v);
                if at(&cfg.inst_block, ei) != lp.body || view.op(ei) != Op::Zext {
                    continue;
                }
                to_idx(at(view.data, ei))
            };
            (lut_inst, None, sink)
        };

        // `lut_load_inst` must be a non-volatile `Ty::I8` load from `PtrAdd(lut_base, idx)`.
        if at(&cfg.inst_block, lut_load_inst) != lp.body
            || view.op(lut_load_inst) != Op::Load
            || Ty(at(view.tys, lut_load_inst)) != Ty::I8
            || Flags(at(view.flags, lut_load_inst)).contains(Flags::VOLATILE)
        {
            continue;
        }
        let llat = to_idx(at(view.data, lut_load_inst));
        let lut_ptr = to_idx(at(view.extra, llat));
        let lut_off = i32::from_ne_bytes(at(view.extra, llat + 1).to_ne_bytes());
        if view.op(lut_ptr) != Op::PtrAdd {
            continue;
        }
        let lpat = to_idx(at(view.data, lut_ptr));
        let (lut_base, lut_idx) = (at(view.extra, lpat), at(view.extra, lpat + 1));
        if !is_ready_invariant(&cfg.inst_block, &cfg.cfg, lut_base, lp.preheader) {
            continue;
        }

        // Trace `lut_idx` back to `(src_load_inst, mode)`.
        let Some((src_load_inst, mode)) = match_lut_index_expr(view, cfg, lut_idx, lp.body) else {
            continue;
        };
        let Some(table) = StaticTable::checked(view, lut_base, lut_off, mode.table_bytes()) else {
            continue;
        };
        if src_load_inst == lut_load_inst {
            continue;
        }
        let Some((src_base, src_off)) = match_unit_i8_load(view, cfg, src_load_inst, lp) else {
            continue;
        };

        // Purity check: no other loads, stores, calls, traps, or side-effecting ops in `body`.
        let is_single = matches!(lp.shape, LoopShape::SingleBlock { .. });
        let body_ok = (b_range.start..b_term).all(|k| {
            k == src_load_inst
                || k == lut_load_inst
                || store_inst == Some(k)
                || matches!(
                    view.op(k),
                    Op::PtrAdd
                        | Op::And
                        | Op::Lshr
                        | Op::Zext
                        | Op::Sext
                        | Op::Add
                        | Op::Mul
                        | Op::Xor
                        | Op::Iconst
                        | Op::IconstWide
                        | Op::Freeze
                        | Op::Assume
                )
                || (is_single
                    && matches!(view.op(k), Op::Param | Op::Icmp | Op::PtrAddr | Op::Not))
        });
        if !body_ok {
            continue;
        }

        return Some(LutPlan {
            lp,
            src_base,
            src_off,
            table,
            mode,
            sink,
        });
    }
    None
}

fn apply_lut_plan<A: Allocator + Copy>(
    view: &View<'_>,
    plan: LutPlan,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let Some(v16i8) = Ty::vector(Scalar::I8, 16) else {
        return Err(SimplifyError::Refused { inst: 0, what: "vector type <16 x i8>" });
    };
    let Some(v4i32) = Ty::vector(Scalar::I32, 4) else {
        return Err(SimplifyError::Refused { inst: 0, what: "vector type <4 x i32>" });
    };

    let is_ptr_iv = matches!(plan.lp.iv_kind, LoopIvKind::Pointer { .. });
    let single_exit_old = match plan.lp.shape {
        LoopShape::HeaderBody => NONE,
        LoopShape::SingleBlock { exit } => exit,
    };
    let is_single = single_exit_old != NONE;
    let use_chunked_i64 =
        matches!(plan.sink, LutSink::ReduceAdd) && plan.lp.acc_ty == Ty::I64;
    let needs_vred = !matches!(plan.sink, LutSink::Store { .. });
    let needs_vtail = (!needs_vred && (is_ptr_iv || is_single)) || (needs_vred && use_chunked_i64 && is_single);

    let extra_blocks: usize = 2
        + usize::from(use_chunked_i64)
        + usize::from(needs_vred)
        + usize::from(needs_vtail);

    let blocks = view.blocks();
    let len = view.len();
    let insert_at = to_idx(plan.lp.preheader) + 1;
    let mut cursor = insert_at;
    let vpre_blk = to_u32(cursor);
    cursor += 1;
    let vchunk_blk = if use_chunked_i64 {
        let b = to_u32(cursor);
        cursor += 1;
        b
    } else {
        NONE
    };
    let vloop_blk = to_u32(cursor);
    cursor += 1;
    let vred_blk = if needs_vred {
        let b = to_u32(cursor);
        cursor += 1;
        b
    } else {
        NONE
    };
    let vtail_blk = if needs_vtail {
        to_u32(cursor)
    } else {
        NONE
    };

    let mut blk_map = super::scratch_vec::<u32>(blocks, wave_alloc);
    for b in 0..blocks {
        with alloc = wave_alloc { blk_map.push(if b < insert_at { to_u32(b) } else { to_u32(b + extra_blocks) }) };
    }
    let orig_hdr_new = at(&blk_map, to_idx(plan.lp.header));
    let orig_exit_new = if is_single { at(&blk_map, to_idx(single_exit_old)) } else { NONE };

    let mut func = view.to_func_in(alloc);
    clear_func_code(&mut func);

    // Register the needed NEON intrinsic(s) in canonical table order.
    let tbl_id = if plan.mode.is_64() {
        ensure_intrinsic(&mut func, NEON_TBL64_INTRINSIC, &[v16i8, v16i8, v16i8, v16i8, v16i8], v16i8)
    } else {
        ensure_intrinsic(&mut func, NEON_TBL16_INTRINSIC, &[v16i8, v16i8], v16i8)
    };
    let udot_id = if matches!(plan.sink, LutSink::ReduceAdd) && plan.lp.acc_ty != Ty::I8 {
        Some(ensure_intrinsic(&mut func, NEON_UDOT_INTRINSIC, &[v4i32, v16i8, v16i8], v4i32))
    } else {
        None
    };

    let mut val_map = super::scratch_filled(len, NONE, wave_alloc);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));

        if b_u32 != plan.lp.preheader {
            for inst in range {
                let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            continue;
        }

        // Copy non-terminator instructions of `preheader`.
        let term = range.end.saturating_sub(1);
        for inst in range.start..term {
            let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
            set_at(&mut val_map, inst, mapped);
        }

        let orig_iv_init = EmitVal::resolve(&val_map, plan.lp.iv_init);
        let orig_bound = EmitVal::resolve(&val_map, plan.lp.bound);
        let orig_sec_init = match plan.lp.iv_kind {
            LoopIvKind::Pointer { sec_ptr_pos: Some(_), sec_ptr_init, .. } => {
                Some(EmitVal::resolve(&val_map, sec_ptr_init))
            }
            LoopIvKind::Counted | LoopIvKind::Pointer { sec_ptr_pos: None, .. } => None,
        };
        let src_base = EmitVal::resolve(&val_map, plan.src_base);
        let lut_base = EmitVal::resolve(&val_map, plan.table.base);
        let acc_init = if plan.lp.acc_pos.is_some() {
            EmitVal::resolve(&val_map, plan.lp.acc_init)
        } else {
            EmitVal::New(NONE)
        };

        let (iv_init, tail_bound, has_rem, rem) = if is_ptr_iv {
            let p0_addr = push_unary_emit(&mut func, Op::PtrAddr, Ty::I64, orig_iv_init, &mut fixups);
            let end_addr = push_unary_emit(&mut func, Op::PtrAddr, Ty::I64, orig_bound, &mut fixups);
            let hr = push_icmp(&mut func, IntCond::Ult, p0_addr, end_addr);
            let r = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, end_addr, p0_addr);
            let z0 = push_iconst(&mut func, Ty::I64, 0);
            (EmitVal::New(z0), EmitVal::New(r), hr, r)
        } else {
            let hr = push_icmp_emit(&mut func, IntCond::Ult, orig_iv_init, orig_bound, &mut fixups);
            let r = push_bin_emit(&mut func, Op::Sub, Flags::NONE, Ty::I64, orig_bound, orig_iv_init, &mut fixups);
            (orig_iv_init, orig_bound, hr, r)
        };
        let k64 = push_iconst(&mut func, Ty::I64, 64);
        let enough = push_icmp(&mut func, IntCond::Uge, rem, k64);
        let mut go_vec = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, has_rem, enough);

        let src_base_adj = emit_offset_base(&mut func, src_base, plan.src_off, &mut fixups);
        let lut_base_adj = emit_offset_base(&mut func, lut_base, plan.table.off, &mut fixups);
        let dst_base_adj = match plan.sink {
            LutSink::Store { dst_base, dst_off } => {
                let db = EmitVal::resolve(&val_map, dst_base);
                let db_adj = emit_offset_base(&mut func, db, dst_off, &mut fixups);

                let skip_src_guard = (dst_base == plan.src_base && dst_off == plan.src_off)
                    || provably_noalias_bases(view, dst_base, plan.src_base);
                let skip_lut_guard = provably_noalias_bases(view, dst_base, plan.table.base);

                if !skip_src_guard || !skip_lut_guard {
                    let dst_start =
                        push_bin_emit(&mut func, Op::PtrAdd, Flags::NONE, Ty::PTR, db_adj, iv_init, &mut fixups);
                    let dst_addr = push_unary(&mut func, Op::PtrAddr, Ty::I64, dst_start);

                    if !skip_src_guard {
                        // Runtime alias guard 1: `dst` vs `src` (in-place exact equality is safe, else disjoint).
                        let src_start = push_bin_emit(
                            &mut func,
                            Op::PtrAdd,
                            Flags::NONE,
                            Ty::PTR,
                            src_base_adj,
                            iv_init,
                            &mut fixups,
                        );
                        let src_addr = push_unary(&mut func, Op::PtrAddr, Ty::I64, src_start);
                        let d_ds = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, dst_addr, src_addr);
                        let d_sd = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, src_addr, dst_addr);
                        let k0 = push_iconst(&mut func, Ty::I64, 0);
                        let same_ptr = push_icmp(&mut func, IntCond::Eq, d_ds, k0);
                        let min_dist = push_bin(&mut func, Op::Umin, Flags::NONE, Ty::I64, d_ds, d_sd);
                        let disj_src = push_icmp(&mut func, IntCond::Uge, min_dist, rem);
                        let ok_src = push_bin(&mut func, Op::Or, Flags::NONE, Ty::I1, same_ptr, disj_src);
                        go_vec = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, go_vec, ok_src);
                    }

                    if !skip_lut_guard {
                        // Runtime alias guard 2: `dst[iv_init..bound]` must not overlap `lut[0..table_bytes]`.
                        let lut_addr = push_unary_emit(&mut func, Op::PtrAddr, Ty::I64, lut_base_adj, &mut fixups);
                        let d_dl = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, dst_addr, lut_addr);
                        let d_ld = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, lut_addr, dst_addr);
                        let k_tbl_bytes = push_iconst(&mut func, Ty::I64, plan.mode.table_bytes());
                        let dst_after_lut = push_icmp(&mut func, IntCond::Uge, d_dl, k_tbl_bytes);
                        let lut_after_dst = push_icmp(&mut func, IntCond::Uge, d_ld, rem);
                        let ok_lut = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, dst_after_lut, lut_after_dst);
                        go_vec = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, go_vec, ok_lut);
                    }
                }
                db_adj
            }
            LutSink::ReduceAdd | LutSink::ReduceXor => EmitVal::New(NONE),
        };

        let (orig_args, orig_argc) =
            ordered_header_args(plan.lp, orig_iv_init, orig_sec_init.unwrap_or(EmitVal::New(NONE)), acc_init);
        let orig_slice = orig_args.get(..orig_argc).unwrap_or(&[]);
        push_br_emit(&mut func, EmitVal::New(go_vec), vpre_blk, &[], orig_hdr_new, orig_slice, &mut fixups);

        // --- `vpre`: hoist LUT register loads (1 or 4 x 16B) and index mask/shift splat ---
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        let kmask64 = push_iconst(&mut func, Ty::I64, !63u64);
        let vcnt = push_bin(&mut func, Op::And, Flags::NONE, Ty::I64, rem, kmask64);
        let vend = if is_ptr_iv {
            vcnt
        } else {
            push_bin_emit(&mut func, Op::Add, Flags::NONE, Ty::I64, iv_init, EmitVal::New(vcnt), &mut fixups)
        };

        let t0 = push_load_emit(&mut func, v16i8, lut_base_adj, 0, 0, &mut fixups);
        let (t1, t2, t3) = if plan.mode.is_64() {
            (
                push_load_emit(&mut func, v16i8, lut_base_adj, 16, 0, &mut fixups),
                push_load_emit(&mut func, v16i8, lut_base_adj, 32, 0, &mut fixups),
                push_load_emit(&mut func, v16i8, lut_base_adj, 48, 0, &mut fixups),
            )
        } else {
            (NONE, NONE, NONE)
        };

        let vidx_imm = match plan.mode {
            LutIndexMode::Mask16 => {
                let c = push_iconst(&mut func, Ty::I8, 15);
                push_unary(&mut func, Op::Splat, v16i8, c)
            }
            LutIndexMode::Mask64 => {
                let c = push_iconst(&mut func, Ty::I8, 63);
                push_unary(&mut func, Op::Splat, v16i8, c)
            }
            LutIndexMode::ShiftRight4 => {
                let c = push_iconst(&mut func, Ty::I8, 4);
                push_unary(&mut func, Op::Splat, v16i8, c)
            }
        };

        let (vzero_acc, vones_u8) = match plan.sink {
            LutSink::Store { .. } => {
                push_jump_emit(&mut func, vloop_blk, &[iv_init], &mut fixups);
                (NONE, NONE)
            }
            LutSink::ReduceXor => {
                let z8 = push_iconst(&mut func, Ty::I8, 0);
                let vz = push_unary(&mut func, Op::Splat, v16i8, z8);
                let evz = EmitVal::New(vz);
                push_jump_emit(&mut func, vloop_blk, &[iv_init, evz, evz, evz, evz], &mut fixups);
                (vz, NONE)
            }
            LutSink::ReduceAdd if plan.lp.acc_ty == Ty::I8 => {
                let z8 = push_iconst(&mut func, Ty::I8, 0);
                let vz = push_unary(&mut func, Op::Splat, v16i8, z8);
                let evz = EmitVal::New(vz);
                push_jump_emit(&mut func, vloop_blk, &[iv_init, evz, evz, evz, evz], &mut fixups);
                (vz, NONE)
            }
            LutSink::ReduceAdd => {
                let z32 = push_iconst(&mut func, Ty::I32, 0);
                let vz = push_unary(&mut func, Op::Splat, v4i32, z32);
                let one8 = push_iconst(&mut func, Ty::I8, 1);
                let vones = push_unary(&mut func, Op::Splat, v16i8, one8);
                if use_chunked_i64 {
                    push_jump_emit(&mut func, vchunk_blk, &[iv_init, acc_init], &mut fixups);
                } else {
                    let evz = EmitVal::New(vz);
                    push_jump_emit(&mut func, vloop_blk, &[iv_init, evz, evz, evz, evz], &mut fixups);
                }
                (vz, vones)
            }
        };

        // --- optional `vchunk`: outer 16,384-element chunking for overflow-free `i64` sum ---
        let (inner_end, chunk_acc_param) = if use_chunked_i64 {
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let iv_c = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
            let acc_c = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
            let rem_c = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, vend, iv_c);
            let kchunk = push_iconst(&mut func, Ty::I64, I64_ACC_CHUNK_ELEMS);
            let step = push_bin(&mut func, Op::Umin, Flags::NONE, Ty::I64, rem_c, kchunk);
            let cend = push_bin(&mut func, Op::Add, Flags::NONE, Ty::I64, iv_c, step);
            push_jump(&mut func, vloop_blk, &[iv_c, vzero_acc, vzero_acc, vzero_acc, vzero_acc]);
            (cend, EmitVal::New(acc_c))
        } else {
            (vend, acc_init)
        };

        // --- `vloop`: 4x-unrolled 64B/iter NEON `TBL` kernel ---
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        let iv = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
        let acc_vec_ty = if udot_id.is_some() { v4i32 } else { v16i8 };
        let mut vaccs = [NONE; 4];
        if needs_vred {
            for u in 0..4usize {
                set_at(
                    &mut vaccs,
                    u,
                    push_inst(&mut func, Op::Param, Flags::NONE, acc_vec_ty, 0, 0),
                );
            }
        }

        let psrc =
            push_bin_emit(&mut func, Op::PtrAdd, Flags::NONE, Ty::PTR, src_base_adj, EmitVal::New(iv), &mut fixups);
        let pdst = if matches!(plan.sink, LutSink::Store { .. }) {
            push_bin_emit(&mut func, Op::PtrAdd, Flags::NONE, Ty::PTR, dst_base_adj, EmitVal::New(iv), &mut fixups)
        } else {
            NONE
        };

        // 1. Emit all 4 contiguous 16B loads first so backend pairs (0, 16) and (32, 48) into 2x `ldp q, q`.
        let mut raw_vecs = [NONE; 4];
        for u in 0..4usize {
            let byte_off = i32::try_from(u * 16).unwrap_or(0);
            set_at(&mut raw_vecs, u, push_load(&mut func, v16i8, psrc, byte_off, 0));
        }

        // 2. Emit all 4 index masks/shifts back-to-back across 4 independent vector registers.
        let mut idx_vecs = [NONE; 4];
        for u in 0..4usize {
            let raw = at(&raw_vecs, u);
            let idx_v = match plan.mode {
                LutIndexMode::Mask16 | LutIndexMode::Mask64 => {
                    push_bin(&mut func, Op::And, Flags::NONE, v16i8, raw, vidx_imm)
                }
                LutIndexMode::ShiftRight4 => {
                    push_bin(&mut func, Op::Lshr, Flags::NONE, v16i8, raw, vidx_imm)
                }
            };
            set_at(&mut idx_vecs, u, idx_v);
        }

        // 3. Emit all 4 NEON `tbl` lookups back-to-back for 4-wide NEON execution.
        let mut out_vecs = [NONE; 4];
        for u in 0..4usize {
            let idx_v = at(&idx_vecs, u);
            let out_v = if plan.mode.is_64() {
                push_target_intrinsic(&mut func, tbl_id, v16i8, &[t0, t1, t2, t3, idx_v])
            } else {
                push_target_intrinsic(&mut func, tbl_id, v16i8, &[t0, idx_v])
            };
            set_at(&mut out_vecs, u, out_v);
        }

        // 4. Emit all 4 contiguous 16B stores (pairing into 2x `stp q, q`) or 4 reduction updates.
        let mut next_vaccs = [NONE; 4];
        for u in 0..4usize {
            let byte_off = i32::try_from(u * 16).unwrap_or(0);
            let out_v = at(&out_vecs, u);
            match plan.sink {
                LutSink::Store { .. } => {
                    push_store(&mut func, out_v, pdst, byte_off, 0);
                }
                LutSink::ReduceXor => {
                    let prev = at(&vaccs, u);
                    set_at(&mut next_vaccs, u, push_bin(&mut func, Op::Xor, Flags::NONE, v16i8, prev, out_v));
                }
                LutSink::ReduceAdd => {
                    let prev = at(&vaccs, u);
                    let nv = match udot_id {
                        Some(uid) => push_target_intrinsic(&mut func, uid, v4i32, &[prev, out_v, vones_u8]),
                        None => push_bin(&mut func, Op::Add, Flags::NONE, v16i8, prev, out_v),
                    };
                    set_at(&mut next_vaccs, u, nv);
                }
            }
        }

        let iv_next = push_bin(&mut func, Op::Add, Flags::NONE, Ty::I64, iv, k64);
        let keep = push_icmp(&mut func, IntCond::Ult, iv_next, inner_end);

        let exit = VectorExit {
            lp: plan.lp,
            val_map: &val_map,
            orig_iv_init,
            orig_sec_init,
            tail_bound,
            orig_hdr_new,
            orig_exit_new,
            vchunk_blk,
            vtail_blk,
            vend,
        };

        if !needs_vred {
            if needs_vtail {
                push_br(&mut func, keep, vloop_blk, &[iv_next], vtail_blk, &[iv_next]);
                func.block_starts.push(to_u32(func.ops.len()));
                func.block_kinds.push(BlockKind::Normal.to_byte());
                let iv_done = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
                emit_tail_jump(&mut func, &mut fixups, &exit, iv_done, NONE);
            } else {
                push_br(&mut func, keep, vloop_blk, &[iv_next], orig_hdr_new, &[iv_next]);
            }
        } else {
            let [nv0, nv1, nv2, nv3] = next_vaccs;
            let loop_args = [iv_next, nv0, nv1, nv2, nv3];
            push_br(&mut func, keep, vloop_blk, &loop_args, vred_blk, &loop_args);

            // --- `vred`: horizontal reduction of 4 independent vector accumulators ---
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let iv_r = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
            let r0 = push_inst(&mut func, Op::Param, Flags::NONE, acc_vec_ty, 0, 0);
            let r1 = push_inst(&mut func, Op::Param, Flags::NONE, acc_vec_ty, 0, 0);
            let r2 = push_inst(&mut func, Op::Param, Flags::NONE, acc_vec_ty, 0, 0);
            let r3 = push_inst(&mut func, Op::Param, Flags::NONE, acc_vec_ty, 0, 0);

            let (comb_op, red_op) = match plan.sink {
                LutSink::ReduceXor => (Op::Xor, Op::ReduceXor),
                LutSink::ReduceAdd | LutSink::Store { .. } => (Op::Add, Op::ReduceAdd),
            };
            let s01 = push_bin(&mut func, comb_op, Flags::NONE, acc_vec_ty, r0, r1);
            let s23 = push_bin(&mut func, comb_op, Flags::NONE, acc_vec_ty, r2, r3);
            let sall = push_bin(&mut func, comb_op, Flags::NONE, acc_vec_ty, s01, s23);
            let lane_ty = acc_vec_ty.lane();
            let hred = push_unary(&mut func, red_op, lane_ty, sall);
            let widened = if lane_ty == plan.lp.acc_ty {
                hred
            } else {
                push_unary(&mut func, Op::Zext, plan.lp.acc_ty, hred)
            };
            let acc_after = push_bin_emit(
                &mut func,
                comb_op,
                Flags::NONE,
                plan.lp.acc_ty,
                chunk_acc_param,
                EmitVal::New(widened),
                &mut fixups,
            );

            emit_tail_jump(&mut func, &mut fixups, &exit, iv_r, acc_after);
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in apply_byte_lut_plan")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(func)
}

/// Lowers byte-table lookup loops (`dst[i] = lut[src[i] & 15]`, `dst[i] = lut[src[i] & 63]`,
/// high-nibble `lut[src[i] >> 4]`, and LUT reductions) into 4x-unrolled (64 B/iter) NEON `TBL`
/// loops (`"blaze.neon.tbl16"` / `"blaze.neon.tbl64"`) with sound alias guards and scalar tail.
/// Widening sums require FEAT_DotProd. Use `lower_simd_idioms` to disable them.
pub fn lower_byte_lut_loops<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<SimdIdiomOutput<A>, SimplifyError> {
    lower_lut_with_features(view, true, alloc)
}

fn lower_lut_with_features<A: Allocator + Copy>(
    view: View<'_>,
    enable_dotprod: bool,
    alloc: A,
) -> Result<SimdIdiomOutput<A>, SimplifyError> {
    if view.blocks() < 3 || view.head.ptr_bits != 64 {
        return Ok(SimdIdiomOutput {
            func: view.to_func_in(alloc),
            stats: SimdIdiomStats::default(),
        });
    }

    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut current: Option<Func<A>> = None;
    let mut tbl_loops = 0u32;

    for _ in 0..MAX_LOOPS_PER_FUNC {
        let cur_view = match &current {
            Some(f) => f.view(),
            None => view,
        };
        let cfg = build_cfg_info(&cur_view, &alloc, wave_alloc)?;
        let Some(plan) = find_lut_plan(&cur_view, &cfg, enable_dotprod) else {
            break;
        };
        let next = apply_lut_plan(&cur_view, plan, alloc)?;
        current = Some(next);
        tbl_loops = tbl_loops.saturating_add(1);
    }

    let func = match current {
        Some(f) => f,
        None => view.to_func_in(alloc),
    };
    Ok(SimdIdiomOutput {
        func,
        stats: SimdIdiomStats {
            tbl_loops,
            dotprod_loops: 0,
            sort_swaps_canonicalized: 0,
            crc32_loops: 0,
        },
    })
}

// ============================================================================
// Idiom 2: `i8`/`u8` Widening Dot-Product (`SDOT` / `UDOT`) Vectorization
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DotSignedness {
    Signed,
    Unsigned,
}

#[derive(Clone, Copy)]
struct DotProdPlan {
    lp: CountedLoop,
    base_a: u32,
    off_a: i32,
    base_b: u32,
    off_b: i32,
    signedness: DotSignedness,
}

/// Unwraps `Sext(i8_load)` or `Zext(i8_load)` (allowing 1 or 2 widening steps of the same kind).
fn unwrap_i8_ext(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    val: u32,
    body: u32,
    want_op: Op,
) -> Option<usize> {
    let mut cur = to_idx(val);
    let mut saw_ext = false;
    for _ in 0..2 {
        if at(&cfg.inst_block, cur) == body && view.op(cur) == want_op {
            saw_ext = true;
            cur = to_idx(at(view.data, cur));
        } else {
            break;
        }
    }
    if !saw_ext || at(&cfg.inst_block, cur) != body || view.op(cur) != Op::Load {
        return None;
    }
    if Ty(at(view.tys, cur)) != Ty::I8 {
        return None;
    }
    Some(cur)
}

fn match_dot_product_term(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    term: u32,
    body: u32,
    acc_ty: Ty,
) -> Option<(usize, usize, DotSignedness)> {
    let ti = to_idx(term);
    if at(&cfg.inst_block, ti) != body {
        return None;
    }

    // Form 1: `Mul(Sext(a), Sext(b))` or `Mul(Zext(a), Zext(b))` directly at `acc_ty`.
    // Form 2 (for `acc_ty` in `I32 | I64`): `Sext(Mul(Sext(a), Sext(b)))` or `Zext(Mul(Zext(a), Zext(b)))`
    // where the inner `Mul` is narrower (`i16` or `i32`, since `i8 * i8` fits in `i16`/`i32` without
    // overflow and `u8 * u8` fits in `u16`/`u32` without overflow!).
    let op = view.op(ti);
    let (mul_idx, forced_ext) = if op == Op::Mul {
        (ti, None)
    } else if matches!(op, Op::Sext | Op::Zext) && matches!(acc_ty, Ty::I32 | Ty::I64) {
        let inner = to_idx(at(view.data, ti));
        let inner_ty = Ty(at(view.tys, inner));
        if at(&cfg.inst_block, inner) != body
            || view.op(inner) != Op::Mul
            || !matches!(inner_ty, Ty::I16 | Ty::I32)
            || inner_ty.bits(64) >= acc_ty.bits(64)
        {
            return None;
        }
        (inner, Some(op))
    } else {
        return None;
    };

    let mat = to_idx(at(view.data, mul_idx));
    let (ml, mr) = (at(view.extra, mat), at(view.extra, mat + 1));

    for (ext, signedness) in [(Op::Sext, DotSignedness::Signed), (Op::Zext, DotSignedness::Unsigned)] {
        if forced_ext.is_some_and(|required| required != ext) {
            continue;
        }
        let Some(la) = unwrap_i8_ext(view, cfg, ml, body, ext) else { continue; };
        let Some(lb) = unwrap_i8_ext(view, cfg, mr, body, ext) else { continue; };
        return Some((la, lb, signedness));
    }
    None
}

fn find_dotprod_plan(view: &View<'_>, cfg: &CfgInfo<'_, impl Allocator>) -> Option<DotProdPlan> {
    for h in 1..view.blocks() {
        let Some(lp) = match_counted_loop(view, cfg, to_u32(h)) else {
            continue;
        };
        if lp.acc_pos.is_none() || !matches!(lp.acc_ty, Ty::I32 | Ty::I64) {
            continue;
        }
        let upd = to_idx(lp.acc_next);
        if at(&cfg.inst_block, upd) != lp.body || view.op(upd) != Op::Add {
            continue;
        }
        let uat = to_idx(at(view.data, upd));
        let (ul, ur) = (at(view.extra, uat), at(view.extra, uat + 1));
        let prod_v = if ul == lp.acc_inst {
            ur
        } else if ur == lp.acc_inst {
            ul
        } else {
            continue;
        };

        let Some((load_a, load_b, signedness)) =
            match_dot_product_term(view, cfg, prod_v, lp.body, lp.acc_ty)
        else {
            continue;
        };

        let Some((base_a, off_a)) = match_unit_i8_load(view, cfg, load_a, lp) else {
            continue;
        };
        let Some((base_b, off_b)) = match_unit_i8_load(view, cfg, load_b, lp) else {
            continue;
        };

        let b_range = view.block(Block(lp.body));
        let b_term = b_range.end.saturating_sub(1);
        let is_single = matches!(lp.shape, LoopShape::SingleBlock { .. });
        let body_ok = (b_range.start..b_term).all(|k| {
            k == load_a
                || k == load_b
                || matches!(
                    view.op(k),
                    Op::PtrAdd
                        | Op::Sext
                        | Op::Zext
                        | Op::Mul
                        | Op::Add
                        | Op::Iconst
                        | Op::IconstWide
                        | Op::Freeze
                        | Op::Assume
                )
                || (is_single
                    && matches!(view.op(k), Op::Param | Op::Icmp | Op::PtrAddr | Op::Not))
        });
        if !body_ok {
            continue;
        }

        return Some(DotProdPlan {
            lp,
            base_a,
            off_a,
            base_b,
            off_b,
            signedness,
        });
    }
    None
}

fn apply_dotprod_plan<A: Allocator + Copy>(
    view: &View<'_>,
    plan: DotProdPlan,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let Some(v16i8) = Ty::vector(Scalar::I8, 16) else {
        return Err(SimplifyError::Refused { inst: 0, what: "vector type <16 x i8>" });
    };
    let Some(v4i32) = Ty::vector(Scalar::I32, 4) else {
        return Err(SimplifyError::Refused { inst: 0, what: "vector type <4 x i32>" });
    };

    let is_ptr_iv = matches!(plan.lp.iv_kind, LoopIvKind::Pointer { .. });
    let single_exit_old = match plan.lp.shape {
        LoopShape::HeaderBody => NONE,
        LoopShape::SingleBlock { exit } => exit,
    };
    let is_single = single_exit_old != NONE;
    let use_chunked_i64 = plan.lp.acc_ty == Ty::I64;
    let needs_vtail = use_chunked_i64 && is_single;
    let extra_blocks: usize = 3 + usize::from(use_chunked_i64) + usize::from(needs_vtail);

    let blocks = view.blocks();
    let len = view.len();
    let insert_at = to_idx(plan.lp.preheader) + 1;
    let mut cursor = insert_at;
    let vpre_blk = to_u32(cursor);
    cursor += 1;
    let vchunk_blk = if use_chunked_i64 {
        let b = to_u32(cursor);
        cursor += 1;
        b
    } else {
        NONE
    };
    let vloop_blk = to_u32(cursor);
    cursor += 1;
    let vred_blk = to_u32(cursor);
    cursor += 1;
    let vtail_blk = if needs_vtail { to_u32(cursor) } else { NONE };

    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut blk_map = super::scratch_vec(blocks, wave_alloc);
    for b in 0..blocks {
        with alloc = wave_alloc { blk_map.push(if b < insert_at { to_u32(b) } else { to_u32(b + extra_blocks) }) };
    }
    let orig_hdr_new = at(&blk_map, to_idx(plan.lp.header));
    let orig_exit_new = if is_single { at(&blk_map, to_idx(single_exit_old)) } else { NONE };

    let mut func = view.to_func_in(alloc);
    clear_func_code(&mut func);

    let dot_name = match plan.signedness {
        DotSignedness::Signed => NEON_SDOT_INTRINSIC,
        DotSignedness::Unsigned => NEON_UDOT_INTRINSIC,
    };
    let dot_id = ensure_intrinsic(&mut func, dot_name, &[v4i32, v16i8, v16i8], v4i32);

    let mut val_map = super::scratch_filled(len, NONE, wave_alloc);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));

        if b_u32 != plan.lp.preheader {
            for inst in range {
                let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            continue;
        }

        let term = range.end.saturating_sub(1);
        for inst in range.start..term {
            let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
            set_at(&mut val_map, inst, mapped);
        }

        let orig_iv_init = EmitVal::resolve(&val_map, plan.lp.iv_init);
        let orig_bound = EmitVal::resolve(&val_map, plan.lp.bound);
        let orig_sec_init = match plan.lp.iv_kind {
            LoopIvKind::Pointer { sec_ptr_pos: Some(_), sec_ptr_init, .. } => {
                Some(EmitVal::resolve(&val_map, sec_ptr_init))
            }
            LoopIvKind::Counted | LoopIvKind::Pointer { sec_ptr_pos: None, .. } => None,
        };
        let acc_init = EmitVal::resolve(&val_map, plan.lp.acc_init);
        let base_a = EmitVal::resolve(&val_map, plan.base_a);
        let base_b = EmitVal::resolve(&val_map, plan.base_b);

        let (iv_init, tail_bound, has_rem, rem) = if is_ptr_iv {
            let p0_addr = push_unary_emit(&mut func, Op::PtrAddr, Ty::I64, orig_iv_init, &mut fixups);
            let end_addr = push_unary_emit(&mut func, Op::PtrAddr, Ty::I64, orig_bound, &mut fixups);
            let hr = push_icmp(&mut func, IntCond::Ult, p0_addr, end_addr);
            let r = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, end_addr, p0_addr);
            let z0 = push_iconst(&mut func, Ty::I64, 0);
            (EmitVal::New(z0), EmitVal::New(r), hr, r)
        } else {
            let hr = push_icmp_emit(&mut func, IntCond::Ult, orig_iv_init, orig_bound, &mut fixups);
            let r = push_bin_emit(&mut func, Op::Sub, Flags::NONE, Ty::I64, orig_bound, orig_iv_init, &mut fixups);
            (orig_iv_init, orig_bound, hr, r)
        };
        let k64 = push_iconst(&mut func, Ty::I64, 64);
        let enough = push_icmp(&mut func, IntCond::Uge, rem, k64);
        let go_vec = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, has_rem, enough);

        let (orig_args, orig_argc) =
            ordered_header_args(plan.lp, orig_iv_init, orig_sec_init.unwrap_or(EmitVal::New(NONE)), acc_init);
        let orig_slice = orig_args.get(..orig_argc).unwrap_or(&[]);
        push_br_emit(&mut func, EmitVal::New(go_vec), vpre_blk, &[], orig_hdr_new, orig_slice, &mut fixups);

        // --- `vpre`: compute `vend` and initialize `<4 x i32>` zero accumulator ---
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        let kmask64 = push_iconst(&mut func, Ty::I64, !63u64);
        let vcnt = push_bin(&mut func, Op::And, Flags::NONE, Ty::I64, rem, kmask64);
        let vend = if is_ptr_iv {
            vcnt
        } else {
            push_bin_emit(&mut func, Op::Add, Flags::NONE, Ty::I64, iv_init, EmitVal::New(vcnt), &mut fixups)
        };
        let base_a_adj = emit_offset_base(&mut func, base_a, plan.off_a, &mut fixups);
        let same_stream = plan.base_a == plan.base_b && plan.off_a == plan.off_b;
        let base_b_adj = if same_stream {
            base_a_adj
        } else {
            emit_offset_base(&mut func, base_b, plan.off_b, &mut fixups)
        };
        let z32 = push_iconst(&mut func, Ty::I32, 0);
        let vzero = push_unary(&mut func, Op::Splat, v4i32, z32);
        if use_chunked_i64 {
            push_jump_emit(&mut func, vchunk_blk, &[iv_init, acc_init], &mut fixups);
        } else {
            let evz = EmitVal::New(vzero);
            push_jump_emit(&mut func, vloop_blk, &[iv_init, evz, evz, evz, evz], &mut fixups);
        }

        // --- optional `vchunk`: 16,384-element chunking prevents 32-bit lane overflow for `i64` ---
        let (inner_end, chunk_acc_param) = if use_chunked_i64 {
            func.block_starts.push(to_u32(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let iv_c = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
            let acc_c = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
            let rem_c = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, vend, iv_c);
            let kchunk = push_iconst(&mut func, Ty::I64, I64_ACC_CHUNK_ELEMS);
            let step = push_bin(&mut func, Op::Umin, Flags::NONE, Ty::I64, rem_c, kchunk);
            let cend = push_bin(&mut func, Op::Add, Flags::NONE, Ty::I64, iv_c, step);
            push_jump(&mut func, vloop_blk, &[iv_c, vzero, vzero, vzero, vzero]);
            (cend, EmitVal::New(acc_c))
        } else {
            (vend, acc_init)
        };

        // --- `vloop`: 4x-unrolled 64 MACs/iter `sdot.4s` / `udot.4s` kernel ---
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        let iv = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
        let va0 = push_inst(&mut func, Op::Param, Flags::NONE, v4i32, 0, 0);
        let va1 = push_inst(&mut func, Op::Param, Flags::NONE, v4i32, 0, 0);
        let va2 = push_inst(&mut func, Op::Param, Flags::NONE, v4i32, 0, 0);
        let va3 = push_inst(&mut func, Op::Param, Flags::NONE, v4i32, 0, 0);
        let vaccs = [va0, va1, va2, va3];

        let pa = push_bin_emit(&mut func, Op::PtrAdd, Flags::NONE, Ty::PTR, base_a_adj, EmitVal::New(iv), &mut fixups);
        let pb = if same_stream {
            pa
        } else {
            push_bin_emit(&mut func, Op::PtrAdd, Flags::NONE, Ty::PTR, base_b_adj, EmitVal::New(iv), &mut fixups)
        };

        // Load adjacent 16B vectors in pairs so backend fuses into `ldp q, q`.
        let mut loaded_a = [NONE; 4];
        let mut loaded_b = [NONE; 4];
        for u in 0..4usize {
            let byte_off = i32::try_from(u * 16).unwrap_or(0);
            let la = push_load(&mut func, v16i8, pa, byte_off, 0);
            set_at(&mut loaded_a, u, la);
            if same_stream {
                set_at(&mut loaded_b, u, la);
            }
        }
        if !same_stream {
            for u in 0..4usize {
                let byte_off = i32::try_from(u * 16).unwrap_or(0);
                set_at(&mut loaded_b, u, push_load(&mut func, v16i8, pb, byte_off, 0));
            }
        }

        let mut next_vaccs = [NONE; 4];
        for u in 0..4usize {
            let acc_u = at(&vaccs, u);
            let a_u = at(&loaded_a, u);
            let b_u = at(&loaded_b, u);
            set_at(
                &mut next_vaccs,
                u,
                push_target_intrinsic(&mut func, dot_id, v4i32, &[acc_u, a_u, b_u]),
            );
        }

        let iv_next = push_bin(&mut func, Op::Add, Flags::NONE, Ty::I64, iv, k64);
        let keep = push_icmp(&mut func, IntCond::Ult, iv_next, inner_end);
        let [nv0, nv1, nv2, nv3] = next_vaccs;
        let loop_args = [iv_next, nv0, nv1, nv2, nv3];
        push_br(&mut func, keep, vloop_blk, &loop_args, vred_blk, &loop_args);

        // --- `vred`: sum 4 independent `<4 x i32>` accumulators + horizontal `ReduceAdd` ---
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        let iv_r = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I64, 0, 0);
        let r0 = push_inst(&mut func, Op::Param, Flags::NONE, v4i32, 0, 0);
        let r1 = push_inst(&mut func, Op::Param, Flags::NONE, v4i32, 0, 0);
        let r2 = push_inst(&mut func, Op::Param, Flags::NONE, v4i32, 0, 0);
        let r3 = push_inst(&mut func, Op::Param, Flags::NONE, v4i32, 0, 0);

        let s01 = push_bin(&mut func, Op::Add, Flags::NONE, v4i32, r0, r1);
        let s23 = push_bin(&mut func, Op::Add, Flags::NONE, v4i32, r2, r3);
        let sall = push_bin(&mut func, Op::Add, Flags::NONE, v4i32, s01, s23);
        let sum32 = push_unary(&mut func, Op::ReduceAdd, Ty::I32, sall);
        let sum_acc = if use_chunked_i64 {
            let ext_op = match plan.signedness {
                DotSignedness::Signed => Op::Sext,
                DotSignedness::Unsigned => Op::Zext,
            };
            push_unary(&mut func, ext_op, Ty::I64, sum32)
        } else {
            sum32
        };
        let acc_after = push_bin_emit(
            &mut func,
            Op::Add,
            Flags::NONE,
            plan.lp.acc_ty,
            chunk_acc_param,
            EmitVal::New(sum_acc),
            &mut fixups,
        );

        let exit = VectorExit {
            lp: plan.lp,
            val_map: &val_map,
            orig_iv_init,
            orig_sec_init,
            tail_bound,
            orig_hdr_new,
            orig_exit_new,
            vchunk_blk,
            vtail_blk,
            vend,
        };

        emit_tail_jump(&mut func, &mut fixups, &exit, iv_r, acc_after);
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in apply_dotprod_plan")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(func)
}

/// Lowers widening `i8`/`u8` dot-product loops into 4x-unrolled (64 MACs/iter) NEON `SDOT`/`UDOT`
/// loops (`"blaze.neon.sdot"` / `"blaze.neon.udot"`) with 4 independent `<4 x i32>` accumulators,
/// horizontal `Op::ReduceAdd`, overflow-free chunking for `i64`, and scalar tail.
pub fn lower_dotprod_loops<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<SimdIdiomOutput<A>, SimplifyError> {
    if view.blocks() < 3 || view.head.ptr_bits != 64 {
        return Ok(SimdIdiomOutput {
            func: view.to_func_in(alloc),
            stats: SimdIdiomStats::default(),
        });
    }

    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut current: Option<Func<A>> = None;
    let mut dotprod_loops = 0u32;

    for _ in 0..MAX_LOOPS_PER_FUNC {
        let cur_view = match &current {
            Some(f) => f.view(),
            None => view,
        };
        let cfg = build_cfg_info(&cur_view, &alloc, wave_alloc)?;
        let Some(plan) = find_dotprod_plan(&cur_view, &cfg) else {
            break;
        };
        let next = apply_dotprod_plan(&cur_view, plan, alloc)?;
        current = Some(next);
        dotprod_loops = dotprod_loops.saturating_add(1);
    }

    let func = match current {
        Some(f) => f,
        None => view.to_func_in(alloc),
    };
    Ok(SimdIdiomOutput {
        func,
        stats: SimdIdiomStats {
            tbl_loops: 0,
            dotprod_loops,
            sort_swaps_canonicalized: 0,
            crc32_loops: 0,
        },
    })
}

// ============================================================================
// Idiom 3: Branchless Compare-Exchange Sorting Networks
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct OrderCond {
    lhs: u32,
    rhs: u32,
    signed: bool,
    /// True if `cond` holds when `lhs < rhs` (`Slt`/`Sle`/`Ult`/`Ule`).
    lt_when_true: bool,
}

fn decode_order_cond(view: &View<'_>, cond_val: u32) -> Option<OrderCond> {
    let mut cur = to_idx(cond_val);
    let mut flip = false;
    if cur >= view.len() {
        return None;
    }

    // Unwrap a single boolean negation (`Not(c)` or `Xor(c, 1)`).
    if view.op(cur) == Op::Not {
        cur = to_idx(*view.data.get(cur)?);
        flip = true;
    } else if view.op(cur) == Op::Xor {
        let xat = to_idx(*view.data.get(cur)?);
        let &[l, r, ..] = view.extra.get(xat..)? else { return None };
        if to_idx(l) >= view.len() || to_idx(r) >= view.len() {
            return None;
        }
        if Narrow.const_u64(view, to_idx(r)) == Some(1) {
            cur = to_idx(l);
            flip = true;
        } else if Narrow.const_u64(view, to_idx(l)) == Some(1) {
            cur = to_idx(r);
            flip = true;
        }
    }

    if cur >= view.len() || view.op(cur) != Op::Icmp {
        return None;
    }
    let cat = to_idx(*view.data.get(cur)?);
    let &[word, lhs, rhs, ..] = view.extra.get(cat..)? else { return None };
    let ic = IntCond::from_word(word)?;
    let op_ty = Ty(*view.tys.get(to_idx(lhs))?);
    if *view.tys.get(to_idx(rhs))? != op_ty.0 {
        return None;
    }
    if !op_ty.is_int() || op_ty.elem() == Scalar::I1 || op_ty.compound_row().is_some() {
        return None;
    }

    let (signed, mut lt_when_true) = match ic {
        IntCond::Slt | IntCond::Sle => (true, true),
        IntCond::Sgt | IntCond::Sge => (true, false),
        IntCond::Ult | IntCond::Ule => (false, true),
        IntCond::Ugt | IntCond::Uge => (false, false),
        IntCond::Eq | IntCond::Ne => return None,
    };
    if flip {
        lt_when_true = !lt_when_true;
    }
    Some(OrderCond { lhs, rhs, signed, lt_when_true })
}

#[inline]
fn minmax_op(ord: OrderCond, t_val: u32, f_val: u32) -> Option<Op> {
    let pick_min = if t_val == ord.lhs && f_val == ord.rhs {
        ord.lt_when_true
    } else if t_val == ord.rhs && f_val == ord.lhs {
        !ord.lt_when_true
    } else {
        return None;
    };
    Some(match (ord.signed, pick_min) {
        (true, true) => Op::Smin,
        (true, false) => Op::Smax,
        (false, true) => Op::Umin,
        (false, false) => Op::Umax,
    })
}

#[derive(Clone, Copy)]
struct SelectRewrite {
    op: Op,
    lhs: u32,
    rhs: u32,
}

#[derive(Clone, Copy)]
enum DiamondArg {
    PassThrough(u32),
    Min,
    Max,
}

struct DiamondRewrite<'a> {
    merge_blk: u32,
    lhs: u32,
    rhs: u32,
    elem_ty: Ty,
    min_op: Op,
    max_op: Op,
    need_min: bool,
    need_max: bool,
    args: crate::GuardedVec<'a, DiamondArg>,
}

/// Resolves a branch target `(blk, args_start, args_len)` through at most one empty trampoline
/// block (0 params, 1 predecessor, containing only `Op::Jump`).
fn resolve_trampoline(
    view: &View<'_>,
    cfg: &CfgAnalysis<impl Allocator>,
    blk: u32,
    args_start: usize,
    args_len: usize,
) -> Option<(u32, usize, usize)> {
    if to_idx(blk) >= view.blocks() {
        return None;
    }
    if args_len == 0
        && cfg.preds(blk).len() == 1
        && view.block_kind(Block(blk)) == BlockKind::Normal
        && view.params(Block(blk)).is_empty()
    {
        let range = view.block(Block(blk));
        if range.len() == 1 && view.op(range.start) == Op::Jump {
            let jat = to_idx(*view.data.get(range.start)?);
            let &[dest, count, ..] = view.extra.get(jat..)? else { return None };
            if to_idx(dest) >= view.blocks() {
                return None;
            }
            return Some((dest, jat.checked_add(2)?, to_idx(count)));
        }
    }
    Some((blk, args_start, args_len))
}

fn match_compare_swap_diamond<'a, A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgInfo<'_, A>,
    blk: u32,
    wave_alloc: blaze_own::Alloc<'a>,
) -> Option<DiamondRewrite<'a>> {
    if to_idx(blk) >= view.blocks() {
        return None;
    }
    let term = view.terminator(Block(blk));
    if view.op(term) != Op::Br {
        return None;
    }
    let bat = to_idx(*view.data.get(term)?);
    let cond_v = *view.extra.get(bat)?;
    let ord = decode_order_cond(view, cond_v)?;
    let elem_ty = Ty(*view.tys.get(to_idx(ord.lhs))?);
    if !elem_ty.is_scalar() {
        return None;
    }

    let t_blk = *view.extra.get(bat.checked_add(1)?)?;
    let t_argc = to_idx(*view.extra.get(bat.checked_add(2)?)?);
    let t_args_at = bat.checked_add(3)?;
    let f_at = t_args_at.checked_add(t_argc)?;
    let f_blk = *view.extra.get(f_at)?;
    let f_argc = to_idx(*view.extra.get(f_at.checked_add(1)?)?);
    let f_args_at = f_at.checked_add(2)?;

    let (t_dest, t_at, t_n) = resolve_trampoline(view, &cfg.cfg, t_blk, t_args_at, t_argc)?;
    let (f_dest, f_at, f_n) = resolve_trampoline(view, &cfg.cfg, f_blk, f_args_at, f_argc)?;
    if t_dest != f_dest || t_n != f_n || t_n == 0 || t_n != view.params(Block(t_dest)).len() {
        return None;
    }

    // Verify `lhs` and `rhs` dominate `blk` (always true for `Icmp` dominating `Br`).
    if !cfg.cfg.dominates(*cfg.inst_block.get(to_idx(ord.lhs))?, blk)
        || !cfg.cfg.dominates(*cfg.inst_block.get(to_idx(ord.rhs))?, blk)
    {
        return None;
    }

    let (min_op, max_op) = if ord.signed {
        (Op::Smin, Op::Smax)
    } else {
        (Op::Umin, Op::Umax)
    };

    let true_args = view.extra.get(t_at..)?.get(..t_n)?;
    let false_args = view.extra.get(f_at..)?.get(..f_n)?;
    if core::alloc::Layout::array::<DiamondArg>(t_n).is_err() {
        return None;
    }
    let mut args = super::scratch_vec(t_n, wave_alloc);
    let mut need_min = false;
    let mut need_max = false;
    for (&tv, &fv) in true_args.iter().zip(false_args) {
        if tv == fv {
            if !cfg.cfg.dominates(*cfg.inst_block.get(to_idx(tv))?, blk) {
                return None;
            }
            with alloc = wave_alloc { args.push(DiamondArg::PassThrough(tv)) };
        } else if let Some(op) = minmax_op(ord, tv, fv) {
            if op == min_op {
                need_min = true;
                with alloc = wave_alloc { args.push(DiamondArg::Min) };
            } else {
                need_max = true;
                with alloc = wave_alloc { args.push(DiamondArg::Max) };
            }
        } else {
            return None;
        }
    }

    if !need_min && !need_max {
        return None;
    }

    Some(DiamondRewrite {
        merge_blk: t_dest,
        lhs: ord.lhs,
        rhs: ord.rhs,
        elem_ty,
        min_op,
        max_op,
        need_min,
        need_max,
        args,
    })
}

/// Canonicalizes `Select`-based compare-swap pairs and conditional compare-and-swap CFG diamonds
/// into pure branchless `Smin`/`Smax` or `Umin`/`Umax` operations, then runs `dead` to collapse
/// now-trivial branches and coalesce straight-line sorting networks into a single basic block.
pub fn lower_sorting_networks<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<SimdIdiomOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    if blocks == 0 || len == 0 {
        return Ok(SimdIdiomOutput {
            func: view.to_func_in(alloc),
            stats: SimdIdiomStats::default(),
        });
    }

    let cfg = build_cfg_info(&view, &alloc, wave_alloc)?;

    // 1. Detect `Select(Icmp(ord, a, b), a, b)` / `Select(Icmp(ord, a, b), b, a)` rewrites.
    let mut sel_rewrites = super::scratch_filled(len, None::<SelectRewrite>, wave_alloc);
    let mut sel_pairs = super::scratch_vec::<(u32, u32, bool)>(0, wave_alloc);
    for inst in 0..len {
        if view.op(inst) != Op::Select {
            continue;
        }
        let sat = to_idx(at(view.data, inst));
        let cond_v = at(view.extra, sat);
        let t_val = at(view.extra, sat + 1);
        let f_val = at(view.extra, sat + 2);
        let Some(ord) = decode_order_cond(&view, cond_v) else {
            continue;
        };
        let Some(op) = minmax_op(ord, t_val, f_val) else {
            continue;
        };
        let sel_ty = Ty(at(view.tys, inst));
        if sel_ty != Ty(at(view.tys, to_idx(ord.lhs))) {
            continue;
        }
        set_at(
            &mut sel_rewrites,
            inst,
            Some(SelectRewrite { op, lhs: ord.lhs, rhs: ord.rhs }),
        );

        // Pair `(min(a, b), max(a, b))` on the same unordered `(a, b)` as 1 compare-swap!
        let (k0, k1) = if ord.lhs <= ord.rhs {
            (ord.lhs, ord.rhs)
        } else {
            (ord.rhs, ord.lhs)
        };
        let is_min = matches!(op, Op::Smin | Op::Umin);
        with alloc = wave_alloc { sel_pairs.push((k0, k1, is_min)) };
    }
    // Each opposite pair and each unpaired select count as one swap.
    let mut sel_swaps = 0u32;
    let pairs = sel_pairs.as_mut_slice();
    pairs.sort_unstable();
    let mut end = 0;
    while let Some(&(lhs, rhs, is_min)) = pairs.get(end) {
        let start = end;
        let mut mins = usize::from(is_min);
        end += 1;
        while let Some(&(a, b, next_min)) = pairs.get(end) {
            if (a, b) != (lhs, rhs) {
                break;
            }
            mins += usize::from(next_min);
            end += 1;
        }
        sel_swaps = sel_swaps.saturating_add(to_u32(mins.max(end - start - mins)));
    }

    // 2. Detect conditional compare-and-swap CFG diamonds (`if a > b { swap(a, b) }`).
    let Ok(_) = core::alloc::Layout::array::<Option<DiamondRewrite<'_>>>(blocks) else {
        return Err(SimplifyError::Refused { inst: 0, what: "sorting network block table too large" });
    };
    let mut diamond_rewrites = super::scratch_vec::<Option<DiamondRewrite<'_>>>(blocks, wave_alloc);
    let mut diamond_swaps = 0u32;
    for b in 0..blocks {
        let plan = match_compare_swap_diamond(&view, &cfg, to_u32(b), wave_alloc);
        if plan.is_some() {
            diamond_swaps = diamond_swaps.saturating_add(1);
        }
        with alloc = wave_alloc { diamond_rewrites.push(plan) };
    }

    let total_swaps = sel_swaps.saturating_add(diamond_swaps);
    if total_swaps == 0 {
        return Ok(SimdIdiomOutput {
            func: view.to_func_in(alloc),
            stats: SimdIdiomStats::default(),
        });
    }

    let mut func = view.to_func_in(alloc);
    clear_func_code(&mut func);

    let mut val_map = super::scratch_filled(len, NONE, wave_alloc);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));
        let term = range.end.saturating_sub(1);

        for inst in range.start..term {
            let mapped = if let Some(sr) = sel_rewrites.get(inst).copied().flatten() {
                let ty = Ty(at(view.tys, inst));
                let l_mapped = at(&val_map, to_idx(sr.lhs));
                let r_mapped = at(&val_map, to_idx(sr.rhs));
                let idx = to_u32(func.extra.len());
                if l_mapped == NONE {
                    fixups.push(ValFixup::Extra { pos: func.extra.len(), old_val: sr.lhs });
                    func.extra.push(0);
                } else {
                    func.extra.push(l_mapped);
                }
                if r_mapped == NONE {
                    fixups.push(ValFixup::Extra { pos: func.extra.len(), old_val: sr.rhs });
                    func.extra.push(0);
                } else {
                    func.extra.push(r_mapped);
                }
                push_inst(&mut func, sr.op, Flags::NONE, ty, idx, 0)
            } else {
                copy_remapped_with_fixups(&view, inst, &val_map, None, &mut func, &mut fixups)
            };
            set_at(&mut val_map, inst, mapped);
        }

        if let Some(Some(dr)) = diamond_rewrites.get(b) {
            let l_mapped = at(&val_map, to_idx(dr.lhs));
            let r_mapped = at(&val_map, to_idx(dr.rhs));
            let lo_v = if dr.need_min {
                let idx = to_u32(func.extra.len());
                if l_mapped == NONE {
                    fixups.push(ValFixup::Extra { pos: func.extra.len(), old_val: dr.lhs });
                    func.extra.push(0);
                } else {
                    func.extra.push(l_mapped);
                }
                if r_mapped == NONE {
                    fixups.push(ValFixup::Extra { pos: func.extra.len(), old_val: dr.rhs });
                    func.extra.push(0);
                } else {
                    func.extra.push(r_mapped);
                }
                push_inst(&mut func, dr.min_op, Flags::NONE, dr.elem_ty, idx, 0)
            } else {
                NONE
            };
            let hi_v = if dr.need_max {
                let idx = to_u32(func.extra.len());
                if l_mapped == NONE {
                    fixups.push(ValFixup::Extra { pos: func.extra.len(), old_val: dr.lhs });
                    func.extra.push(0);
                } else {
                    func.extra.push(l_mapped);
                }
                if r_mapped == NONE {
                    fixups.push(ValFixup::Extra { pos: func.extra.len(), old_val: dr.rhs });
                    func.extra.push(0);
                } else {
                    func.extra.push(r_mapped);
                }
                push_inst(&mut func, dr.max_op, Flags::NONE, dr.elem_ty, idx, 0)
            } else {
                NONE
            };

            let j_idx = to_u32(func.extra.len());
            func.extra.push(dr.merge_blk);
            func.extra.push(to_u32(dr.args.len()));
            for &arg in dr.args.iter() {
                match arg {
                    DiamondArg::PassThrough(old_v) => {
                        let m = at(&val_map, to_idx(old_v));
                        if m == NONE {
                            fixups.push(ValFixup::Extra { pos: func.extra.len(), old_val: old_v });
                            func.extra.push(0);
                        } else {
                            func.extra.push(m);
                        }
                    }
                    DiamondArg::Min => func.extra.push(lo_v),
                    DiamondArg::Max => func.extra.push(hi_v),
                }
            }
            let mapped = push_inst(&mut func, Op::Jump, Flags::NONE, Ty::NONE, j_idx, 0);
            set_at(&mut val_map, term, mapped);
        } else {
            let mapped = copy_remapped_with_fixups(&view, term, &val_map, None, &mut func, &mut fixups);
            set_at(&mut val_map, term, mapped);
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in lower_sorting_networks")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let cleaned = dead(func.view(), alloc)?;

    Ok(SimdIdiomOutput {
        func: cleaned,
        stats: SimdIdiomStats {
            tbl_loops: 0,
            dotprod_loops: 0,
            sort_swaps_canonicalized: total_swaps,
            crc32_loops: 0,
        },
    })
}

/// Emits a single branchless compare-exchange `(min(a, b), max(a, b))` into `b`.
#[inline]
fn emit_cas<A: Allocator + Copy, S: Sink<A>>(
    b: &mut Builder<A, S>,
    a: Value,
    c: Value,
    signed: bool,
) -> (Value, Value) {
    let (min_op, max_op) = if signed {
        (Op::Smin, Op::Smax)
    } else {
        (Op::Umin, Op::Umax)
    };
    let lo = b.binary(min_op, Flags::NONE, a, c);
    let hi = b.binary(max_op, Flags::NONE, a, c);
    (lo, hi)
}

/// Emits the optimal 5-comparator (depth-3) branchless sorting network on 4 integer scalar or
/// vector SSA values into `b`.
pub fn emit_sort4_values<A: Allocator + Copy, S: Sink<A>>(
    b: &mut Builder<A, S>,
    vals: [Value; 4],
    signed: bool,
) -> [Value; 4] {
    let [v0, v1, v2, v3] = vals;
    // Layer 1: (0, 1), (2, 3)
    let (a0, a1) = emit_cas(b, v0, v1, signed);
    let (a2, a3) = emit_cas(b, v2, v3, signed);
    // Layer 2: (0, 2), (1, 3)
    let (b0, b2) = emit_cas(b, a0, a2, signed);
    let (b1, b3) = emit_cas(b, a1, a3, signed);
    // Layer 3: (1, 2)
    let (c1, c2) = emit_cas(b, b1, b2, signed);
    [b0, c1, c2, b3]
}

/// Emits the optimal 19-comparator (depth-6) Batcher odd-even merge branchless sorting network on
/// 8 integer scalar or vector SSA values into `b`.
pub fn emit_sort8_values<A: Allocator + Copy, S: Sink<A>>(
    b: &mut Builder<A, S>,
    vals: [Value; 8],
    signed: bool,
) -> [Value; 8] {
    let [v0, v1, v2, v3, v4, v5, v6, v7] = vals;
    // Layers 1-3: sort [0..4] and [4..8] in parallel (10 comparators, depth 3).
    let [a0, a1, a2, a3] = emit_sort4_values(b, [v0, v1, v2, v3], signed);
    let [a4, a5, a6, a7] = emit_sort4_values(b, [v4, v5, v6, v7], signed);
    // Layer 4: merge evens and odds across halves (4 comparators).
    let (b0, b4) = emit_cas(b, a0, a4, signed);
    let (b1, b5) = emit_cas(b, a1, a5, signed);
    let (b2, b6) = emit_cas(b, a2, a6, signed);
    let (b3, b7) = emit_cas(b, a3, a7, signed);
    // Layer 5: finish sorting evens {0,2,4,6} and odds {1,3,5,7} (2 comparators).
    let (c2, c4) = emit_cas(b, b2, b4, signed);
    let (c3, c5) = emit_cas(b, b3, b5, signed);
    // Layer 6: resolve adjacent odd-even inversions (1,2), (3,4), (5,6) (3 comparators).
    let (d1, d2) = emit_cas(b, b1, c2, signed);
    let (d3, d4) = emit_cas(b, c3, c4, signed);
    let (d5, d6) = emit_cas(b, c5, b6, signed);
    [b0, d1, d2, d3, d4, d5, d6, b7]
}

fn check_sort_elem_ty(elem_ty: Ty) -> Result<(), SimplifyError> {
    if !elem_ty.is_valid()
        || elem_ty.is_none()
        || !elem_ty.is_int()
        || elem_ty.elem() == Scalar::I1
        || elem_ty.compound_row().is_some()
    {
        return Err(SimplifyError::Refused {
            inst: 0,
            what: "a non-integer element type for branchless sorting network",
        });
    }
    Ok(())
}

/// Builds a verified standalone branchless 4-element sorting network LIR function
/// `fn(x0, x1, x2, x3) -> (y0, y1, y2, y3)` of integer scalar or SIMD vector type `elem_ty`
/// using 5 compare-exchange stages (`Smin`/`Smax` or `Umin`/`Umax`, depth 3, zero branches).
pub fn emit_sort4_network<A: Allocator + Copy>(
    elem_ty: Ty,
    signed: bool,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    check_sort_elem_ty(elem_ty)?;
    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let p = Param::of(elem_ty);
    let sig = b.sig(Conv::C, Variadic::No, &[p, p, p, p], &[p, p, p, p]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let v0 = b.param(elem_ty);
    let v1 = b.param(elem_ty);
    let v2 = b.param(elem_ty);
    let v3 = b.param(elem_ty);
    let sorted = emit_sort4_values(&mut b, [v0, v1, v2, v3], signed);
    b.ret(&sorted);
    b.finish_checked().map_err(SimplifyError::Build)
}

/// Builds a verified standalone branchless 8-element sorting network LIR function
/// `fn(x0..x7) -> (y0..y7)` of integer scalar or SIMD vector type `elem_ty`
/// using 19 compare-exchange stages (Batcher odd-even merge, depth 6, zero branches).
pub fn emit_sort8_network<A: Allocator + Copy>(
    elem_ty: Ty,
    signed: bool,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    check_sort_elem_ty(elem_ty)?;
    let mut b = Builder::<A, Full>::new_in(64, alloc);
    let p = Param::of(elem_ty);
    let params = [p; 8];
    let sig = b.sig(Conv::C, Variadic::No, &params, &params);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let v0 = b.param(elem_ty);
    let v1 = b.param(elem_ty);
    let v2 = b.param(elem_ty);
    let v3 = b.param(elem_ty);
    let v4 = b.param(elem_ty);
    let v5 = b.param(elem_ty);
    let v6 = b.param(elem_ty);
    let v7 = b.param(elem_ty);
    let sorted = emit_sort8_values(&mut b, [v0, v1, v2, v3, v4, v5, v6, v7], signed);
    b.ret(&sorted);
    b.finish_checked().map_err(SimplifyError::Build)
}

// ============================================================================
// Idiom 4: Hardware `FEAT_CRC32` Reflected-Table Auto-Accelerator
// ============================================================================

/// Reflected IEEE 802.3 CRC-32 polynomial (`table[128]` for the standard 256-entry table).
const CRC32_IEEE_POLY: u64 = 0xEDB8_8320;

/// Reflected Castagnoli CRC-32C polynomial (`table[128]` for the Castagnoli 256-entry table).
const CRC32_CASTAGNOLI_POLY: u64 = 0x82F6_3B78;

fn crc_pair(view: &View<'_>, v: Value, op: Op) -> Option<(Value, Value)> {
    if view.op(v.index()) != op || view.flags(v.index()) != Flags::NONE {
        return None;
    }
    let mut args = view.operands(v.index());
    Some((args.value(), args.value()))
}

fn crc_mask(view: &View<'_>, v: Value, mask: u64) -> Option<Value> {
    let (a, b) = crc_pair(view, v, Op::And)?;
    if Narrow.const_u64(view, b.index()) == Some(mask) {
        Some(a)
    } else {
        (Narrow.const_u64(view, a.index()) == Some(mask)).then_some(b)
    }
}

/// Return the source of the tested low bit and whether true means the bit is clear.
fn crc_test(view: &View<'_>, cond: Value) -> Option<(Value, bool)> {
    let mut args = view.operands(cond.index());
    if view.op(cond.index()) == Op::Trunc {
        let v = args.value();
        return Some((crc_mask(view, v, 1).unwrap_or(v), false));
    }
    if view.op(cond.index()) != Op::Icmp {
        return None;
    }
    let cmp = args.int_cond();
    if !matches!(cmp, IntCond::Eq | IntCond::Ne) {
        return None;
    }
    let (a, b) = (args.value(), args.value());
    for (bit, k) in [(a, b), (b, a)] {
        if let Some(n @ 0..=1) = Narrow.const_u64(view, k.index()) {
            return Some((crc_mask(view, bit, 1)?, (cmp == IntCond::Eq) == (n == 0)));
        }
    }
    None
}

/// Normalize both select polarities to (bit source, set arm, clear arm).
fn crc_select(view: &View<'_>, v: Value) -> Option<(Value, Value, Value)> {
    let mut args = view.operands(v.index());
    let (src, invert) = crc_test(view, args.value())?;
    let (t, f) = (args.value(), args.value());
    Some(if invert { (src, f, t) } else { (src, t, f) })
}

fn crc_sign_mask(view: &View<'_>, mask: Value) -> Option<Value> {
    let op = view.op(mask.index());
    if view.flags(mask.index()) != Flags::NONE {
        return None;
    }
    let mut args = view.operands(mask.index());
    if op == Op::Neg {
        return crc_mask(view, args.value(), 1);
    }
    if op == Op::Sub && Narrow.const_u64(view, args.value().index()) == Some(0) {
        return crc_mask(view, args.value(), 1);
    }
    if op == Op::Sext {
        let cond = args.value();
        if view.ty(cond) == Ty::I1 {
            let (src, invert) = crc_test(view, cond)?;
            return (!invert).then_some(src);
        }
    }
    if op == Op::Ashr {
        let top = u64::from(view.ty(mask).bits(view.head.ptr_bits) - 1);
        let (src, left) = crc_pair(view, args.value(), Op::Shl)?;
        if Narrow.const_u64(view, left.index()) == Some(top)
            && Narrow.const_u64(view, args.value().index()) == Some(top)
        {
            return Some(crc_mask(view, src, 1).unwrap_or(src));
        }
    }
    None
}

/// Recover (shift, bit source, polynomial) from either a selected result or a masked XOR.
fn crc_feedback(view: &View<'_>, v: Value) -> Option<(Value, Value, u64)> {
    let constant = |x: Value| Narrow.const_u64(view, x.index());
    if view.op(v.index()) == Op::Select {
        let (src, set, clear) = crc_select(view, v)?;
        let (a, b) = crc_pair(view, set, Op::Xor)?;
        let poly = if a == clear { b } else if b == clear { a } else { return None };
        return Some((clear, src, constant(poly)?));
    }
    let (a, b) = crc_pair(view, v, Op::Xor)?;
    let (shift, feedback) = if view.op(a.index()) == Op::Lshr { (a, b) } else { (b, a) };
    if view.op(feedback.index()) == Op::Select {
        let (src, set, clear) = crc_select(view, feedback)?;
        return (constant(clear) == Some(0)).then_some((shift, src, constant(set)?));
    }
    let (l, r) = crc_pair(view, feedback, Op::And)?;
    let (mask, poly) = if let Some(k) = constant(l) { (r, k) } else { (l, constant(r)?) };
    Some((shift, crc_sign_mask(view, mask)?, poly))
}

#[derive(Clone, Copy)]
struct CrcByte {
    intrinsic: &'static str,
    acc: Value,
    byte: Option<Value>,
}

/// Prove that truncating an i64 input cannot discard bits that would shift into the CRC.
fn crc_fits(view: &View<'_>, v: Value, bits: u32, replaced: &[u32]) -> bool {
    let limit = (1u64 << bits) - 1;
    if view.ty(v).bits(view.head.ptr_bits) <= bits
        || (bits >= 32 && at(replaced, v.index()) != 0)
        || crc_mask(view, v, limit).is_some()
    {
        return true;
    }
    if view.op(v.index()) == Op::Zext {
        return view.ty(view.operands(v.index()).value()).bits(view.head.ptr_bits) <= bits;
    }
    Narrow.const_u64(view, v.index()).is_some_and(|k| k <= limit)
}

fn match_crc_byte(view: &View<'_>, mut state: Value, replaced: &[u32]) -> Option<CrcByte> {
    if !matches!(view.ty(state), Ty::I32 | Ty::I64) {
        return None;
    }
    let mut poly = None;
    let mut required_shift = None;
    for _ in 0..8 {
        if at(replaced, state.index()) != 0 {
            return None;
        }
        let (shift, src, k) = crc_feedback(view, state)?;
        if !matches!(k, CRC32_IEEE_POLY | CRC32_CASTAGNOLI_POLY)
            || poly.is_some_and(|p| p != k)
            || required_shift.is_some_and(|s| s != shift)
        {
            return None;
        }
        let (input, amount) = crc_pair(view, shift, Op::Lshr)?;
        if Narrow.const_u64(view, amount.index()) != Some(1) {
            return None;
        }
        // Both polynomials are even, so a preceding step's pre-XOR shift has
        // the same low bit as its result. Require that exact shift on the next visit.
        required_shift = (src != input).then_some(src);
        poly = Some(k);
        state = input;
    }
    if required_shift.is_some() {
        return None;
    }
    let intrinsic = if poly? == CRC32_IEEE_POLY { A64_CRC32B_INTRINSIC } else { A64_CRC32CB_INTRINSIC };
    if at(replaced, state.index()) != 0 {
        return Some(CrcByte { intrinsic, acc: state, byte: None });
    }
    // CRC32B starts with acc ^ zext(byte). Without a proven byte operand the
    // entire initial state is the accumulator and XOR with zero is the identity.
    if let Some((a, b)) = crc_pair(view, state, Op::Xor) {
        for (acc, byte) in [(a, b), (b, a)] {
            if crc_fits(view, acc, 32, replaced) && crc_fits(view, byte, 8, replaced) {
                return Some(CrcByte { intrinsic, acc, byte: Some(byte) });
            }
        }
        if crc_fits(view, a, 32, replaced) && crc_fits(view, b, 32, replaced) {
            return Some(CrcByte { intrinsic, acc: state, byte: None });
        }
    }
    crc_fits(view, state, 32, replaced).then_some(CrcByte { intrinsic, acc: state, byte: None })
}

/// Fold eight reflected steps on a verified function when FEAT_CRC32 is available.
/// Only the final definition changes. DCE may remove intermediate values with no other users.
pub fn lower_crc_unrolled<A: Allocator + Copy>(func: &mut Func<A>) -> bool {
    let view = func.view();
    let alloc = *func.allocator();
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut plans = super::scratch_vec(0, wave_alloc);
    let mut map = super::scratch_vec(0, wave_alloc);
    for i in 0..view.len() {
        if !matches!(view.op(i), Op::Xor | Op::Select) {
            continue;
        }
        let Some(plan) = match_crc_byte(&view, Value(to_u32(i)), &map) else {
            continue;
        };
        if map.is_empty() {
            map = super::scratch_filled(view.len(), 0u32, wave_alloc);
        }
        // Mark the end of each non-overlapping byte. Count the call itself plus
        // a zero byte or an existing operand. For i64 both arguments require
        // an instruction (trunc or zero), and the result requires a zext.
        let count = if view.ty(plan.acc) == Ty::I64 { 4 } else { 1 + u32::from(plan.byte.is_none()) };
        set_at(&mut map, i, count);
        with alloc = wave_alloc { plans.push((i, plan)) };
    }
    if plans.is_empty() {
        return false;
    }
    // Number all outputs up front so forward references and escaping intermediates
    // follow the same remapping as ordinary operands.
    let mut next = 0u32;
    for n in map.iter_mut() {
        let Some(end) = next.checked_add((*n).max(1)) else {
            return false;
        };
        next = end;
        *n = next - 1;
    }
    let mapped = |v: Value| at(&map, v.index());
    let mut out = view.to_func_in(alloc);
    clear_func_code(&mut out);
    let mut plans = plans.iter().copied().peekable();
    for b in 0..view.blocks() {
        out.block_starts.push(to_u32(out.ops.len()));
        out.block_kinds.push(at(view.block_kinds, b));
        for i in view.block(Block(to_u32(b))) {
            if let Some((_, plan)) = plans.next_if(|&(idx, _)| idx == i) {
                let wide = view.ty(plan.acc) == Ty::I64;
                let mut word = |v| {
                    if wide { push_unary(&mut out, Op::Trunc, Ty::I32, mapped(v)) } else { mapped(v) }
                };
                let acc = word(plan.acc);
                let byte = plan.byte.map(word).unwrap_or_else(|| push_iconst(&mut out, Ty::I32, 0));
                let id = ensure_intrinsic(&mut out, plan.intrinsic, &[Ty::I32, Ty::I32], Ty::I32);
                let crc = push_target_intrinsic(&mut out, id, Ty::I32, &[acc, byte]);
                if wide {
                    push_unary(&mut out, Op::Zext, Ty::I64, crc);
                }
            } else {
                let copied = super::dce::copy_remapped_impl::<A, core::convert::Infallible>(
                    &view, i, &mut out, |v, _, _| Ok(at(&map, to_idx(v))),
                    |block, _, _| Ok(block), super::dce::EdgeEdit::Keep,
                );
                match copied {
                    Ok(_) => {}
                    Err(never) => match never {},
                }
            }
        }
    }
    *func = out;
    true
}

/// Minimum remaining byte count to enter the 256-entry proof + 4x-unrolled `crc32x` fast path.
const CRC32_MIN_BYTES: u64 = 64;

/// Number of basic blocks inserted per transformed CRC-32 table loop:
/// `crc_gate` + `crc_probe_ieee` + `crc_probe_castagnoli` + 2 x 7-block verify+fast subgraphs.
const CRC32_EXTRA_BLOCKS: usize = 17;

#[derive(Clone, Copy)]
enum CrcPreTerm {
    Jump,
    Br {
        cond: u32,
        hdr_on_true: bool,
        other_blk: u32,
        other_args_at: usize,
        other_argc: usize,
    },
}

#[derive(Clone, Copy)]
enum CrcIvKind {
    Counted { src_base: u32 },
    Pointer { len_val: Option<u32> },
}

#[derive(Clone, Copy)]
struct Crc32Plan {
    shape: LoopShape,
    pre_term: CrcPreTerm,
    iv_kind: CrcIvKind,
    preheader: u32,
    header: u32,
    body: u32,
    iv_pos: usize,
    iv_init: u32,
    iv_next: u32,
    bound: u32,
    crc_init: u32,
    crc_next: u32,
    src_off: i32,
    table: StaticTable,
    stay_on_true: bool,
    single_exit_argc: usize,
    single_exit_args: [u32; 4],
    direct_crc_escape: bool,
}

#[inline]
fn ordered_crc_header_args(iv_pos: usize, iv_val: EmitVal, crc_val: EmitVal) -> [EmitVal; 2] {
    if iv_pos == 0 {
        [iv_val, crc_val]
    } else {
        [crc_val, iv_val]
    }
}

#[inline]
fn is_crc_lshr8(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    val: u32,
    crc_param: u32,
    body: u32,
) -> bool {
    let vi = to_idx(val);
    if at(&cfg.inst_block, vi) != body || view.op(vi) != Op::Lshr {
        return false;
    }
    let pos = to_idx(at(view.data, vi));
    at(view.extra, pos) == crc_param && Narrow.const_u64(view, to_idx(at(view.extra, pos + 1))) == Some(8)
}

/// Unwraps `Shl(idx, 2)` or `Mul(idx, 4)` (optionally wrapped in a single `Zext`).
fn match_crc_table_scaled_idx(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    scaled_idx: u32,
    body: u32,
) -> Option<u32> {
    let mut cur = to_idx(scaled_idx);
    if at(&cfg.inst_block, cur) == body && view.op(cur) == Op::Zext {
        cur = to_idx(at(view.data, cur));
    }
    if at(&cfg.inst_block, cur) != body {
        return None;
    }
    let op = view.op(cur);
    // Check the scale itself. A later Zext cannot undo i8 wrapping.
    if !matches!(op, Op::Shl | Op::Mul) || Ty(at(view.tys, cur)).bits(view.head.ptr_bits) < 16 {
        return None;
    }
    let pos = to_idx(at(view.data, cur));
    let (l, r) = (at(view.extra, pos), at(view.extra, pos + 1));
    if op == Op::Shl {
        (Narrow.const_u64(view, to_idx(r)) == Some(2)).then_some(l)
    } else if Narrow.const_u64(view, to_idx(r)) == Some(4) {
        Some(l)
    } else {
        (Narrow.const_u64(view, to_idx(l)) == Some(4)).then_some(r)
    }
}

/// True iff `val` extracts the low 8 bits of `crc_param` (requiring an explicit `Trunc(_, i8)` or
/// `And(_, 0xff)` unless `masked_outside` is already true).
fn is_crc_low8(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    val: u32,
    crc_param: u32,
    body: u32,
    masked_outside: bool,
) -> bool {
    let mut cur = val;
    let mut saw_mask8 = masked_outside;
    for _ in 0..4 {
        if cur == crc_param {
            return saw_mask8;
        }
        let ci = to_idx(cur);
        if at(&cfg.inst_block, ci) != body {
            return false;
        }
        if view.op(ci) == Op::Zext {
            cur = at(view.data, ci);
        } else if view.op(ci) == Op::Trunc {
            let bits = Ty(at(view.tys, ci)).bits(64);
            if bits < 8 {
                return false;
            }
            saw_mask8 |= bits == 8;
            cur = at(view.data, ci);
        } else if let Some(src) = crc_mask(view, Value(cur), 0xff) {
            saw_mask8 = true;
            cur = src.0;
        } else {
            return false;
        }
    }
    cur == crc_param && saw_mask8
}

/// Traces a zero-extended byte value (optionally masked by `0xff`) to its non-volatile `Ty::I8` load.
fn match_crc_byte_load_val(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    val: u32,
    body: u32,
) -> Option<usize> {
    let mut cur = to_idx(val);
    for _ in 0..3 {
        if at(&cfg.inst_block, cur) != body {
            return None;
        }
        if view.op(cur) == Op::Zext {
            cur = to_idx(at(view.data, cur));
        } else if view.op(cur) == Op::And {
            cur = crc_mask(view, Value(to_u32(cur)), 0xff)?.index();
        } else {
            break;
        }
    }
    if at(&cfg.inst_block, cur) == body
        && view.op(cur) == Op::Load
        && Ty(at(view.tys, cur)) == Ty::I8
        && !Flags(at(view.flags, cur)).contains(Flags::VOLATILE)
    {
        Some(cur)
    } else {
        None
    }
}

/// Matches all commutative index forms of `((crc as u8) ^ b) as usize` feeding `table[idx]`:
/// - `Xor(Zext(Trunc(I8, crc)), Zext(b))`
/// - `Zext(Xor(Trunc(I8, crc), b))`
/// - `Xor(And(Zext(crc), 0xff), Zext(b))` / `Xor(Zext(And(crc, 0xff)), Zext(b))`
/// - `Zext(And(Xor(crc, Zext(b)), 0xff))`
/// - `And(Xor(Zext(crc), Zext(b)), 0xff)`
/// - `Zext(Trunc(I8, Xor(crc, Zext(b))))`
fn match_crc_byte_xor_idx(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    idx: u32,
    crc_param: u32,
    body: u32,
) -> Option<usize> {
    let mut cur = to_idx(unwrap_unit_scale(view, cfg, idx, body));
    let mut masked_outside = false;
    for _ in 0..3 {
        if at(&cfg.inst_block, cur) != body {
            return None;
        }
        if view.op(cur) == Op::Zext {
            cur = to_idx(at(view.data, cur));
        } else if view.op(cur) == Op::Trunc && Ty(at(view.tys, cur)) == Ty::I8 {
            masked_outside = true;
            cur = to_idx(at(view.data, cur));
        } else if let Some(src) = crc_mask(view, Value(to_u32(cur)), 0xff) {
            masked_outside = true;
            cur = src.index();
        } else {
            break;
        }
    }
    if at(&cfg.inst_block, cur) != body || view.op(cur) != Op::Xor {
        return None;
    }
    if Ty(at(view.tys, cur)) == Ty::I8 {
        masked_outside = true;
    }
    let xat = to_idx(at(view.data, cur));
    let (xl, xr) = (at(view.extra, xat), at(view.extra, xat + 1));
    for (crc, byte) in [(xl, xr), (xr, xl)] {
        if is_crc_low8(view, cfg, crc, crc_param, body, masked_outside) {
            if let Some(b_load) = match_crc_byte_load_val(view, cfg, byte, body) {
                return Some(b_load);
            }
        }
    }
    None
}

/// If `end_ptr` is `PtrAdd(p_init, len_i64)` where `len_i64` is ready invariant at `preheader`,
/// returns `Some(len_i64)` so the fast path avoids `PtrAddr` completely (preserving provenance).
fn match_ptr_end_len(
    view: &View<'_>,
    cfg: &CfgInfo<'_, impl Allocator>,
    p_init: u32,
    end_ptr: u32,
    preheader: u32,
) -> Option<u32> {
    let ei = to_idx(end_ptr);
    if view.op(ei) != Op::PtrAdd {
        return None;
    }
    let pat = to_idx(at(view.data, ei));
    let (base, by) = (at(view.extra, pat), at(view.extra, pat + 1));
    if base == p_init
        && Ty(at(view.tys, to_idx(by))) == Ty::I64
        && is_ready_invariant(&cfg.inst_block, &cfg.cfg, by, preheader)
    {
        Some(by)
    } else {
        None
    }
}

fn find_crc32_table_loop(view: &View<'_>, cfg: &CfgInfo<'_, impl Allocator>) -> Option<Crc32Plan> {
    for h in 1..view.blocks() {
        let header = to_u32(h);
        if view.block_kind(Block(header)) != BlockKind::Normal {
            continue;
        }
        let &[p0, p1] = cfg.cfg.preds(header) else { continue; };
        let (preheader, body) = if cfg.cfg.dominates(header, p1) && !cfg.cfg.dominates(header, p0) {
            (p0, p1)
        } else if cfg.cfg.dominates(header, p0) && !cfg.cfg.dominates(header, p1) {
            (p1, p0)
        } else {
            continue;
        };
        if preheader == header || preheader == body || view.block_kind(Block(body)) != BlockKind::Normal {
            continue;
        }

        let h_params = view.params(Block(header));
        if h_params.len() != 2 {
            continue;
        }

        // `preheader` may end with either `Jump(header, args)` or `Br(cond, header(args), other)` /
        // `Br(cond, other, header(args))` (the rotated empty-slice guard).
        let pre_term_inst = view.terminator(Block(preheader));
        let (pre_term, pre_args_at) = if view.op(pre_term_inst) == Op::Jump {
            let pat = to_idx(at(view.data, pre_term_inst));
            if at(view.extra, pat) != header || to_idx(at(view.extra, pat + 1)) != 2 {
                continue;
            }
            (CrcPreTerm::Jump, pat + 2)
        } else if view.op(pre_term_inst) == Op::Br {
            let bat = to_idx(at(view.data, pre_term_inst));
            let cond = at(view.extra, bat);
            let t_blk = at(view.extra, bat + 1);
            let t_argc = to_idx(at(view.extra, bat + 2));
            let f_at = bat + 3 + t_argc;
            let f_blk = at(view.extra, f_at);
            let f_argc = to_idx(at(view.extra, f_at + 1));
            if t_blk == header && f_blk != header && t_argc == 2 {
                (
                    CrcPreTerm::Br {
                        cond,
                        hdr_on_true: true,
                        other_blk: f_blk,
                        other_args_at: f_at + 2,
                        other_argc: f_argc,
                    },
                    bat + 3,
                )
            } else if f_blk == header && t_blk != header && f_argc == 2 {
                (
                    CrcPreTerm::Br {
                        cond,
                        hdr_on_true: false,
                        other_blk: t_blk,
                        other_args_at: bat + 3,
                        other_argc: t_argc,
                    },
                    f_at + 2,
                )
            } else {
                continue;
            }
        } else {
            continue;
        };

        let h_range = view.block(Block(header));
        let Some(h_term) = h_range.end.checked_sub(1) else {
            continue;
        };
        if view.op(h_term) != Op::Br {
            continue;
        }
        let h_at = to_idx(at(view.data, h_term));
        let raw_cmp_val = at(view.extra, h_at);
        let t_blk = at(view.extra, h_at + 1);
        let t_argc = to_idx(at(view.extra, h_at + 2));
        let f_at = h_at + 3 + t_argc;
        let f_blk = at(view.extra, f_at);
        let f_argc = to_idx(at(view.extra, f_at + 1));

        let (shape, latch_args_at, stay_on_true, single_exit_argc, single_exit_args) = if body == header {
            let mut ex_args = [0u32; 4];
            if t_blk == header && f_blk != header && f_blk != preheader && t_argc == 2 && f_argc <= 4 {
                for k in 0..f_argc {
                    set_at(&mut ex_args, k, at(view.extra, f_at + 2 + k));
                }
                (LoopShape::SingleBlock { exit: f_blk }, h_at + 3, true, f_argc, ex_args)
            } else if f_blk == header && t_blk != header && t_blk != preheader && f_argc == 2 && t_argc <= 4 {
                for k in 0..t_argc {
                    set_at(&mut ex_args, k, at(view.extra, h_at + 3 + k));
                }
                (LoopShape::SingleBlock { exit: t_blk }, f_at + 2, false, t_argc, ex_args)
            } else {
                continue;
            }
        } else {
            if cfg.cfg.preds(body).len() != 1
                || !view.params(Block(body)).is_empty()
            {
                continue;
            }
            let b_term = view.terminator(Block(body));
            if view.op(b_term) != Op::Jump {
                continue;
            }
            let latch_at = to_idx(at(view.data, b_term));
            if at(view.extra, latch_at) != header || to_idx(at(view.extra, latch_at + 1)) != 2 {
                continue;
            }
            let hdr_pure = (h_range.start..h_term).all(|inst| {
                matches!(
                    view.op(inst),
                    Op::Param | Op::Icmp | Op::PtrAddr | Op::Not | Op::Xor | Op::Zext | Op::Iconst | Op::IconstWide
                )
            });
            if !hdr_pure {
                continue;
            }
            let body_on_true = if t_blk == body && t_argc == 0 && f_blk != body && f_blk != header {
                true
            } else if f_blk == body && f_argc == 0 && t_blk != body && t_blk != header {
                false
            } else {
                continue;
            };
            (LoopShape::HeaderBody, latch_at + 2, body_on_true, 0, [0u32; 4])
        };

        let (inner_cmp, flipped) = BoolMode::Basic.unwrap_bool_cond(view, raw_cmp_val);
        let stay_cond = stay_on_true ^ flipped;
        let cmp_inst = to_idx(inner_cmp);
        if view.op(cmp_inst) != Op::Icmp {
            continue;
        }
        let cmp_at = to_idx(at(view.data, cmp_inst));
        let Some(cond) = IntCond::from_word(at(view.extra, cmp_at)) else {
            continue;
        };
        let cmp_a = at(view.extra, cmp_at + 1);
        let cmp_b = at(view.extra, cmp_at + 2);

        // Identify the primary IV (`Ty::PTR` or `Ty::I64`) and the `Ty::I32` CRC accumulator param.
        let mut found_iv: Option<(usize, u32, u32, u32, u32, bool)> = None;
        for pos in 0..2usize {
            let p_idx = h_params.start + pos;
            let p_inst = to_u32(p_idx);
            let p_ty = Ty(at(view.tys, p_idx));
            let p_init = at(view.extra, pre_args_at + pos);
            let p_next = at(view.extra, latch_args_at + pos);
            if !is_ready_invariant(&cfg.inst_block, &cfg.cfg, p_init, preheader) {
                continue;
            }
            let cmp_target = match shape {
                LoopShape::HeaderBody => p_inst,
                LoopShape::SingleBlock { .. } => p_next,
            };
            if p_ty == Ty::PTR && is_ptr_step1(view, cfg, body, p_next, p_inst) {
                let ua = unwrap_ptr_addr(view, cmp_a);
                let ub = unwrap_ptr_addr(view, cmp_b);
                let end_opt = if stay_cond {
                    if ua == cmp_target && matches!(cond, IntCond::Ult | IntCond::Ne) {
                        Some(ub)
                    } else if ub == cmp_target && matches!(cond, IntCond::Ugt | IntCond::Ne) {
                        Some(ua)
                    } else {
                        None
                    }
                } else if ua == cmp_target && matches!(cond, IntCond::Uge | IntCond::Eq) {
                    Some(ub)
                } else if ub == cmp_target && matches!(cond, IntCond::Ule | IntCond::Eq) {
                    Some(ua)
                } else {
                    None
                };
                let Some(end_ptr) = end_opt else { continue; };
                if Ty(at(view.tys, to_idx(end_ptr))) == Ty::PTR
                    && is_ready_invariant(&cfg.inst_block, &cfg.cfg, end_ptr, preheader)
                {
                    found_iv = Some((pos, p_inst, p_init, p_next, end_ptr, true));
                    break;
                }
            } else if p_ty == Ty::I64 && is_int_step1(view, cfg, body, p_next, p_inst) {
                let bound_opt = if stay_cond {
                    if cmp_a == cmp_target && matches!(cond, IntCond::Ult | IntCond::Ne) {
                        Some(cmp_b)
                    } else if cmp_b == cmp_target && matches!(cond, IntCond::Ugt | IntCond::Ne) {
                        Some(cmp_a)
                    } else {
                        None
                    }
                } else if cmp_a == cmp_target && matches!(cond, IntCond::Uge | IntCond::Eq) {
                    Some(cmp_b)
                } else if cmp_b == cmp_target && matches!(cond, IntCond::Ule | IntCond::Eq) {
                    Some(cmp_a)
                } else {
                    None
                };
                let Some(bnd) = bound_opt else { continue; };
                if Ty(at(view.tys, to_idx(bnd))) == Ty::I64
                    && is_ready_invariant(&cfg.inst_block, &cfg.cfg, bnd, preheader)
                {
                    found_iv = Some((pos, p_inst, p_init, p_next, bnd, false));
                    break;
                }
            }
        }
        let Some((iv_pos, iv_inst, iv_init, iv_next, bound, is_ptr_iv)) = found_iv else {
            continue;
        };

        let crc_pos = 1 - iv_pos;
        let crc_idx = h_params.start + crc_pos;
        if Ty(at(view.tys, crc_idx)) != Ty::I32 {
            continue;
        }
        let crc_inst = to_u32(crc_idx);
        let crc_init = at(view.extra, pre_args_at + crc_pos);
        let crc_next = at(view.extra, latch_args_at + crc_pos);
        if !is_ready_invariant(&cfg.inst_block, &cfg.cfg, crc_init, preheader) {
            continue;
        }

        // Match `crc_next = Xor(table_load, Lshr(crc_param, 8))` (commutative).
        let upd = to_idx(crc_next);
        if at(&cfg.inst_block, upd) != body
            || view.op(upd) != Op::Xor
            || Ty(at(view.tys, upd)) != Ty::I32
        {
            continue;
        }
        let uat = to_idx(at(view.data, upd));
        let (ul, ur) = (at(view.extra, uat), at(view.extra, uat + 1));
        let table_load_inst = if is_crc_lshr8(view, cfg, ur, crc_inst, body) {
            to_idx(ul)
        } else if is_crc_lshr8(view, cfg, ul, crc_inst, body) {
            to_idx(ur)
        } else {
            continue;
        };

        // `table_load_inst` must be a non-volatile `Ty::I32` load from `PtrAdd(table_base, idx * 4)`.
        if at(&cfg.inst_block, table_load_inst) != body
            || view.op(table_load_inst) != Op::Load
            || Ty(at(view.tys, table_load_inst)) != Ty::I32
            || Flags(at(view.flags, table_load_inst)).contains(Flags::VOLATILE)
        {
            continue;
        }
        let tlat = to_idx(at(view.data, table_load_inst));
        let t_ptr = to_idx(at(view.extra, tlat));
        let table_off = i32::from_ne_bytes(at(view.extra, tlat + 1).to_ne_bytes());
        if at(&cfg.inst_block, t_ptr) != body || view.op(t_ptr) != Op::PtrAdd {
            continue;
        }
        let tpat = to_idx(at(view.data, t_ptr));
        let (table_base, scaled_idx) = (at(view.extra, tpat), at(view.extra, tpat + 1));
        if !is_ready_invariant(&cfg.inst_block, &cfg.cfg, table_base, preheader) {
            continue;
        }
        let Some(table) = StaticTable::checked(view, table_base, table_off, 256 * 4) else {
            continue;
        };
        let Some(raw_idx) = match_crc_table_scaled_idx(view, cfg, scaled_idx, body) else {
            continue;
        };
        let Some(byte_load_inst) = match_crc_byte_xor_idx(view, cfg, raw_idx, crc_inst, body) else {
            continue;
        };
        if byte_load_inst == table_load_inst {
            continue;
        }

        // Verify `byte_load_inst` is a unit-stride byte stream driven by `iv_inst`.
        let blat = to_idx(at(view.data, byte_load_inst));
        let b_ptr = at(view.extra, blat);
        let b_off = i32::from_ne_bytes(at(view.extra, blat + 1).to_ne_bytes());
        let (iv_kind, src_off) = if is_ptr_iv {
            let mut cur = b_ptr;
            let mut total_off = b_off;
            let mut matched = false;
            for _ in 0..2 {
                if cur == iv_inst {
                    matched = true;
                    break;
                }
                let ci = to_idx(cur);
                if view.op(ci) == Op::PtrAdd {
                    let pat = to_idx(at(view.data, ci));
                    let (base, by) = (at(view.extra, pat), at(view.extra, pat + 1));
                    let Some(c) = const_i64(view, to_idx(by)) else { break; };
                    let Ok(c32) = i32::try_from(c) else { break; };
                    let Some(sum) = total_off.checked_add(c32) else { break; };
                    cur = base;
                    total_off = sum;
                    continue;
                }
                break;
            }
            if !matched {
                continue;
            }
            let len_val = match_ptr_end_len(view, cfg, iv_init, bound, preheader);
            (CrcIvKind::Pointer { len_val }, total_off)
        } else {
            let bi = to_idx(b_ptr);
            if view.op(bi) != Op::PtrAdd {
                continue;
            }
            let pat = to_idx(at(view.data, bi));
            let src_base = at(view.extra, pat);
            let idx = unwrap_unit_scale(view, cfg, at(view.extra, pat + 1), body);
            if idx != iv_inst || !is_ready_invariant(&cfg.inst_block, &cfg.cfg, src_base, preheader) {
                continue;
            }
            (CrcIvKind::Counted { src_base }, b_off)
        };

        // Purity check: no stores, calls, traps, intrinsics, or other loads in `body`.
        let b_range = view.block(Block(body));
        let b_term = b_range.end.saturating_sub(1);
        let is_single = matches!(shape, LoopShape::SingleBlock { .. });
        let body_ok = (b_range.start..b_term).all(|k| {
            k == byte_load_inst
                || k == table_load_inst
                || matches!(
                    view.op(k),
                    Op::PtrAdd
                        | Op::And
                        | Op::Lshr
                        | Op::Shl
                        | Op::Zext
                        | Op::Trunc
                        | Op::Add
                        | Op::Mul
                        | Op::Xor
                        | Op::Iconst
                        | Op::IconstWide
                        | Op::Freeze
                        | Op::Assume
                )
                || (is_single
                    && matches!(view.op(k), Op::Param | Op::Icmp | Op::PtrAddr | Op::Not))
        });
        if !body_ok {
            continue;
        }

        // For `SingleBlock`, check exit arguments and any direct escape of `crc_next`.
        let mut direct_crc_escape = false;
        if let LoopShape::SingleBlock { exit } = shape {
            let Some(&escapes) = cfg.escapes.get(h) else { continue };
            direct_crc_escape = match escapes {
                Escapes::None => false,
                Escapes::One(v) if v == crc_next => true,
                Escapes::One(_) | Escapes::Multiple => continue,
            };
            if direct_crc_escape {
                let sole_pred_hdr = cfg.cfg.preds(exit) == [header];
                if !sole_pred_hdr || view.block_kind(Block(exit)) != BlockKind::Normal {
                    continue;
                }
            }
            let exit_args_ok = (0..single_exit_argc).all(|k| {
                let ea = at(&single_exit_args, k);
                ea == crc_next || is_ready_invariant(&cfg.inst_block, &cfg.cfg, ea, preheader)
            });
            if !exit_args_ok {
                continue;
            }
        }

        return Some(Crc32Plan {
            shape,
            pre_term,
            iv_kind,
            preheader,
            header,
            body,
            iv_pos,
            iv_init,
            iv_next,
            bound,
            crc_init,
            crc_next,
            src_off,
            table,
            stay_on_true,
            single_exit_argc,
            single_exit_args,
            direct_crc_escape,
        });
    }
    None
}

#[derive(Clone, Copy)]
struct CrcEmitCtx {
    plan: Crc32Plan,
    orig_hdr_new: u32,
    orig_exit_new: u32,
    orig_iv_init: EmitVal,
    orig_bound: EmitVal,
    crc_init: EmitVal,
    rem: EmitVal,
    table_base_adj: EmitVal,
    k0_32: u32,
    k1_32: u32,
    k256_32: u32,
    k2_64: u32,
    orig_pre_args: [EmitVal; 2],
}

/// Emits the 7-block exact 256-entry proof + 4x-unrolled 32 B/iter + 8 B/iter hardware
/// `crc32x`/`crc32cx` subgraph starting at block `base_blk`.
fn emit_verify_and_fast_crc_path<A: Allocator>(
    func: &mut Func<A>,
    val_map: &[u32],
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
    ctx: CrcEmitCtx,
    base_blk: u32,
    crc_b_id: IntrinsicId,
    crc_x_id: IntrinsicId,
) {
    let verify_hdr_blk = base_blk;
    let verify_check_blk = base_blk + 1;
    let fast_pre_blk = base_blk + 2;
    let fast32_loop_blk = base_blk + 3;
    let fast8_check_blk = base_blk + 4;
    let fast8_loop_blk = base_blk + 5;
    let tail_check_blk = base_blk + 6;

    // 0. `verify_hdr(i: I32, diff: I32)`: prove `table[i] == crc32{,c}b(0, i)` for all 256 entries.
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    let i_v = push_inst(func, Op::Param, Flags::NONE, Ty::I32, 0, 0);
    let diff_v = push_inst(func, Op::Param, Flags::NONE, Ty::I32, 0, 0);
    let exp = push_target_intrinsic(func, crc_b_id, Ty::I32, &[ctx.k0_32, i_v]);
    let i64_v = push_unary(func, Op::Zext, Ty::I64, i_v);
    let off = push_bin(func, Op::Shl, Flags::NONE, Ty::I64, i64_v, ctx.k2_64);
    let addr = push_bin_emit(func, Op::PtrAdd, Flags::NONE, Ty::PTR, ctx.table_base_adj, EmitVal::New(off), fixups);
    // Scalar alignment and range promises need not hold for every entry.
    let act = push_load(func, Ty::I32, addr, 0, 0);
    let mismatch = push_bin(func, Op::Xor, Flags::NONE, Ty::I32, exp, act);
    let diff_next = push_bin(func, Op::Or, Flags::NONE, Ty::I32, diff_v, mismatch);
    let i_next = push_bin(func, Op::Add, Flags::NONE, Ty::I32, i_v, ctx.k1_32);
    let more_v = push_icmp(func, IntCond::Ult, i_next, ctx.k256_32);
    push_br(func, more_v, verify_hdr_blk, &[i_next, diff_next], verify_check_blk, &[diff_next]);

    // 1. `verify_check(diff: I32)`: enter fast path iff `diff == 0`; else fall back to scalar loop.
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    let diff_final = push_inst(func, Op::Param, Flags::NONE, Ty::I32, 0, 0);
    let table_exact = push_icmp(func, IntCond::Eq, diff_final, ctx.k0_32);
    push_br_emit(
        func,
        EmitVal::New(table_exact),
        fast_pre_blk,
        &[],
        ctx.orig_hdr_new,
        &ctx.orig_pre_args,
        fixups,
    );

    // 2. `fast_pre`: compute 32B/8B aligned end pointers and enter the 4x-unrolled `crc32x` loop.
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    let p_base = match ctx.plan.iv_kind {
        CrcIvKind::Pointer { .. } => emit_offset_base(func, ctx.orig_iv_init, ctx.plan.src_off, fixups),
        CrcIvKind::Counted { src_base } => {
            let sb = EmitVal::resolve(val_map, src_base);
            let sb_adj = emit_offset_base(func, sb, ctx.plan.src_off, fixups);
            EmitVal::New(push_bin_emit(
                func,
                Op::PtrAdd,
                Flags::NONE,
                Ty::PTR,
                sb_adj,
                ctx.orig_iv_init,
                fixups,
            ))
        }
    };
    let kmask32 = push_iconst(func, Ty::I64, !31u64);
    let n32 = push_bin_emit(func, Op::And, Flags::NONE, Ty::I64, ctx.rem, EmitVal::New(kmask32), fixups);
    let end32 = push_bin_emit(func, Op::PtrAdd, Flags::NONE, Ty::PTR, p_base, EmitVal::New(n32), fixups);
    let kmask8 = push_iconst(func, Ty::I64, !7u64);
    let n8 = push_bin_emit(func, Op::And, Flags::NONE, Ty::I64, ctx.rem, EmitVal::New(kmask8), fixups);
    let end8 = push_bin_emit(func, Op::PtrAdd, Flags::NONE, Ty::PTR, p_base, EmitVal::New(n8), fixups);
    let k32 = push_iconst(func, Ty::I64, 32);
    let k8 = push_iconst(func, Ty::I64, 8);
    push_jump_emit(func, fast32_loop_blk, &[p_base, ctx.crc_init], fixups);

    // 3. `fast32_loop(p: PTR, crc: I32)`: 4x-unrolled 32 B/iter unaligned `Load(I64)` + `crc32{,c}x`.
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    let p32 = push_inst(func, Op::Param, Flags::NONE, Ty::PTR, 0, 0);
    let crc32_in = push_inst(func, Op::Param, Flags::NONE, Ty::I32, 0, 0);
    let w0 = push_load(func, Ty::I64, p32, 0, 0);
    let w1 = push_load(func, Ty::I64, p32, 8, 0);
    let w2 = push_load(func, Ty::I64, p32, 16, 0);
    let w3 = push_load(func, Ty::I64, p32, 24, 0);
    let c1 = push_target_intrinsic(func, crc_x_id, Ty::I32, &[crc32_in, w0]);
    let c2 = push_target_intrinsic(func, crc_x_id, Ty::I32, &[c1, w1]);
    let c3 = push_target_intrinsic(func, crc_x_id, Ty::I32, &[c2, w2]);
    let c4 = push_target_intrinsic(func, crc_x_id, Ty::I32, &[c3, w3]);
    let p32_next = push_bin(func, Op::PtrAdd, Flags::NONE, Ty::PTR, p32, k32);
    // The byte counts are exact multiples of each stride. Address order can
    // wrap at the one-past endpoint even when the IV itself never wraps.
    let more32 = push_icmp(func, IntCond::Ne, p32_next, end32);
    push_br(func, more32, fast32_loop_blk, &[p32_next, c4], fast8_check_blk, &[p32_next, c4]);

    // 4. `fast8_check(p: PTR, crc: I32)`: dispatch remaining 8..=24 B words to `fast8_loop`.
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    let p8_chk = push_inst(func, Op::Param, Flags::NONE, Ty::PTR, 0, 0);
    let crc8_chk = push_inst(func, Op::Param, Flags::NONE, Ty::I32, 0, 0);
    let has8 = push_icmp(func, IntCond::Ne, p8_chk, end8);
    push_br(func, has8, fast8_loop_blk, &[p8_chk, crc8_chk], tail_check_blk, &[p8_chk, crc8_chk]);

    // 5. `fast8_loop(p: PTR, crc: I32)`: 8 B/iter hardware `crc32{,c}x`.
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    let p8 = push_inst(func, Op::Param, Flags::NONE, Ty::PTR, 0, 0);
    let crc8_in = push_inst(func, Op::Param, Flags::NONE, Ty::I32, 0, 0);
    let w = push_load(func, Ty::I64, p8, 0, 0);
    let c_next = push_target_intrinsic(func, crc_x_id, Ty::I32, &[crc8_in, w]);
    let p8_next = push_bin(func, Op::PtrAdd, Flags::NONE, Ty::PTR, p8, k8);
    let more8 = push_icmp(func, IntCond::Ne, p8_next, end8);
    push_br(func, more8, fast8_loop_blk, &[p8_next, c_next], tail_check_blk, &[p8_next, c_next]);

    // 6. `tail_check(p: PTR, crc: I32)`: dispatch `< 8` B tail to original scalar loop (or exit).
    func.block_starts.push(to_u32(func.ops.len()));
    func.block_kinds.push(BlockKind::Normal.to_byte());
    let p_tail = push_inst(func, Op::Param, Flags::NONE, Ty::PTR, 0, 0);
    let crc_tail = push_inst(func, Op::Param, Flags::NONE, Ty::I32, 0, 0);
    let iv_after = match ctx.plan.iv_kind {
        CrcIvKind::Pointer { .. } if ctx.plan.src_off == 0 => p_tail,
        CrcIvKind::Pointer { .. } => {
            push_bin_emit(func, Op::PtrAdd, Flags::NONE, Ty::PTR, ctx.orig_iv_init, EmitVal::New(n8), fixups)
        }
        CrcIvKind::Counted { .. } => {
            push_bin_emit(func, Op::Add, Flags::NONE, Ty::I64, ctx.orig_iv_init, EmitVal::New(n8), fixups)
        }
    };
    let tail_args = ordered_crc_header_args(ctx.plan.iv_pos, EmitVal::New(iv_after), EmitVal::New(crc_tail));
    if ctx.orig_exit_new != NONE {
        let has_tail = match ctx.plan.iv_kind {
            CrcIvKind::Pointer { .. } if ctx.plan.src_off == 0 => {
                push_icmp_emit(func, IntCond::Ult, EmitVal::New(p_tail), ctx.orig_bound, fixups)
            }
            CrcIvKind::Counted { .. } | CrcIvKind::Pointer { .. } => {
                push_icmp_emit(func, IntCond::Ult, EmitVal::New(n8), ctx.rem, fixups)
            }
        };
        let mut ex_buf = [EmitVal::New(0); 5];
        for k in 0..ctx.plan.single_exit_argc {
            let ea = at(&ctx.plan.single_exit_args, k);
            let mapped = if ea == ctx.plan.crc_next {
                EmitVal::New(crc_tail)
            } else {
                EmitVal::resolve(val_map, ea)
            };
            set_at(&mut ex_buf, k, mapped);
        }
        if ctx.plan.direct_crc_escape {
            set_at(&mut ex_buf, ctx.plan.single_exit_argc, EmitVal::New(crc_tail));
        }
        let ex_len = ctx.plan.single_exit_argc + usize::from(ctx.plan.direct_crc_escape);
        let ex_slice = ex_buf.get(..ex_len).unwrap_or(&[]);
        push_br_emit(
            func,
            EmitVal::New(has_tail),
            ctx.orig_hdr_new,
            &tail_args,
            ctx.orig_exit_new,
            ex_slice,
            fixups,
        );
    } else {
        push_jump_emit(func, ctx.orig_hdr_new, &tail_args, fixups);
    }
}

fn apply_crc32_plan<A: Allocator + Copy>(
    view: &View<'_>,
    plan: Crc32Plan,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let single_exit_old = match plan.shape {
        LoopShape::HeaderBody => NONE,
        LoopShape::SingleBlock { exit } => exit,
    };

    let blocks = view.blocks();
    let len = view.len();
    let insert_at = to_idx(plan.preheader) + 1;
    let crc_gate_blk = to_u32(insert_at);
    let crc_probe_ieee_blk = to_u32(insert_at + 1);
    let crc_probe_cast_blk = to_u32(insert_at + 2);
    let verify_ieee_base = to_u32(insert_at + 3);
    let verify_cast_base = to_u32(insert_at + 10);

    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut blk_map = super::scratch_vec(blocks, wave_alloc);
    for b in 0..blocks {
        with alloc = wave_alloc { blk_map.push(if b < insert_at {
            to_u32(b)
        } else {
            to_u32(b + CRC32_EXTRA_BLOCKS)
        }) };
    }
    let orig_hdr_new = at(&blk_map, to_idx(plan.header));
    let orig_exit_new = if single_exit_old != NONE {
        at(&blk_map, to_idx(single_exit_old))
    } else {
        NONE
    };

    let mut func = view.to_func_in(alloc);
    clear_func_code(&mut func);

    let crc32b_id = ensure_intrinsic(&mut func, A64_CRC32B_INTRINSIC, &[Ty::I32, Ty::I32], Ty::I32);
    let crc32x_id = ensure_intrinsic(&mut func, A64_CRC32X_INTRINSIC, &[Ty::I32, Ty::I64], Ty::I32);
    let crc32cb_id = ensure_intrinsic(&mut func, A64_CRC32CB_INTRINSIC, &[Ty::I32, Ty::I32], Ty::I32);
    let crc32cx_id = ensure_intrinsic(&mut func, A64_CRC32CX_INTRINSIC, &[Ty::I32, Ty::I64], Ty::I32);

    let mut val_map = super::scratch_filled(len, NONE, wave_alloc);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, wave_alloc);
    let mut promoted_crc = NONE;

    for b in 0..blocks {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));

        if b_u32 == single_exit_old && plan.direct_crc_escape {
            let p_range = view.params(Block(b_u32));
            for inst in p_range.start..p_range.end {
                let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            promoted_crc = push_inst(&mut func, Op::Param, Flags::NONE, Ty::I32, 0, 0);
            set_at(&mut val_map, to_idx(plan.crc_next), promoted_crc);
            for inst in p_range.end..range.end {
                let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            continue;
        }

        if b_u32 == plan.header && plan.direct_crc_escape {
            let term = range.end.saturating_sub(1);
            for inst in range.start..term {
                let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            // Rewrite `SingleBlock` header terminator to pass `crc_next` to the promoted exit param.
            let raw_cond = at(view.extra, to_idx(at(view.data, term)));
            let iv_next_m = EmitVal::resolve(&val_map, plan.iv_next);
            let crc_next_m = EmitVal::resolve(&val_map, plan.crc_next);
            let [stay0, stay1] = ordered_crc_header_args(plan.iv_pos, iv_next_m, crc_next_m);
            let br_idx = to_u32(func.extra.len());
            push_mapped_extra(&mut func, &val_map, raw_cond, &mut fixups);
            let emit_stay = |func: &mut Func<A>, fixups: &mut crate::GuardedVec<'_, ValFixup>| {
                func.extra.push(orig_hdr_new);
                func.extra.push(2);
                push_emit_val(func, stay0, fixups);
                push_emit_val(func, stay1, fixups);
            };
            let emit_exit = |func: &mut Func<A>, fixups: &mut crate::GuardedVec<'_, ValFixup>| {
                func.extra.push(orig_exit_new);
                func.extra.push(to_u32(plan.single_exit_argc + 1));
                for k in 0..plan.single_exit_argc {
                    push_mapped_extra(func, &val_map, at(&plan.single_exit_args, k), fixups);
                }
                push_emit_val(func, crc_next_m, fixups);
            };
            if plan.stay_on_true {
                emit_stay(&mut func, &mut fixups);
                emit_exit(&mut func, &mut fixups);
            } else {
                emit_exit(&mut func, &mut fixups);
                emit_stay(&mut func, &mut fixups);
            }
            let mapped_term = push_inst(&mut func, Op::Br, Flags::NONE, Ty::NONE, br_idx, 0);
            set_at(&mut val_map, term, mapped_term);
            set_at(&mut val_map, to_idx(plan.crc_next), promoted_crc);
            continue;
        }

        if b_u32 != plan.preheader {
            for inst in range {
                let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
                set_at(&mut val_map, inst, mapped);
            }
            continue;
        }

        // Copy non-terminator instructions of `preheader` and redirect its edge into `crc_gate_blk`.
        let term = range.end.saturating_sub(1);
        for inst in range.start..term {
            let mapped = copy_remapped_with_fixups(view, inst, &val_map, Some(&blk_map), &mut func, &mut fixups);
            set_at(&mut val_map, inst, mapped);
        }
        let pre_term_mapped = match plan.pre_term {
            CrcPreTerm::Jump => push_jump(&mut func, crc_gate_blk, &[]),
            CrcPreTerm::Br { cond, hdr_on_true, other_blk, other_args_at, other_argc } => {
                let other_new = at(&blk_map, to_idx(other_blk));
                let br_idx = to_u32(func.extra.len());
                push_mapped_extra(&mut func, &val_map, cond, &mut fixups);
                if hdr_on_true {
                    func.extra.push(crc_gate_blk);
                    func.extra.push(0);
                    func.extra.push(other_new);
                    func.extra.push(to_u32(other_argc));
                    for k in 0..other_argc {
                        push_mapped_extra(&mut func, &val_map, at(view.extra, other_args_at + k), &mut fixups);
                    }
                } else {
                    func.extra.push(other_new);
                    func.extra.push(to_u32(other_argc));
                    for k in 0..other_argc {
                        push_mapped_extra(&mut func, &val_map, at(view.extra, other_args_at + k), &mut fixups);
                    }
                    func.extra.push(crc_gate_blk);
                    func.extra.push(0);
                }
                push_inst(&mut func, Op::Br, Flags::NONE, Ty::NONE, br_idx, 0)
            }
        };
        set_at(&mut val_map, term, pre_term_mapped);

        let orig_iv_init = EmitVal::resolve(&val_map, plan.iv_init);
        let orig_bound = EmitVal::resolve(&val_map, plan.bound);
        let crc_init = EmitVal::resolve(&val_map, plan.crc_init);
        let table_base = EmitVal::resolve(&val_map, plan.table.base);
        let orig_pre_args = ordered_crc_header_args(plan.iv_pos, orig_iv_init, crc_init);

        // --- `crc_gate_blk`: require `rem >= 64` and non-wrapping range ---
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        let (has_rem, rem) = match plan.iv_kind {
            CrcIvKind::Counted { .. } => {
                let hr = push_icmp_emit(&mut func, IntCond::Ult, orig_iv_init, orig_bound, &mut fixups);
                let r = push_bin_emit(&mut func, Op::Sub, Flags::NONE, Ty::I64, orig_bound, orig_iv_init, &mut fixups);
                (hr, EmitVal::New(r))
            }
            CrcIvKind::Pointer { len_val: Some(len_v) } => {
                let len_m = EmitVal::resolve(&val_map, len_v);
                let k0_64 = push_iconst(&mut func, Ty::I64, 0);
                let nonneg = push_icmp_emit(&mut func, IntCond::Sge, len_m, EmitVal::New(k0_64), &mut fixups);
                let in_order = push_icmp_emit(&mut func, IntCond::Ult, orig_iv_init, orig_bound, &mut fixups);
                let hr = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, nonneg, in_order);
                (hr, len_m)
            }
            CrcIvKind::Pointer { len_val: None } => {
                let p0_addr = push_unary_emit(&mut func, Op::PtrAddr, Ty::I64, orig_iv_init, &mut fixups);
                let end_addr = push_unary_emit(&mut func, Op::PtrAddr, Ty::I64, orig_bound, &mut fixups);
                let hr = push_icmp(&mut func, IntCond::Ult, p0_addr, end_addr);
                let r = push_bin(&mut func, Op::Sub, Flags::NONE, Ty::I64, end_addr, p0_addr);
                (hr, EmitVal::New(r))
            }
        };
        let k64 = push_iconst(&mut func, Ty::I64, CRC32_MIN_BYTES);
        let enough = push_icmp_emit(&mut func, IntCond::Uge, rem, EmitVal::New(k64), &mut fixups);
        let go_fast = push_bin(&mut func, Op::And, Flags::NONE, Ty::I1, has_rem, enough);
        push_br_emit(
            &mut func,
            EmitVal::New(go_fast),
            crc_probe_ieee_blk,
            &[],
            orig_hdr_new,
            &orig_pre_args,
            &mut fixups,
        );

        // --- `crc_probe_ieee_blk`: quick O(1) probe on `table[128] == 0xEDB8_8320` ---
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        let table_base_adj = emit_offset_base(&mut func, table_base, plan.table.off, &mut fixups);
        let t128 = push_load_emit(&mut func, Ty::I32, table_base_adj, 512, 0, &mut fixups);
        let k_ieee = push_iconst(&mut func, Ty::I32, CRC32_IEEE_POLY);
        let is_ieee = push_icmp(&mut func, IntCond::Eq, t128, k_ieee);
        let k0_32 = push_iconst(&mut func, Ty::I32, 0);
        let k1_32 = push_iconst(&mut func, Ty::I32, 1);
        let k256_32 = push_iconst(&mut func, Ty::I32, 256);
        let k2_64 = push_iconst(&mut func, Ty::I64, 2);
        push_br(
            &mut func,
            is_ieee,
            verify_ieee_base,
            &[k0_32, k0_32],
            crc_probe_cast_blk,
            &[],
        );

        // --- `crc_probe_cast_blk`: quick O(1) probe on `table[128] == 0x82F6_3B78` ---
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        let k_cast = push_iconst(&mut func, Ty::I32, CRC32_CASTAGNOLI_POLY);
        let is_cast = push_icmp(&mut func, IntCond::Eq, t128, k_cast);
        push_br_emit(
            &mut func,
            EmitVal::New(is_cast),
            verify_cast_base,
            &[EmitVal::New(k0_32), EmitVal::New(k0_32)],
            orig_hdr_new,
            &orig_pre_args,
            &mut fixups,
        );

        let ctx = CrcEmitCtx {
            plan,
            orig_hdr_new,
            orig_exit_new,
            orig_iv_init,
            orig_bound,
            crc_init,
            rem,
            table_base_adj,
            k0_32,
            k1_32,
            k256_32,
            k2_64,
            orig_pre_args,
        };
        emit_verify_and_fast_crc_path(&mut func, &val_map, &mut fixups, ctx, verify_ieee_base, crc32b_id, crc32x_id);
        emit_verify_and_fast_crc_path(&mut func, &val_map, &mut fixups, ctx, verify_cast_base, crc32cb_id, crc32cx_id);
    }

    if plan.direct_crc_escape && promoted_crc != NONE {
        set_at(&mut val_map, to_idx(plan.crc_next), promoted_crc);
    }
    apply_val_fixups(&mut func, &val_map, &fixups, "unmapped operand in apply_crc32_plan")?;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(func)
}

/// Requires 256 readable `u32` entries in immutable data before emitting the runtime
/// table check (`blaze.a64.crc32{,c}b`) and 4x-unrolled 32 B/iter & 8 B/iter hardware
/// `FEAT_CRC32` (`blaze.a64.crc32{,c}x`) fast path, keeping the original scalar loop for `< 8` B
/// tails and any non-matching lookup table.
pub fn lower_crc32_table_loops<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<SimdIdiomOutput<A>, SimplifyError> {
    if view.blocks() < 3 || view.head.ptr_bits != 64 {
        return Ok(SimdIdiomOutput {
            func: view.to_func_in(alloc),
            stats: SimdIdiomStats::default(),
        });
    }

    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut current: Option<Func<A>> = None;
    let mut crc32_loops = 0u32;

    for _ in 0..MAX_LOOPS_PER_FUNC {
        let cur_view = match &current {
            Some(f) => f.view(),
            None => view,
        };
        let cfg = build_cfg_info(&cur_view, &alloc, wave_alloc)?;
        let Some(plan) = find_crc32_table_loop(&cur_view, &cfg) else {
            break;
        };
        let next = apply_crc32_plan(&cur_view, plan, alloc)?;
        current = Some(next);
        crc32_loops = crc32_loops.saturating_add(1);
    }

    let func = match current {
        Some(f) => f,
        None => view.to_func_in(alloc),
    };
    Ok(SimdIdiomOutput {
        func,
        stats: SimdIdiomStats {
            tbl_loops: 0,
            dotprod_loops: 0,
            sort_swaps_canonicalized: 0,
            crc32_loops,
        },
    })
}

// ============================================================================
// Top-Level Entrypoint
// ============================================================================

/// Runs all enabled SIMD data-parallel idiom lowerings (`lower_sorting_networks`,
/// `lower_byte_lut_loops`, `lower_dotprod_loops`, `lower_crc32_table_loops`) in deterministic
/// order and returns the verified transformed function plus telemetry.
pub fn lower_simd_idioms<A: Allocator + Copy>(
    view: View<'_>,
    opts: SimdIdiomOpts,
    alloc: A,
) -> Result<SimdIdiomOutput<A>, SimplifyError> {
    let mut current: Option<Func<A>> = None;
    let mut stats = SimdIdiomStats::default();

    if opts.enable_sort_net {
        let cur_view = match &current {
            Some(f) => f.view(),
            None => view,
        };
        let out = lower_sorting_networks(cur_view, alloc)?;
        if out.stats.sort_swaps_canonicalized > 0 {
            stats.sort_swaps_canonicalized = out.stats.sort_swaps_canonicalized;
            current = Some(out.func);
        }
    }

    if opts.enable_tbl {
        let cur_view = match &current {
            Some(f) => f.view(),
            None => view,
        };
        let out = lower_lut_with_features(cur_view, opts.enable_dotprod, alloc)?;
        if out.stats.tbl_loops > 0 {
            stats.tbl_loops = out.stats.tbl_loops;
            current = Some(out.func);
        }
    }

    if opts.enable_dotprod {
        let cur_view = match &current {
            Some(f) => f.view(),
            None => view,
        };
        let out = lower_dotprod_loops(cur_view, alloc)?;
        if out.stats.dotprod_loops > 0 {
            stats.dotprod_loops = out.stats.dotprod_loops;
            current = Some(out.func);
        }
    }

    if opts.enable_crc32 {
        let cur_view = match &current {
            Some(f) => f.view(),
            None => view,
        };
        let mut out = lower_crc32_table_loops(cur_view, alloc)?;
        stats.crc32_loops = out.stats.crc32_loops;
        if lower_crc_unrolled(&mut out.func) {
            stats.crc32_loops = stats.crc32_loops.saturating_add(1);
            out.func = dead(out.func.view(), alloc)?;
        }
        current = Some(out.func);
    }

    let func = match current {
        Some(f) => f,
        None => view.to_func_in(alloc),
    };
    Ok(SimdIdiomOutput { func, stats })
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        A64_CRC32B_INTRINSIC, A64_CRC32CB_INTRINSIC, A64_CRC32CX_INTRINSIC, A64_CRC32X_INTRINSIC,
        CRC32_CASTAGNOLI_POLY, CRC32_IEEE_POLY, NEON_SDOT_INTRINSIC, NEON_TBL16_INTRINSIC,
        NEON_TBL64_INTRINSIC, NEON_UDOT_INTRINSIC, Narrow, SimdIdiomOpts, emit_sort4_network,
        emit_sort8_network, lower_crc_unrolled, lower_simd_idioms, to_idx, to_u32,
    };
    use crate::simplify::sound_tests::{must_ok, must_some, must_some_msg};
    use crate::{
        Block, BlockKind, Flags, Func, IntCond, Op, Scalar, Ty, Value, View, verify,
        builder::{Builder, Facts, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Val},
        func::{Conv, ParamFactsRec},
    };

    fn has_intrinsic(view: &View<'_>, name: &str) -> bool {
        let want = name.as_bytes();
        view.intrinsics.iter().any(|rec| {
            let start = to_idx(rec.name_first);
            let end = start + to_idx(rec.name_len);
            view.names.get(start..end) == Some(want)
        })
    }

    fn count_intrinsic_calls(view: &View<'_>, name: &str) -> usize {
        let want = name.as_bytes();
        (0..view.len())
            .filter(|&i| {
                if view.op(i) != Op::TargetIntrinsic {
                    return false;
                }
                let id = to_idx(view.extra[to_idx(view.data[i])]);
                let Some(rec) = view.intrinsics.get(id) else {
                    return false;
                };
                let start = to_idx(rec.name_first);
                let end = start + to_idx(rec.name_len);
                view.names.get(start..end) == Some(want)
            })
            .count()
    }

    fn build_byte_lut_map_loop(mask: u128, data: Option<&[u8]>) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let dst = b.param(Ty::PTR);
        let src = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let lut = match data {
            Some(bytes) => {
                let table = b.data(bytes, 0, &[]);
                b.data_addr(table)
            }
            None => src,
        };
        let z = b.iconst(Ty::I64, 0);
        b.jump((hdr, &[z]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let psrc = b.ptr_add(Flags::NONE, src, i);
        let byte = b.load(Ty::I8, Flags::NONE, psrc, 0, MemAttrs::default());
        let kmask = b.iconst(Ty::I8, mask);
        let masked = b.binary(Op::And, Flags::NONE, byte, kmask);
        let idx64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, masked);
        let plut = b.ptr_add(Flags::NONE, lut, idx64);
        let out = b.load(Ty::I8, Flags::NONE, plut, 0, MemAttrs::default());
        let pdst = b.ptr_add(Flags::NONE, dst, i);
        b.store(Flags::NONE, out, pdst, 0, MemAttrs::default());
        let one = b.iconst(Ty::I64, 1);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[i_next]));

        b.begin(exit);
        b.ret(&[]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn lut16_map_loop_lowers_to_4x_neon_tbl16() {
        let func = build_byte_lut_map_loop(15, Some(&[0; 16]));
        let out = must_ok(lower_simd_idioms(func.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.tbl_loops, 1);
        assert!(has_intrinsic(&out.func.view(), NEON_TBL16_INTRINSIC));
        assert_eq!(count_intrinsic_calls(&out.func.view(), NEON_TBL16_INTRINSIC), 4);
    }

    #[test]
    fn lut64_map_loop_lowers_to_4x_neon_tbl64() {
        let func = build_byte_lut_map_loop(63, Some(&[0; 64]));
        let out = must_ok(lower_simd_idioms(func.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.tbl_loops, 1);
        assert!(has_intrinsic(&out.func.view(), NEON_TBL64_INTRINSIC));
        assert_eq!(count_intrinsic_calls(&out.func.view(), NEON_TBL64_INTRINSIC), 4);
    }

    #[test]
    fn lut16_reduction_loop_lowers_to_neon_tbl16_and_verifies() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let table = b.data(&[0; 16], 0, &[]);
        let lut = b.data_addr(table);
        let z = b.iconst(Ty::I64, 0);
        b.jump((hdr, &[z, z]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let psrc = b.ptr_add(Flags::NONE, src, i);
        let byte = b.load(Ty::I8, Flags::NONE, psrc, 0, MemAttrs::default());
        let k15 = b.iconst(Ty::I8, 15);
        let idx = b.binary(Op::And, Flags::NONE, byte, k15);
        let idx64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, idx);
        let plut = b.ptr_add(Flags::NONE, lut, idx64);
        let out_b = b.load(Ty::I8, Flags::NONE, plut, 0, MemAttrs::default());
        let out64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, out_b);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, out64);
        let one = b.iconst(Ty::I64, 1);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[i_next, acc_next]));

        b.begin(exit);
        b.ret(&[acc]);
        let func = must_ok(b.finish_checked());

        let out = must_ok(lower_simd_idioms(func.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.tbl_loops, 1);
        assert_eq!(count_intrinsic_calls(&out.func.view(), NEON_TBL16_INTRINSIC), 4);
        assert_eq!(count_intrinsic_calls(&out.func.view(), NEON_UDOT_INTRINSIC), 4);
    }

    #[test]
    fn lut_requires_full_readable_table() {
        for (mask, data) in [(15, None), (15, Some(&[0; 15][..])), (63, Some(&[0; 63][..]))] {
            let func = build_byte_lut_map_loop(mask, data);
            let out = must_ok(lower_simd_idioms(func.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
            assert_eq!(out.stats.tbl_loops, 0);
        }
    }

    fn build_dotprod_loop(acc_ty: Ty, signed: bool) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(acc_ty)],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let z_i = b.iconst(Ty::I64, 0);
        let z_acc = b.iconst(acc_ty, 0);
        b.jump((hdr, &[z_i, z_acc]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let acc = b.param(acc_ty);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let ptr_a = b.ptr_add(Flags::NONE, pa, i);
        let ptr_b = b.ptr_add(Flags::NONE, pb, i);
        let va = b.load(Ty::I8, Flags::NONE, ptr_a, 0, MemAttrs::default());
        let vb = b.load(Ty::I8, Flags::NONE, ptr_b, 0, MemAttrs::default());
        let ext_op = if signed { Op::Sext } else { Op::Zext };
        let ea = b.convert(ext_op, Flags::NONE, acc_ty, va);
        let eb = b.convert(ext_op, Flags::NONE, acc_ty, vb);
        let prod = b.binary(Op::Mul, Flags::NONE, ea, eb);
        let acc_next = b.binary(Op::Add, Flags::NONE, acc, prod);
        let one = b.iconst(Ty::I64, 1);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[i_next, acc_next]));

        b.begin(exit);
        b.ret(&[acc]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn signed_i8_dotprod_lowers_to_4x_neon_sdot() {
        let func = build_dotprod_loop(Ty::I32, true);
        let out = must_ok(lower_simd_idioms(func.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.dotprod_loops, 1);
        assert!(has_intrinsic(&out.func.view(), NEON_SDOT_INTRINSIC));
        assert_eq!(count_intrinsic_calls(&out.func.view(), NEON_SDOT_INTRINSIC), 4);
        assert!((0..out.func.view().len()).any(|k| out.func.view().op(k) == Op::ReduceAdd));
    }

    #[test]
    fn unsigned_u8_dotprod_lowers_to_4x_neon_udot() {
        let func = build_dotprod_loop(Ty::I32, false);
        let out = must_ok(lower_simd_idioms(func.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.dotprod_loops, 1);
        assert!(has_intrinsic(&out.func.view(), NEON_UDOT_INTRINSIC));
        assert_eq!(count_intrinsic_calls(&out.func.view(), NEON_UDOT_INTRINSIC), 4);
        assert!((0..out.func.view().len()).any(|k| out.func.view().op(k) == Op::ReduceAdd));
    }

    #[test]
    fn signed_i8_to_i64_dotprod_lowers_to_chunked_neon_sdot() {
        let func = build_dotprod_loop(Ty::I64, true);
        let out = must_ok(lower_simd_idioms(func.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.dotprod_loops, 1);
        assert_eq!(count_intrinsic_calls(&out.func.view(), NEON_SDOT_INTRINSIC), 4);
        assert!((0..out.func.view().len()).any(|k| out.func.view().op(k) == Op::ReduceAdd));
    }

    fn all_24_perms_4() -> [[usize; 4]; 24] {
        let mut out = [[0usize; 4]; 24];
        let mut n = 0usize;
        for a in 0..4 {
            for b in 0..4 {
                if b == a {
                    continue;
                }
                for c in 0..4 {
                    if c == a || c == b {
                        continue;
                    }
                    let d = 6 - a - b - c;
                    out[n] = [a, b, c, d];
                    n += 1;
                }
            }
        }
        out
    }

    #[test]
    fn select_sort4_canonicalizes_to_smin_smax_and_matches_eval_all_24_perms() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let p = Param::of(Ty::I32);
        let sig = b.sig(Conv::C, Variadic::No, &[p, p, p, p], &[p, p, p, p]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let mut v = [b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32)];
        for (i, j) in [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] {
            let cmp = b.icmp(IntCond::Slt, v[i], v[j]);
            let lo = b.select(Flags::NONE, cmp, v[i], v[j]);
            let hi = b.select(Flags::NONE, cmp, v[j], v[i]);
            v[i] = lo;
            v[j] = hi;
        }
        b.ret(&v);
        let orig = must_ok(b.finish_checked());

        let out = must_ok(lower_simd_idioms(orig.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.sort_swaps_canonicalized, 5);
        assert_eq!(
            (0..out.func.view().len()).filter(|&k| out.func.view().op(k) == Op::Select).count(),
            0
        );
        assert_eq!(
            (0..out.func.view().len()).filter(|&k| out.func.view().op(k) == Op::Smin).count(),
            5
        );
        assert_eq!(
            (0..out.func.view().len()).filter(|&k| out.func.view().op(k) == Op::Smax).count(),
            5
        );

        let vals = [-100i32, -1i32, 0i32, 42i32];
        let want: [Val; 4] = vals.map(|x| Val::Int(u128::from(u32::from_ne_bytes(x.to_ne_bytes()))));
        for perm in all_24_perms_4() {
            let args = perm.map(|idx| Val::Int(u128::from(u32::from_ne_bytes(vals[idx].to_ne_bytes()))));
            let r_orig = must_ok(eval::run_in(orig.view(), &args, 10_000, TestHeap));
            let r_opt = must_ok(eval::run_in(out.func.view(), &args, 10_000, TestHeap));
            assert_eq!(r_orig, r_opt);
            match r_opt {
                Outcome::Returned(res) => assert_eq!(res.as_slice(), &want),
                other => panic!("unexpected outcome: {other:?}"),
            }
        }
    }

    #[test]
    fn branch_diamond_sort4_canonicalizes_to_branchless_smin_smax_all_24_perms() {
        // 5 sequential `if a > b { swap(a, b) }` diamonds with explicit swap trampoline blocks.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let p = Param::of(Ty::I32);
        let sig = b.sig(Conv::C, Variadic::No, &[p, p, p, p], &[p, p, p, p]);
        b.set_signature(sig);

        let stages = [(0usize, 1usize), (2, 3), (0, 2), (1, 3), (1, 2)];
        let blks: [Block; 6] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
        let swaps: [Block; 5] = [(); 5].map(|_| b.create_block(BlockKind::Normal));

        b.begin(blks[0]);
        let mut cur = [b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32)];
        for (s, &(i, j)) in stages.iter().enumerate() {
            if s > 0 {
                b.begin(blks[s]);
                cur = [b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32)];
            }
            let gt = b.icmp(IntCond::Sgt, cur[i], cur[j]);
            b.br(Flags::NONE, gt, (swaps[s], &[]), (blks[s + 1], &cur));

            b.begin(swaps[s]);
            let mut swapped = cur;
            swapped.swap(i, j);
            b.jump((blks[s + 1], &swapped));
        }
        b.begin(blks[5]);
        let res = [b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32), b.param(Ty::I32)];
        b.ret(&res);
        let orig = must_ok(b.finish_checked());

        let out = must_ok(lower_simd_idioms(orig.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.sort_swaps_canonicalized, 5);
        assert_eq!(out.func.view().blocks(), 1, "all 5 diamonds should coalesce into 1 branchless block");
        assert_eq!(
            (0..out.func.view().len()).filter(|&k| out.func.view().op(k) == Op::Br).count(),
            0
        );
        assert_eq!(
            (0..out.func.view().len()).filter(|&k| out.func.view().op(k) == Op::Smin).count(),
            5
        );
        assert_eq!(
            (0..out.func.view().len()).filter(|&k| out.func.view().op(k) == Op::Smax).count(),
            5
        );

        let vals = [-500i32, -7i32, 13i32, 999i32];
        let want: [Val; 4] = vals.map(|x| Val::Int(u128::from(u32::from_ne_bytes(x.to_ne_bytes()))));
        for perm in all_24_perms_4() {
            let args = perm.map(|idx| Val::Int(u128::from(u32::from_ne_bytes(vals[idx].to_ne_bytes()))));
            let r_orig = must_ok(eval::run_in(orig.view(), &args, 10_000, TestHeap));
            let r_opt = must_ok(eval::run_in(out.func.view(), &args, 10_000, TestHeap));
            assert_eq!(r_orig, r_opt);
            match r_opt {
                Outcome::Returned(r) => assert_eq!(r.as_slice(), &want),
                other => panic!("unexpected outcome: {other:?}"),
            }
        }
    }

    #[test]
    fn emit_sort4_and_sort8_networks_verify_and_sort_exhaustively() {
        let f4 = must_ok(emit_sort4_network(Ty::I32, true, TestHeap));
        must_ok(verify(f4.view()));
        let vals4 = [-20i32, -1i32, 7i32, 100i32];
        let want4: [Val; 4] = vals4.map(|x| Val::Int(u128::from(u32::from_ne_bytes(x.to_ne_bytes()))));
        for perm in all_24_perms_4() {
            let args = perm.map(|idx| Val::Int(u128::from(u32::from_ne_bytes(vals4[idx].to_ne_bytes()))));
            match must_ok(eval::run_in(f4.view(), &args, 10_000, TestHeap)) {
                Outcome::Returned(r) => assert_eq!(r.as_slice(), &want4),
                other => panic!("unexpected outcome: {other:?}"),
            }
        }

        // Zero-one principle: testing all 2^8 = 256 binary inputs proves `emit_sort8_network`
        // sorts all 8! = 40,320 permutations of arbitrary integers.
        let f8 = must_ok(emit_sort8_network(Ty::I32, false, TestHeap));
        must_ok(verify(f8.view()));
        for bits in 0u32..256 {
            let mut args = [Val::Int(0); 8];
            let mut ones = 0usize;
            for k in 0..8 {
                let bit = (bits >> k) & 1;
                args[k] = Val::Int(u128::from(bit));
                ones += to_idx(bit);
            }
            let mut want = [Val::Int(0); 8];
            for k in (8 - ones)..8 {
                want[k] = Val::Int(1);
            }
            match must_ok(eval::run_in(f8.view(), &args, 10_000, TestHeap)) {
                Outcome::Returned(r) => assert_eq!(r.as_slice(), &want),
                other => panic!("unexpected outcome: {other:?}"),
            }
        }
    }

    #[test]
    fn lut16_both_zext_mask_orders_mul1_and_pointer_iv_lower_to_4x_tbl16() {
        // 1. `(inp[i] as usize) & 15` (`And(Zext(load i8), 15)`) + `Mul(idx, 1)` stride-1 offsets.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let dst = b.param(Ty::PTR);
        let src = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let table = b.data(&[0; 16], 0, &[]);
        let lut = b.data_addr(table);
        let z = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((hdr, &[z]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ne, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let off_i = b.binary(Op::Mul, Flags::NONE, i, one);
        let psrc = b.ptr_add(Flags::NONE, src, off_i);
        let byte = b.load(Ty::I8, Flags::NONE, psrc, 0, MemAttrs::default());
        let byte64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, byte);
        let k15 = b.iconst(Ty::I64, 15);
        let masked64 = b.binary(Op::And, Flags::NONE, byte64, k15);
        let lut_off = b.binary(Op::Mul, Flags::NONE, masked64, one);
        let plut = b.ptr_add(Flags::NONE, lut, lut_off);
        let out = b.load(Ty::I8, Flags::NONE, plut, 0, MemAttrs::default());
        let pdst = b.ptr_add(Flags::NONE, dst, off_i);
        b.store(Flags::NONE, out, pdst, 0, MemAttrs::default());
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[i_next]));

        b.begin(exit);
        b.ret(&[]);
        let func_and_zext = must_ok(b.finish_checked());

        let out1 = must_ok(lower_simd_idioms(func_and_zext.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out1.func.view()));
        assert_eq!(out1.stats.tbl_loops, 1);
        assert_eq!(count_intrinsic_calls(&out1.func.view(), NEON_TBL16_INTRINSIC), 4);

        // 2. Pointer-IV `byte_lut16` (`(inp[i] & 15) as usize` = `Zext(And(load i8, 15))` with lockstep `p_src`, `p_dst`).
        let mut p = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let psig = p.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[],
        );
        p.set_signature(psig);
        let [pentry, phdr, pbody, pexit] = [(); 4].map(|_| p.create_block(BlockKind::Normal));
        p.begin(pentry);
        let pdst0 = p.param(Ty::PTR);
        let psrc0 = p.param(Ty::PTR);
        let psrc_end = p.param(Ty::PTR);
        let table = p.data(&[0; 16], 0, &[]);
        let plut0 = p.data_addr(table);
        let pone = p.iconst(Ty::I64, 1);
        p.jump((phdr, &[psrc0, pdst0]));

        p.begin(phdr);
        let ps = p.param(Ty::PTR);
        let pd = p.param(Ty::PTR);
        let pkeep = p.icmp(IntCond::Ne, ps, psrc_end);
        p.br(Flags::NONE, pkeep, (pbody, &[]), (pexit, &[]));

        p.begin(pbody);
        let pb = p.load(Ty::I8, Flags::NONE, ps, 0, MemAttrs::default());
        let pk15 = p.iconst(Ty::I8, 15);
        let pm = p.binary(Op::And, Flags::NONE, pb, pk15);
        let pidx = p.convert(Op::Zext, Flags::NONE, Ty::I64, pm);
        let pl = p.ptr_add(Flags::NONE, plut0, pidx);
        let pout = p.load(Ty::I8, Flags::NONE, pl, 0, MemAttrs::default());
        p.store(Flags::NONE, pout, pd, 0, MemAttrs::default());
        let ps2 = p.ptr_add(Flags::NONE, ps, pone);
        let pd2 = p.ptr_add(Flags::NONE, pd, pone);
        p.jump((phdr, &[ps2, pd2]));

        p.begin(pexit);
        p.ret(&[]);
        let func_ptr = must_ok(p.finish_checked());

        let out2 = must_ok(lower_simd_idioms(func_ptr.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out2.func.view()));
        assert_eq!(out2.stats.tbl_loops, 1);
        assert_eq!(count_intrinsic_calls(&out2.func.view(), NEON_TBL16_INTRINSIC), 4);
    }

    #[test]
    fn i8_dot_pointer_iv_and_counted_mul1_lower_to_4x_neon_sdot() {
        // 1. Pointer-IV `i8_dot` (`pa`, `pb`, `acc: i32`, `pa != end_a`, `pa += 1`, `pb += 1`).
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let pa0 = b.param(Ty::PTR);
        let pa_end = b.param(Ty::PTR);
        let pb0 = b.param(Ty::PTR);
        let z32 = b.iconst(Ty::I32, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((hdr, &[pa0, pb0, z32]));

        b.begin(hdr);
        let pa = b.param(Ty::PTR);
        let pb = b.param(Ty::PTR);
        let acc = b.param(Ty::I32);
        let done = b.icmp(IntCond::Eq, pa, pa_end);
        b.br(Flags::NONE, done, (exit, &[acc]), (body, &[]));

        b.begin(body);
        let va = b.load(Ty::I8, Flags::NONE, pa, 0, MemAttrs::default());
        let vb = b.load(Ty::I8, Flags::NONE, pb, 0, MemAttrs::default());
        let ea = b.convert(Op::Sext, Flags::NONE, Ty::I32, va);
        let eb = b.convert(Op::Sext, Flags::NONE, Ty::I32, vb);
        let prod = b.binary(Op::Mul, Flags::NONE, ea, eb);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, prod);
        let pa2 = b.ptr_add(Flags::NONE, pa, one);
        let pb2 = b.ptr_add(Flags::NONE, pb, one);
        b.jump((hdr, &[pa2, pb2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I32);
        b.ret(&[res]);
        let func_ptr = must_ok(b.finish_checked());

        let out = must_ok(lower_simd_idioms(func_ptr.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        must_ok(verify(out.func.view()));
        assert_eq!(out.stats.dotprod_loops, 1);
        assert_eq!(count_intrinsic_calls(&out.func.view(), NEON_SDOT_INTRINSIC), 4);
        assert!((0..out.func.view().len()).any(|k| out.func.view().op(k) == Op::ReduceAdd));
    }

    #[test]
    fn lut16_and_lut64_group_loads_masks_tbls_stores_for_ldp_stp_and_ilp() {
        for &(mask, intr_name) in &[(15u128, NEON_TBL16_INTRINSIC), (63u128, NEON_TBL64_INTRINSIC)] {
            let func = build_byte_lut_map_loop(mask, Some(&[0; 64]));
            let out = must_ok(lower_simd_idioms(func.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
            let v = out.func.view();
            must_ok(verify(v));
            assert_eq!(out.stats.tbl_loops, 1);
            assert_eq!(count_intrinsic_calls(&v, intr_name), 4);

            // Locate the `vloop` block containing all 4 `tbl` intrinsics and verify exact grouped order:
            // 4 contiguous `<16 x i8>` loads (offsets 0, 16, 32, 48 on same `psrc`),
            // 4 contiguous `<16 x i8>` `And` masks,
            // 4 contiguous `TargetIntrinsic` `tbl` calls,
            // 4 contiguous `<16 x i8>` stores (offsets 0, 16, 32, 48 on same `pdst`).
            let v16i8 = must_some(Ty::vector(Scalar::I8, 16));
            let vloop_blk = must_some_msg((0..v.blocks())
                .find(|&b| {
                    v.block(Block(to_u32(b)))
                        .filter(|&i| v.op(i) == Op::TargetIntrinsic)
                        .count()
                        == 4
                }), "expected 4x-unrolled vloop block");
            let range = v.block(Block(to_u32(vloop_blk)));
            let first_load = must_some_msg(range
                .clone()
                .find(|&i| v.op(i) == Op::Load && Ty(v.tys[i]) == v16i8), "expected vector load in vloop");

            let load_base = v.extra[to_idx(v.data[first_load])];
            for u in 0..4usize {
                let li = first_load + u;
                assert_eq!(v.op(li), Op::Load, "lane {u} must be grouped load (mask={mask})");
                assert_eq!(Ty(v.tys[li]), v16i8);
                let lat = to_idx(v.data[li]);
                assert_eq!(v.extra[lat], load_base, "all 4 loads must share psrc for ldp pairing");
                assert_eq!(v.extra[lat + 1], to_u32(u * 16));
            }
            for u in 0..4usize {
                let mi = first_load + 4 + u;
                assert_eq!(v.op(mi), Op::And, "lane {u} must be grouped index mask (mask={mask})");
                assert_eq!(Ty(v.tys[mi]), v16i8);
            }
            for u in 0..4usize {
                let ti = first_load + 8 + u;
                assert_eq!(v.op(ti), Op::TargetIntrinsic, "lane {u} must be grouped tbl (mask={mask})");
                assert_eq!(Ty(v.tys[ti]), v16i8);
            }
            let first_store = first_load + 12;
            let store_base = v.extra[to_idx(v.data[first_store]) + 1];
            for u in 0..4usize {
                let si = first_store + u;
                assert_eq!(v.op(si), Op::Store, "lane {u} must be grouped store (mask={mask})");
                let sat = to_idx(v.data[si]);
                assert_eq!(v.extra[sat + 1], store_base, "all 4 stores must share pdst for stp pairing");
                assert_eq!(v.extra[sat + 2], to_u32(u * 16));
            }
        }
    }

    #[test]
    fn lut16_elides_runtime_alias_guard_when_out_is_noalias() {
        let build = |out_noalias: bool| -> Func<TestHeap> {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let mut p_dst = Param::of(Ty::PTR);
            if out_noalias {
                p_dst.facts = Facts { bits: ParamFactsRec::NOALIAS, ..Facts::default() };
            }
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[p_dst, Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[],
            );
            b.set_signature(sig);
            let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let dst = b.param(Ty::PTR);
            let src = b.param(Ty::PTR);
            let n = b.param(Ty::I64);
            let table = b.data(&[0; 16], 0, &[]);
            let lut = b.data_addr(table);
            let z = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[z]));

            b.begin(hdr);
            let i = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, i, n);
            b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

            b.begin(body);
            let psrc = b.ptr_add(Flags::NONE, src, i);
            let byte = b.load(Ty::I8, Flags::NONE, psrc, 0, MemAttrs::default());
            let k15 = b.iconst(Ty::I8, 15);
            let masked = b.binary(Op::And, Flags::NONE, byte, k15);
            let idx64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, masked);
            let plut = b.ptr_add(Flags::NONE, lut, idx64);
            let out_b = b.load(Ty::I8, Flags::NONE, plut, 0, MemAttrs::default());
            let pdst = b.ptr_add(Flags::NONE, dst, i);
            b.store(Flags::NONE, out_b, pdst, 0, MemAttrs::default());
            let one = b.iconst(Ty::I64, 1);
            let i_next = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((hdr, &[i_next]));

            b.begin(exit);
            b.ret(&[]);
            must_ok(b.finish_checked())
        };

        // With `NOALIAS` on `out`: runtime alias guards (`PtrAddr`/`Umin`) are completely elided!
        let f_noalias = build(true);
        let out_noalias =
            must_ok(lower_simd_idioms(f_noalias.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        let v_noalias = out_noalias.func.view();
        must_ok(verify(v_noalias));
        assert_eq!(out_noalias.stats.tbl_loops, 1);
        assert_eq!(count_intrinsic_calls(&v_noalias, NEON_TBL16_INTRINSIC), 4);
        assert_eq!(
            v_noalias.block(Block(0)).filter(|&i| v_noalias.op(i) == Op::PtrAddr).count(),
            0,
            "NOALIAS `out` must skip runtime pointer overlap checks"
        );
        assert_eq!(
            v_noalias.block(Block(0)).filter(|&i| v_noalias.op(i) == Op::Umin).count(),
            0,
            "NOALIAS `out` must skip runtime Umin overlap distance check"
        );

        // Control: without `NOALIAS`, the runtime overlap guard MUST still be emitted!
        let f_aliased = build(false);
        let out_aliased =
            must_ok(lower_simd_idioms(f_aliased.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        let v_aliased = out_aliased.func.view();
        must_ok(verify(v_aliased));
        assert!(
            v_aliased.block(Block(0)).filter(|&i| v_aliased.op(i) == Op::PtrAddr).count() == 2,
            "only the source and destination need runtime overlap checks"
        );
        assert_eq!(
            v_aliased.block(Block(0)).filter(|&i| v_aliased.op(i) == Op::Umin).count(),
            1
        );
    }

    #[derive(Clone, Copy)]
    enum CrcInput {
        Byte,
        Combined,
        WideByte,
        Masked,
        Unbounded,
    }

    fn build_crc_byte(input: CrcInput, poly: u64, steps: usize, shift: u128, escape: bool) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let ty = if matches!(input, CrcInput::Byte | CrcInput::Combined) { Ty::I32 } else { Ty::I64 };
        let arg = if matches!(input, CrcInput::Masked | CrcInput::Unbounded) { Ty::I64 } else { Ty::I32 };
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(arg), Param::of(Ty::I8)], &[Param::of(ty)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let crc = b.param(arg);
        let byte = b.param(Ty::I8);
        let mut state = match input {
            CrcInput::Byte | CrcInput::WideByte => {
                let acc = if ty == Ty::I64 { b.convert(Op::Zext, Flags::NONE, ty, crc) } else { crc };
                let ext = b.convert(Op::Zext, Flags::NONE, ty, byte);
                b.binary(Op::Xor, Flags::NONE, ext, acc)
            }
            CrcInput::Masked => {
                let mask = b.iconst(ty, 0xffff_ffff);
                b.binary(Op::And, Flags::NONE, crc, mask)
            }
            CrcInput::Combined | CrcInput::Unbounded => crc,
        };
        let poly = b.iconst(ty, u128::from(poly));
        let zero = b.iconst(ty, 0);
        let one = b.iconst(ty, 1);
        let amount = b.iconst(ty, shift);
        let top = b.iconst(ty, u128::from(ty.bits(64) - 1));
        let mut saved = state;
        for i in 0..steps {
            let bit = b.binary(Op::And, Flags::NONE, one, state);
            let shr = b.binary(Op::Lshr, Flags::NONE, state, if i == 3 { amount } else { one });
            // Exercise both the canonical all-negation chain and a byte with
            // each equivalent feedback spelling, including selected results.
            let form = if matches!(input, CrcInput::Byte) { 0 } else { i % 8 };
            let feedback = match form {
                0 => {
                    let mask = b.unary(Op::Neg, Flags::NONE, bit);
                    b.binary(Op::And, Flags::NONE, poly, mask)
                }
                1 => {
                    let mask = b.binary(Op::Sub, Flags::NONE, zero, bit);
                    b.binary(Op::And, Flags::NONE, mask, poly)
                }
                2 => {
                    let lsb = b.convert(Op::Trunc, Flags::NONE, Ty::I1, state);
                    let mask = b.convert(Op::Sext, Flags::NONE, ty, lsb);
                    b.binary(Op::And, Flags::NONE, poly, mask)
                }
                3 => {
                    let high = b.binary(Op::Shl, Flags::NONE, state, top);
                    let mask = b.binary(Op::Ashr, Flags::NONE, high, top);
                    b.binary(Op::And, Flags::NONE, mask, poly)
                }
                4 => {
                    let clear = b.icmp(IntCond::Eq, zero, bit);
                    b.select(Flags::NONE, clear, zero, poly)
                }
                5 => {
                    let set = b.icmp(IntCond::Ne, bit, zero);
                    b.select(Flags::NONE, set, poly, zero)
                }
                6.. => {
                    let set = b.icmp(IntCond::Ne, bit, zero);
                    let toggled = b.binary(Op::Xor, Flags::NONE, poly, shr);
                    state = b.select(Flags::NONE, set, toggled, shr);
                    continue;
                }
            };
            state = if i % 2 == 0 {
                b.binary(Op::Xor, Flags::NONE, feedback, shr)
            } else {
                b.binary(Op::Xor, Flags::NONE, shr, feedback)
            };
            if i == 2 {
                saved = state;
            }
        }
        let result = if escape { b.binary(Op::Add, Flags::NONE, state, saved) } else { state };
        b.ret(&[result]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn unrolled_crc_byte_recovers_both_polynomials_and_byte_inputs() {
        for (poly, name) in [(CRC32_IEEE_POLY, A64_CRC32B_INTRINSIC), (CRC32_CASTAGNOLI_POLY, A64_CRC32CB_INTRINSIC)] {
            for input in [CrcInput::Byte, CrcInput::Combined, CrcInput::WideByte, CrcInput::Masked] {
                let orig = build_crc_byte(input, poly, 8, 1, false);
                let mut out = must_ok(lower_simd_idioms(orig.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
                assert_eq!(out.stats.crc32_loops, 1);
                let v = out.func.view();
                must_ok(verify(v));
                assert_eq!(count_intrinsic_calls(&v, name), 1);
                assert!(!(0..v.len()).any(|i| v.op(i) == Op::Lshr));
                let call = must_some((0..v.len()).find(|&i| v.op(i) == Op::TargetIntrinsic));
                let mut args = v.operands(call);
                assert_eq!(v.intrinsic_name(args.intrinsic()), name.as_bytes());
                let vals = args.values();
                if matches!(input, CrcInput::Byte | CrcInput::Combined) {
                    assert_eq!(vals.get(0), Value(0));
                }
                if matches!(input, CrcInput::Byte) {
                    let ext = vals.get(1).index();
                    assert_eq!(v.op(ext), Op::Zext);
                    assert_eq!(v.operands(ext).value(), Value(1));
                } else if !matches!(input, CrcInput::WideByte) {
                    assert_eq!(Narrow.const_u64(&v, vals.get(1).index()), Some(0));
                }
                let high = if matches!(input, CrcInput::Masked) { 0xdead_beef_0000_0000u128 } else { 0 };
                for (acc, byte) in [(0, 0), (1, 0xff), (0x8000_0000, 0x80), (high | 0xffff_ffff, 0x23)] {
                    let args = [Val::Int(acc), Val::Int(byte)];
                    assert_eq!(
                        must_ok(eval::run_in(orig.view(), &args, 10_000, TestHeap)),
                        must_ok(eval::run_in(v, &args, 10_000, TestHeap)),
                    );
                }
                assert!(!lower_crc_unrolled(&mut out.func));
            }
        }
    }

    #[test]
    fn unrolled_crc_preserves_escaping_steps_and_nonoverlapping_bytes() {
        let orig = build_crc_byte(CrcInput::Byte, CRC32_IEEE_POLY, 16, 1, true);
        let out = must_ok(lower_simd_idioms(orig.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        let v = out.func.view();
        must_ok(verify(v));
        assert_eq!(count_intrinsic_calls(&v, A64_CRC32B_INTRINSIC), 2);
        assert_eq!((0..v.len()).filter(|&i| v.op(i) == Op::Lshr).count(), 3);
        let args = [Val::Int(0x8765_4321), Val::Int(0xff)];
        assert_eq!(
            must_ok(eval::run_in(orig.view(), &args, 10_000, TestHeap)),
            must_ok(eval::run_in(v, &args, 10_000, TestHeap)),
        );
    }

    #[test]
    fn unrolled_crc_requires_exact_steps_polynomial_and_bounded_input() {
        let orig = build_crc_byte(CrcInput::Byte, CRC32_IEEE_POLY, 8, 1, false);
        let opts = SimdIdiomOpts { enable_crc32: false, ..SimdIdiomOpts::apple_silicon() };
        let disabled = must_ok(lower_simd_idioms(orig.view(), opts, TestHeap));
        assert_eq!(disabled.func.view(), orig.view());
        for mut f in [
            build_crc_byte(CrcInput::Byte, CRC32_IEEE_POLY ^ 2, 8, 1, false),
            build_crc_byte(CrcInput::Byte, CRC32_IEEE_POLY, 7, 1, false),
            build_crc_byte(CrcInput::Byte, CRC32_IEEE_POLY, 8, 2, false),
            build_crc_byte(CrcInput::Unbounded, CRC32_IEEE_POLY, 8, 1, false),
        ] {
            assert!(!lower_crc_unrolled(&mut f));
            assert!(f.intrinsics.is_empty());
        }
    }

    fn make_reflected_crc32_table(poly: u32) -> [u32; 256] {
        let mut table = [0u32; 256];
        for i in 0..256usize {
            let mut c = to_u32(i);
            for _ in 0..8 {
                if (c & 1) != 0 {
                    c = (c >> 1) ^ poly;
                } else {
                    c >>= 1;
                }
            }
            table[i] = c;
        }
        table
    }

    fn ref_crc32_with_table(bytes: &[u8], table: &[u32; 256]) -> u32 {
        let mut crc = 0xffff_ffffu32;
        for &b in bytes {
            let idx = usize::from(crc.to_le_bytes()[0] ^ b);
            crc = table[idx] ^ (crc >> 8);
        }
        !crc
    }

    struct CrcCallee<'a> {
        callee: View<'a>,
        callee_ref: crate::func::RefId,
    }

    impl eval::Bodies for CrcCallee<'_> {
        fn callee(
            &self,
            from: eval::BodyId,
            reference: crate::func::RefId,
        ) -> Option<(eval::BodyId, View<'_>)> {
            if from == eval::BodyId([1; 32]) && reference == self.callee_ref {
                Some((eval::BodyId([2; 32]), self.callee))
            } else {
                None
            }
        }
    }

    fn crc_table_bytes(table: &[u32; 256]) -> [u8; 1024] {
        let mut bytes = [0u8; 1024];
        for (chunk, word) in bytes.chunks_exact_mut(4).zip(table.iter()) {
            chunk.copy_from_slice(&word.to_le_bytes());
        }
        bytes
    }

    fn eval_crc32_func(callee: View<'_>, bytes: &[u8], align_off: usize) -> u32 {
        let wave_allocator = blaze_own::Erased::new(TestHeap);
        let wave_alloc = wave_allocator.handle();
        let mut padded = super::super::scratch_vec::<u8>(align_off + bytes.len().max(1), wave_alloc);
        for _ in 0..align_off {
            with alloc = wave_alloc { padded.push(0xAA) };
        }
        with alloc = wave_alloc { padded.extend_from_slice(bytes) };
        if padded.is_empty() {
            with alloc = wave_alloc { padded.push(0) };
        }

        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let data_ref = b.data(&padded, 3, &[]);
        let base_ptr = b.data_addr(data_ref);
        let off_v = b.iconst(Ty::I64, must_ok(u128::try_from(align_off)));
        let slice_ptr = b.ptr_add(Flags::NONE, base_ptr, off_v);
        let len_v = b.iconst(Ty::I64, must_ok(u128::try_from(bytes.len())));
        let callee_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I32)],
        );
        let callee_ref = b.reference(crate::func::RefKind::Func, 0);
        let res = b.call(Flags::NONE, callee_ref, callee_sig, &[slice_ptr, len_v]);
        b.ret(&[res]);
        let driver = must_ok(b.finish_checked());

        let bodies = CrcCallee { callee, callee_ref };
        let outcome = must_ok(eval::run_calls_in(
            driver.view(),
            eval::BodyId([1; 32]),
            &[],
            100_000,
            &bodies,
            TestHeap,
        ));
        match outcome {
            Outcome::Returned(vals) => match vals.as_slice() {
                [Val::Int(v)] => must_ok(u32::try_from(*v & 0xffff_ffff)),
                other => panic!("unexpected return values: {other:?}"),
            },
            other => panic!("unexpected eval outcome: {other:?}"),
        }
    }

    /// Builds exact `w9b` rotated `SingleBlock` pointer-IV CRC-32 table loop with `PreTerm::Br`:
    /// `fn(bytes_ptr: ptr, len: i64) -> i32`.
    fn build_crc32_single_block_br(direct_escape: bool, data: &[u8], narrow: bool) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let hdr = b.create_block(BlockKind::Normal);
        let after_loop = if direct_escape { Some(b.create_block(BlockKind::Normal)) } else { None };
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let p_init = b.param(Ty::PTR);
        let len = b.param(Ty::I64);
        let table_ref = b.data(data, 2, &[]);
        let table = b.data_addr(table_ref);
        let end_ptr = b.ptr_add(Flags::NONE, p_init, len);
        let init_crc = b.iconst(Ty::I32, 0xffff_ffff);
        let empty = b.icmp(IntCond::Eq, p_init, end_ptr);
        let one = b.iconst(Ty::I64, 1);
        let k2 = b.iconst(if narrow { Ty::I8 } else { Ty::I64 }, 2);
        let k8 = b.iconst(Ty::I32, 8);
        b.br(Flags::NONE, empty, (exit, &[init_crc]), (hdr, &[p_init, init_crc]));

        b.begin(hdr);
        let p = b.param(Ty::PTR);
        let crc = b.param(Ty::I32);
        let byte = b.load(Ty::I8, Flags::NONE, p, 0, MemAttrs::default());
        let p_next = b.ptr_add(Flags::NONE, p, one);
        let crc_lo = b.convert(Op::Trunc, Flags::NONE, Ty::I8, crc);
        let xored = b.binary(Op::Xor, Flags::NONE, crc_lo, byte);
        let off = if narrow {
            let scaled = b.binary(Op::Shl, Flags::NONE, xored, k2);
            b.convert(Op::Zext, Flags::NONE, Ty::I64, scaled)
        } else {
            let idx = b.convert(Op::Zext, Flags::NONE, Ty::I64, xored);
            b.binary(Op::Shl, Flags::NONE, idx, k2)
        };
        let t_addr = b.ptr_add(Flags::NONE, table, off);
        let t_val = b.load(Ty::I32, Flags::NONE, t_addr, 0, MemAttrs::aligned(2));
        let crc_shr = b.binary(Op::Lshr, Flags::NONE, crc, k8);
        let crc_next = b.binary(Op::Xor, Flags::NONE, t_val, crc_shr);
        let keep = b.icmp(IntCond::Ne, p_next, end_ptr);
        if let Some(after) = after_loop {
            b.br(Flags::NONE, keep, (hdr, &[p_next, crc_next]), (after, &[]));
            b.begin(after);
            b.jump((exit, &[crc_next]));
        } else {
            b.br(Flags::NONE, keep, (hdr, &[p_next, crc_next]), (exit, &[crc_next]));
        }

        b.begin(exit);
        let final_crc = b.param(Ty::I32);
        let inv = b.unary(Op::Not, Flags::NONE, final_crc);
        b.ret(&[inv]);
        must_ok(b.finish_checked())
    }

    /// Builds `HeaderBody` (`PreTerm::Jump`, counted `i in 0..n`) CRC-32 table loop using
    /// `And(Xor(Zext(crc), Zext(b)), 0xff)` + `Mul(idx, 4)` index form.
    fn build_crc32_header_body_counted(data: &[u8]) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let bytes = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let table_ref = b.data(data, 2, &[]);
        let table = b.data_addr(table_ref);
        let z0 = b.iconst(Ty::I64, 0);
        let init_crc = b.iconst(Ty::I32, 0xffff_ffff);
        b.jump((hdr, &[z0, init_crc]));

        b.begin(hdr);
        let i = b.param(Ty::I64);
        let crc = b.param(Ty::I32);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));

        b.begin(body);
        let bp = b.ptr_add(Flags::NONE, bytes, i);
        let byte = b.load(Ty::I8, Flags::NONE, bp, 0, MemAttrs::default());
        let crc64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, crc);
        let byte64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, byte);
        let xored = b.binary(Op::Xor, Flags::NONE, crc64, byte64);
        let kff = b.iconst(Ty::I64, 0xff);
        let idx = b.binary(Op::And, Flags::NONE, xored, kff);
        let k4 = b.iconst(Ty::I64, 4);
        let off = b.binary(Op::Mul, Flags::NONE, idx, k4);
        let t_addr = b.ptr_add(Flags::NONE, table, off);
        let t_val = b.load(Ty::I32, Flags::NONE, t_addr, 0, MemAttrs::aligned(2));
        let k8 = b.iconst(Ty::I32, 8);
        let crc_shr = b.binary(Op::Lshr, Flags::NONE, crc, k8);
        let crc_next = b.binary(Op::Xor, Flags::NONE, crc_shr, t_val);
        let one = b.iconst(Ty::I64, 1);
        let i_next = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((hdr, &[i_next, crc_next]));

        b.begin(exit);
        let inv = b.unary(Op::Not, Flags::NONE, crc);
        b.ret(&[inv]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn crc_rejects_short_table_and_wrapping_scale() {
        let data = crc_table_bytes(&make_reflected_crc32_table(0xEDB8_8320));
        for orig in [
            build_crc32_single_block_br(false, &data[..1020], false),
            build_crc32_single_block_br(false, &data, true),
        ] {
            let out = must_ok(lower_simd_idioms(orig.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
            assert_eq!(out.stats.crc32_loops, 0);
        }
    }

    #[test]
    fn lower_crc32_table_ieee_single_block_and_header_body() {
        let ieee_table = make_reflected_crc32_table(0xEDB8_8320);
        let mut payload = [0u8; 131];
        for (i, slot) in payload.iter_mut().enumerate() {
            *slot = ((i * 73 + 19) ^ (i >> 1)).to_le_bytes()[0];
        }
        let lengths = [0usize, 1, 7, 8, 63, 64, 65, 95, 96, 97, 131];
        let offsets = [0usize, 1, 3, 7];

        let data = crc_table_bytes(&ieee_table);
        for orig in [
            build_crc32_single_block_br(false, &data, false),
            build_crc32_single_block_br(true, &data, false),
            build_crc32_header_body_counted(&data),
        ] {
            let out = must_ok(lower_simd_idioms(orig.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
            let v = out.func.view();
            must_ok(verify(v));
            assert_eq!(out.stats.crc32_loops, 1);
            assert!(has_intrinsic(&v, A64_CRC32B_INTRINSIC));
            assert!(has_intrinsic(&v, A64_CRC32X_INTRINSIC));
            assert_eq!(count_intrinsic_calls(&v, A64_CRC32B_INTRINSIC), 1);
            assert_eq!(count_intrinsic_calls(&v, A64_CRC32X_INTRINSIC), 5);

            // Idempotence: a second pass must not re-transform the lowered function.
            let out2 = must_ok(lower_simd_idioms(v, SimdIdiomOpts::apple_silicon(), TestHeap));
            assert_eq!(out2.stats.crc32_loops, 0);

            for &len in &lengths {
                let slice = &payload[..len];
                let expected = ref_crc32_with_table(slice, &ieee_table);
                for &off in &offsets {
                    let got_orig = eval_crc32_func(orig.view(), slice, off);
                    let got_opt = eval_crc32_func(v, slice, off);
                    assert_eq!(got_orig, expected, "scalar mismatch len={len} off={off}");
                    assert_eq!(got_opt, expected, "fast-path mismatch len={len} off={off}");
                }
            }
        }
    }

    #[test]
    fn lower_crc32_table_castagnoli_crc32c() {
        let cast_table = make_reflected_crc32_table(0x82F6_3B78);
        let mut payload = [0u8; 100];
        for (i, slot) in payload.iter_mut().enumerate() {
            *slot = ((i * 131 + 7) & 0xff).to_le_bytes()[0];
        }
        let orig = build_crc32_single_block_br(false, &crc_table_bytes(&cast_table), false);
        let out = must_ok(lower_simd_idioms(orig.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        let v = out.func.view();
        must_ok(verify(v));
        assert_eq!(out.stats.crc32_loops, 1);
        assert!(has_intrinsic(&v, A64_CRC32CB_INTRINSIC));
        assert!(has_intrinsic(&v, A64_CRC32CX_INTRINSIC));
        assert_eq!(count_intrinsic_calls(&v, A64_CRC32CB_INTRINSIC), 1);
        assert_eq!(count_intrinsic_calls(&v, A64_CRC32CX_INTRINSIC), 5);

        for &len in &[0usize, 64, 100] {
            let slice = &payload[..len];
            let expected = ref_crc32_with_table(slice, &cast_table);
            let got_orig = eval_crc32_func(orig.view(), slice, 1);
            let got_opt = eval_crc32_func(v, slice, 1);
            assert_eq!(got_orig, expected);
            assert_eq!(got_opt, expected);
        }
    }

    #[test]
    fn lower_crc32_table_adversarial_mutated_entry_falls_back_soundly() {
        let ieee_table = make_reflected_crc32_table(0xEDB8_8320);
        let mut tampered = ieee_table;
        // Keep `table[128] == 0xEDB8_8320` intact so the O(1) probe succeeds and ONLY the
        // exhaustive 256-entry verifier catches the single-bit mutation in `table[255]`.
        tampered[255] ^= 1;

        // First byte `0x00` with initial `crc = 0xffff_ffff` hits `idx = 0xff ^ 0x00 = 255` immediately!
        let mut payload = [0u8; 128];
        for (i, slot) in payload.iter_mut().enumerate() {
            *slot = (i * 17).to_le_bytes()[0];
        }
        let orig = build_crc32_single_block_br(false, &crc_table_bytes(&tampered), false);
        let out = must_ok(lower_simd_idioms(orig.view(), SimdIdiomOpts::apple_silicon(), TestHeap));
        let v = out.func.view();
        must_ok(verify(v));
        assert_eq!(out.stats.crc32_loops, 1);

        let expected_tampered = ref_crc32_with_table(&payload, &tampered);
        let expected_ieee = ref_crc32_with_table(&payload, &ieee_table);
        assert_ne!(
            expected_tampered, expected_ieee,
            "test input must observe tampered table[255] so fallback is non-vacuously proven"
        );

        let got_orig = eval_crc32_func(orig.view(), &payload, 0);
        let got_opt = eval_crc32_func(v, &payload, 0);
        assert_eq!(got_orig, expected_tampered);
        assert_eq!(got_opt, expected_tampered);
    }
}
