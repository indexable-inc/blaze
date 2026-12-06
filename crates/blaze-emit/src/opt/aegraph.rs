//! Single-Pass Cranelift-Style Acyclic E-Graph (`aegraph`) Mid-End Optimizer.
//!
//! Replaces redundant multi-round fixpoint CSE / constant-folding / algebraic-simplification /
//! strength-reduction / propagation / DCE loops with one linear pass over the dominator tree:
//!
//! 1. **Single-pass dominator-tree preorder e-graph construction:**
//!    - Flat union-find e-classes ([`EClassId`]) + open-addressed scoped hash-consing GVN table
//!      (`ScopedGvn`) with O(block-size) rollback on dominator-subtree exit.
//!    - Algebraic identities, absorbing elements, involutions, constant folding, strength
//!      reduction (`x * 2^k -> x << k`, `udiv`/`urem` by `2^k`, `x * -1 -> neg(x)`,
//!      Granlund–Montgomery magic `udiv`/`urem`), associative reassociation (`(x + c1) + c2`,
//!      `(x * c1) * c2`, bitwise & shift chains), cmp/select simplifications, FMA contraction,
//!      POPL '25 Dis/Equality Graphs (`DiseqTable`) + dominator-scoped contextual `Op::Assume` &
//!      `Op::Br` edge equalities/disequalities (`ScopedCtxEq`), sound dominator-scoped
//!      store-to-load forwarding, and `Flags::PURE` call GVN all fire **inline on insertion**
//!      (zero fixpoint iteration!).
//! 2. **Single-pass bottom-up cost-based extraction:**
//!    - Because the e-graph is strictly acyclic (`child_class < parent_class`), one linear sweep
//!      over `0..num_classes` computes the exact minimal hardware-calibrated cost and selects the
//!      lowest-cost representative `ENode` per e-class.
//! 3. **Single-pass liveness-guided elaboration:**
//!    - Constant `Br`/`Switch` folding to `Jump`, unreachable-block pruning, reverse-worklist
//!      liveness through chosen `best_node`s (integrated DCE), and one linear SSA emission pass
//!      with forward-operand fixups for non-RPO dominating blocks, verified with `verify_in`.

use blaze_lir::{
    Block, Flags, FloatCond, Func, IntCond, Op, Scalar, Ty, View,
    cfg::CfgAnalysis,
    func::{NONE, RefKind},
    op::{Field, Layout, Res},
    simplify::SimplifyError,
    verify::verify_in,
};
use blaze_own::{Alloc, Vec};

use super::release_opts::{MagicUdiv64, compute_magic_udiv64};

/// Canonical e-class handle in the acyclic e-graph.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EClassId(pub u32);

impl EClassId {
    #[inline]
    fn idx(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}

/// Configuration for [`aegraph_optimize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AegraphOpts {
    /// Contract `fadd[contract](fmul(a, b), c)` into native hardware `Op::Fma(a, b, c)`.
    pub hardware_fma: bool,
    /// Strength-reduce non-power-of-2 64-bit unsigned `udiv`/`urem` by constant via
    /// Granlund–Montgomery `umulhi` + shift.
    pub magic_udiv64: bool,
}

impl AegraphOpts {
    pub const fn new(hardware_fma: bool) -> Self {
        Self { hardware_fma, magic_udiv64: true }
    }
}

/// Telemetry emitted by [`aegraph_optimize`] (Rule 23 causal proof counters).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct AegraphStats {
    pub insts_before: u32,
    pub insts_after: u32,
    /// Dominator-scoped hash-consing CSE / GVN hits (pure ops, constants, forwarded loads, pure calls).
    pub cse_hits: u32,
    /// Algebraic identity, involution, reassociation, cmp/select, and FMA rewrites fired inline.
    pub rewrites: u32,
    /// Exact compile-time constant folds.
    pub constants_folded: u32,
    /// Strength reductions chosen by bottom-up cost extraction.
    pub strength_reductions: u32,
    /// Dead pure instructions elided directly by integrated liveness-guided elaboration.
    pub dead_elided: u32,
    /// Constant or redundant-target `Br`/`Switch` terminators folded into `Op::Jump`.
    pub branches_folded: u32,
    /// Natural loop headers detected from the single `CfgAnalysis` pass.
    pub natural_loops: u32,
    /// Total e-classes allocated.
    pub eclasses_created: u32,
    /// Total e-nodes inserted across all e-classes.
    pub enodes_created: u32,
}

impl AegraphStats {
    #[inline]
    pub const fn any_change(&self) -> bool {
        self.cse_hits > 0
            || self.rewrites > 0
            || self.constants_folded > 0
            || self.strength_reductions > 0
            || self.dead_elided > 0
            || self.branches_folded > 0
            || self.insts_after != self.insts_before
    }
}

/// Result of [`aegraph_optimize`]: verified LIR [`Func`] and optimization telemetry.
pub struct AegraphOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub stats: AegraphStats,
}

#[inline]
fn u32_ix(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn usize_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn low_u32(v: u128) -> u32 {
    let b = v.to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

#[inline]
fn low_u64(v: u128) -> u64 {
    let b = v.to_le_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

#[inline]
fn hash_to_usize(h: u64) -> usize {
    usize::try_from(h).unwrap_or_else(|_| u32_ix(low_u32(u128::from(h))))
}

#[inline]
const fn invert_int_cond(c: IntCond) -> IntCond {
    match c {
        IntCond::Eq => IntCond::Ne,
        IntCond::Ne => IntCond::Eq,
        IntCond::Ult => IntCond::Uge,
        IntCond::Ule => IntCond::Ugt,
        IntCond::Ugt => IntCond::Ule,
        IntCond::Uge => IntCond::Ult,
        IntCond::Slt => IntCond::Sge,
        IntCond::Sle => IntCond::Sgt,
        IntCond::Sgt => IntCond::Sle,
        IntCond::Sge => IntCond::Slt,
    }
}

#[inline]
const fn int_cond_byte(c: IntCond) -> u8 {
    match c {
        IntCond::Eq => 0,
        IntCond::Ne => 1,
        IntCond::Ult => 2,
        IntCond::Ule => 3,
        IntCond::Ugt => 4,
        IntCond::Uge => 5,
        IntCond::Slt => 6,
        IntCond::Sle => 7,
        IntCond::Sgt => 8,
        IntCond::Sge => 9,
    }
}

#[inline]
fn int_mask(bits: u32) -> u128 {
    match bits {
        0 => 0,
        128.. => u128::MAX,
        w => (1u128 << w) - 1,
    }
}

#[inline]
fn sext_val(v: u128, bits: u32) -> i128 {
    if bits == 0 {
        return 0;
    }
    let shift = 128u32.saturating_sub(bits);
    ((v << shift) as i128) >> shift
}

#[inline]
fn scalar_int_bits(ty: Ty, ptr_bits: u32) -> Option<(u32, u128)> {
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }
    let bits = ty.bits(ptr_bits);
    if bits == 0 || bits > 128 {
        return None;
    }
    Some((bits, int_mask(bits)))
}

#[inline]
fn iconst_decode(word: u32, bits: u32) -> u128 {
    let raw = if bits <= 32 {
        u128::from(word)
    } else {
        i128::from(word.cast_signed()).cast_unsigned()
    };
    raw & int_mask(bits)
}

#[inline]
fn wide_decode(words: &[u32], bits: u32) -> u128 {
    let mut v = 0u128;
    for &w in words.iter().rev() {
        v = (v << 32) | u128::from(w);
    }
    v & int_mask(bits)
}

#[inline]
fn is_pow2_gt1(v: u128) -> Option<u32> {
    if v > 1 && (v & (v - 1)) == 0 {
        Some(v.trailing_zeros())
    } else {
        None
    }
}

#[inline]
fn is_commutative(op: Op) -> bool {
    matches!(
        op,
        Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Umin | Op::Umax | Op::Smin | Op::Smax
    )
}

#[inline]
fn is_trap_free_div_rem(op: Op, cb: Option<u128>, mask: u128) -> bool {
    match op {
        Op::Udiv | Op::Urem => cb.is_some_and(|d| d != 0),
        Op::Sdiv | Op::Srem => cb.is_some_and(|d| d != 0 && d != mask),
        _ => true,
    }
}

/// Exact integer binary evaluation matching `blaze_lir::arith::binary` (returns `None` on trap).
fn eval_int_binary(op: Op, a: u128, b: u128, bits: u32) -> Option<u128> {
    let m = int_mask(bits);
    let a = a & m;
    let b = b & m;
    let sa = sext_val(a, bits);
    let sb = sext_val(b, bits);
    let smin = if bits >= 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
    let smax = if bits >= 128 { i128::MAX } else { (1i128 << (bits - 1)) - 1 };
    let amt = u32::try_from(b % u128::from(bits)).unwrap_or(0);
    let res = match op {
        Op::Add => a.wrapping_add(b) & m,
        Op::Sub => a.wrapping_sub(b) & m,
        Op::Mul => a.wrapping_mul(b) & m,
        Op::Udiv => {
            if b == 0 {
                return None;
            }
            a / b
        }
        Op::Urem => {
            if b == 0 {
                return None;
            }
            a % b
        }
        Op::Sdiv => {
            if b == 0 || (sa == smin && sb == -1) {
                return None;
            }
            sa.wrapping_div(sb).cast_unsigned() & m
        }
        Op::Srem => {
            if b == 0 || b == m {
                return None;
            }
            sa.wrapping_rem(sb).cast_unsigned() & m
        }
        Op::And => a & b,
        Op::Or => a | b,
        Op::Xor => a ^ b,
        Op::Shl => (a << amt) & m,
        Op::Lshr => a >> amt,
        Op::Ashr => (sa >> amt).cast_unsigned() & m,
        Op::Rotl => {
            if amt == 0 {
                a
            } else {
                ((a << amt) | (a >> (bits - amt))) & m
            }
        }
        Op::Rotr => {
            if amt == 0 {
                a
            } else {
                ((a >> amt) | (a << (bits - amt))) & m
            }
        }
        Op::Umin => a.min(b),
        Op::Umax => a.max(b),
        Op::Smin => sa.min(sb).cast_unsigned() & m,
        Op::Smax => sa.max(sb).cast_unsigned() & m,
        Op::UaddSat => match a.checked_add(b) {
            Some(s) if s <= m => s,
            _ => m,
        },
        Op::UsubSat => a.saturating_sub(b),
        Op::SaddSat => {
            if bits == 128 {
                sa.saturating_add(sb).cast_unsigned()
            } else {
                sa.saturating_add(sb).clamp(smin, smax).cast_unsigned() & m
            }
        }
        Op::SsubSat => {
            if bits == 128 {
                sa.saturating_sub(sb).cast_unsigned()
            } else {
                sa.saturating_sub(sb).clamp(smin, smax).cast_unsigned() & m
            }
        }
        _ => return None,
    };
    Some(res)
}

/// Exact integer unary evaluation matching `blaze_lir::arith::unary`.
fn eval_int_unary(op: Op, a: u128, bits: u32) -> Option<u128> {
    let m = int_mask(bits);
    let a = a & m;
    let spare = 128u32.saturating_sub(bits);
    Some(match op {
        Op::Neg => a.wrapping_neg() & m,
        Op::Not => !a & m,
        Op::Clz => u128::from(a.leading_zeros().saturating_sub(spare)),
        Op::Ctz => {
            if a == 0 {
                u128::from(bits)
            } else {
                u128::from(a.trailing_zeros())
            }
        }
        Op::Popcnt => u128::from(a.count_ones()),
        Op::Bswap => {
            if bits < 16 {
                a
            } else {
                a.swap_bytes() >> spare
            }
        }
        Op::Bitrev => a.reverse_bits() >> spare,
        _ => return None,
    })
}

/// Exact integer comparison matching `blaze_lir::arith::compare`.
fn eval_int_cmp(cond: IntCond, a: u128, b: u128, bits: u32) -> bool {
    let m = int_mask(bits);
    let (a, b) = (a & m, b & m);
    let (sa, sb) = (sext_val(a, bits), sext_val(b, bits));
    match cond {
        IntCond::Eq => a == b,
        IntCond::Ne => a != b,
        IntCond::Ult => a < b,
        IntCond::Ule => a <= b,
        IntCond::Ugt => a > b,
        IntCond::Uge => a >= b,
        IntCond::Slt => sa < sb,
        IntCond::Sle => sa <= sb,
        IntCond::Sgt => sa > sb,
        IntCond::Sge => sa >= sb,
    }
}

fn eval_float_unary(op: Op, ty: Ty, bits: u64) -> Option<u64> {
    match (op, ty.elem()) {
        (Op::Fneg, Scalar::F32) => Some(bits ^ (1u64 << 31)),
        (Op::Fabs, Scalar::F32) => Some(bits & !(1u64 << 31)),
        (Op::Fneg, Scalar::F64) => Some(bits ^ (1u64 << 63)),
        (Op::Fabs, Scalar::F64) => Some(bits & !(1u64 << 63)),
        _ => None,
    }
}

fn eval_float_binary(op: Op, ty: Ty, a: u64, b: u64) -> Option<u64> {
    match ty.elem() {
        Scalar::F32 => {
            let fa = f32::from_bits(u32::try_from(a).ok()?);
            let fb = f32::from_bits(u32::try_from(b).ok()?);
            if fa.is_nan() || fb.is_nan() {
                return None;
            }
            let r = match op {
                Op::Fadd => fa + fb,
                Op::Fsub => fa - fb,
                Op::Fmul => fa * fb,
                Op::Fdiv => fa / fb,
                _ => return None,
            };
            if r.is_nan() {
                return None;
            }
            Some(u64::from(r.to_bits()))
        }
        Scalar::F64 => {
            let fa = f64::from_bits(a);
            let fb = f64::from_bits(b);
            if fa.is_nan() || fb.is_nan() {
                return None;
            }
            let r = match op {
                Op::Fadd => fa + fb,
                Op::Fsub => fa - fb,
                Op::Fmul => fa * fb,
                Op::Fdiv => fa / fb,
                _ => return None,
            };
            if r.is_nan() {
                return None;
            }
            Some(r.to_bits())
        }
        _ => None,
    }
}

fn eval_float_cmp(cond: FloatCond, ty: Ty, a: u64, b: u64) -> Option<bool> {
    let (ord, eq, lt, gt) = match ty.elem() {
        Scalar::F32 => {
            let fa = f32::from_bits(u32::try_from(a).ok()?);
            let fb = f32::from_bits(u32::try_from(b).ok()?);
            (!fa.is_nan() && !fb.is_nan(), fa == fb, fa < fb, fa > fb)
        }
        Scalar::F64 => {
            let fa = f64::from_bits(a);
            let fb = f64::from_bits(b);
            (!fa.is_nan() && !fb.is_nan(), fa == fb, fa < fb, fa > fb)
        }
        _ => return None,
    };
    Some(match cond {
        FloatCond::False => false,
        FloatCond::Oeq => ord && eq,
        FloatCond::One => ord && !eq,
        FloatCond::Olt => ord && lt,
        FloatCond::Ole => ord && (lt || eq),
        FloatCond::Ogt => ord && gt,
        FloatCond::Oge => ord && (gt || eq),
        FloatCond::Ord => ord,
        FloatCond::Ueq => !ord || eq,
        FloatCond::Une => !ord || !eq,
        FloatCond::Ult => !ord || lt,
        FloatCond::Ule => !ord || lt || eq,
        FloatCond::Ugt => !ord || gt,
        FloatCond::Uge => !ord || gt || eq,
        FloatCond::Uno => !ord,
        FloatCond::True => true,
    })
}

/// Exact list of side-effect-free LIR ops eligible for DCE (matching `blaze_lir::simplify::dce::removable`).
#[inline]
fn is_removable_pure_op(op: Op) -> bool {
    matches!(
        op,
        Op::Iconst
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
            | Op::PtrAdd
            | Op::PtrAddr
            | Op::PtrWithAddr
            | Op::FuncAddr
            | Op::DataAddr
            | Op::SlotAddr
            | Op::Splat
            | Op::Extract
            | Op::Insert
            | Op::Shuffle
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
    )
}

/// Hash-consing key for pure expressions in [`ScopedGvn`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct GvnKey {
    op: u8,
    cond: u8,
    ty: u16,
    a: u32,
    b: u32,
    c: u32,
}

impl GvnKey {
    const EMPTY: Self = Self { op: 0xFF, cond: 0xFF, ty: 0xFFFF, a: NONE, b: NONE, c: NONE };

    #[inline]
    fn hash(self) -> usize {
        let mut h = u64::from(self.op)
            | (u64::from(self.cond) << 8)
            | (u64::from(self.ty) << 16)
            | (u64::from(self.a) << 32);
        h = h.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h ^= u64::from(self.b) | (u64::from(self.c) << 32);
        h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        h ^= h >> 31;
        usize::try_from(h).unwrap_or(0)
    }
}

/// Dominator-scoped open-addressed hash-consing table with O(block-size) rollback.
struct ScopedGvn<'a> {
    keys: Vec<GvnKey, Alloc<'a>>,
    vals: Vec<u32, Alloc<'a>>,
    mask: usize,
    undo: Vec<(usize, GvnKey, u32), Alloc<'a>>,
}

impl<'a> ScopedGvn<'a> {
    fn new(hint_insts: usize, alloc: Alloc<'a>) -> Self {
        let cap = hint_insts.saturating_mul(3).max(32).next_power_of_two();
        Self {
            keys: Vec::from_elem_in(GvnKey::EMPTY, cap, alloc),
            vals: Vec::from_elem_in(NONE, cap, alloc),
            mask: cap - 1,
            undo: Vec::with_capacity_in(hint_insts.max(32), alloc),
        }
    }

    #[inline]
    fn mark(&self) -> usize {
        self.undo.len()
    }

    #[inline]
    fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some((slot, prev_key, prev_val)) = self.undo.pop() {
                if let Some(k) = self.keys.get_mut(slot) {
                    *k = prev_key;
                }
                if let Some(v) = self.vals.get_mut(slot) {
                    *v = prev_val;
                }
            }
        }
    }

    #[inline]
    fn lookup(&self, key: GvnKey) -> Option<EClassId> {
        let mut slot = key.hash() & self.mask;
        for _ in 0..=self.mask {
            let k = self.keys.get(slot).copied().unwrap_or(GvnKey::EMPTY);
            if k == GvnKey::EMPTY {
                return None;
            }
            if k == key {
                let v = self.vals.get(slot).copied().unwrap_or(NONE);
                return (v != NONE).then_some(EClassId(v));
            }
            slot = (slot + 1) & self.mask;
        }
        None
    }

    /// Inserts `key -> val` if absent (returning `None`), or returns `Some(existing)` on CSE hit.
    #[inline]
    fn get_or_insert(&mut self, key: GvnKey, val: EClassId) -> Option<EClassId> {
        let mut slot = key.hash() & self.mask;
        for _ in 0..=self.mask {
            let k = self.keys.get(slot).copied().unwrap_or(GvnKey::EMPTY);
            if k == GvnKey::EMPTY {
                self.undo.push((slot, GvnKey::EMPTY, NONE));
                if let Some(ks) = self.keys.get_mut(slot) {
                    *ks = key;
                }
                if let Some(vs) = self.vals.get_mut(slot) {
                    *vs = val.0;
                }
                return None;
            }
            if k == key {
                let existing = self.vals.get(slot).copied().unwrap_or(NONE);
                if existing != NONE {
                    return Some(EClassId(existing));
                }
                self.undo.push((slot, k, NONE));
                if let Some(vs) = self.vals.get_mut(slot) {
                    *vs = val.0;
                }
                return None;
            }
            slot = (slot + 1) & self.mask;
        }
        None
    }
}

/// Canonical unordered e-class pair (`lo < hi`) representing a proven disequality `lo != hi`
/// inside the acyclic e-graph (POPL '25 Dis/Equality Graphs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct DiseqPair {
    lo: u32,
    hi: u32,
}

impl DiseqPair {
    #[inline]
    const fn new(a: EClassId, b: EClassId) -> Self {
        if a.0 < b.0 { Self { lo: a.0, hi: b.0 } } else { Self { lo: b.0, hi: a.0 } }
    }

    #[inline]
    fn hash(self) -> usize {
        let mut h = 0x517C_C1B7_2722_0A95u64;
        h = (h ^ u64::from(self.lo)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h = (h ^ u64::from(self.hi)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        hash_to_usize(h ^ (h >> 32))
    }
}

/// Canonical `(cls, cval)` key representing a proven disequality `cls != cval`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct DiseqConstKey {
    cls: u32,
    cval: u128,
}

impl DiseqConstKey {
    #[inline]
    fn hash(self) -> usize {
        let mut h = 0x9E37_79B9_7F4A_7C15u64;
        h = (h ^ u64::from(self.cls)).wrapping_mul(0x517C_C1B7_2722_0A95);
        h = (h ^ low_u64(self.cval)).wrapping_mul(0x517C_C1B7_2722_0A95);
        h = (h ^ low_u64(self.cval >> 64)).wrapping_mul(0x517C_C1B7_2722_0A95);
        hash_to_usize(h ^ (h >> 32))
    }
}

/// Rollback watermark for [`DiseqTable`] on dominator-scope entry/exit.
#[derive(Clone, Copy, Debug)]
struct DiseqMark {
    pair_len: usize,
    const_len: usize,
}

/// Returns `true` when `a` and `b` are provably distinct non-null stack allocations or a
/// stack slot compared against `Op::Null`:
/// - `SlotAddr(s)` vs `Null` (every stack slot allocation is non-null, including ZST slots), or
/// - `SlotAddr(s1)` vs `SlotAddr(s2)` with `s1 != s2` and both slots non-zero-sized (`size > 0`),
///   matching Rust's disjoint-allocation semantics while preserving ZST soundness.
#[inline]
fn is_distinct_slot_or_null(view: &View<'_>, eg: &AeGraph<'_>, a: EClassId, b: EClassId) -> bool {
    let ra = eg.find_const(a);
    let rb = eg.find_const(b);
    if ra == rb {
        return false;
    }
    let oa_inst = eg.class_owner.get(ra.idx()).copied().unwrap_or(NONE);
    let ob_inst = eg.class_owner.get(rb.idx()).copied().unwrap_or(NONE);
    if oa_inst == NONE || ob_inst == NONE {
        return false;
    }
    let ai = u32_ix(oa_inst);
    let bi = u32_ix(ob_inst);
    match (view.op(ai), view.op(bi)) {
        (Op::SlotAddr, Op::Null) | (Op::Null, Op::SlotAddr) => true,
        (Op::SlotAddr, Op::SlotAddr) => {
            let Some(sa) = view.data.get(ai).copied() else { return false };
            let Some(sb) = view.data.get(bi).copied() else { return false };
            if sa == sb {
                return false;
            }
            let size_a = view.slots.get(u32_ix(sa)).map_or(0, |s| s.size);
            let size_b = view.slots.get(u32_ix(sb)).map_or(0, |s| s.size);
            size_a > 0 && size_b > 0
        }
        _ => false,
    }
}

/// Dominator-scoped native disequality graph (`neq` edges) for POPL '25 Dis/Equality Graphs.
///
/// Tracks proven e-class pair inequalities (`a != b`) and e-class-vs-constant inequalities
/// (`x != k`) in open-addressed hash tables with O(1) lookup, O(1) insertion, O(1) distinct
/// non-null stack slot checks, equivalence-merge propagation, and exact undo-log rollback on
/// dominator-scope pop.
struct DiseqTable<'a> {
    pair_keys: Vec<Option<DiseqPair>, Alloc<'a>>,
    pair_undo: Vec<usize, Alloc<'a>>,
    pair_mask: usize,
    const_keys: Vec<Option<DiseqConstKey>, Alloc<'a>>,
    const_undo: Vec<usize, Alloc<'a>>,
    const_mask: usize,
}

impl<'a> DiseqTable<'a> {
    fn new(hint_insts: usize, alloc: Alloc<'a>) -> Self {
        let cap = hint_insts.saturating_mul(2).max(32).next_power_of_two();
        Self {
            pair_keys: Vec::from_elem_in(None, cap, alloc),
            pair_undo: Vec::new_in(alloc),
            pair_mask: cap - 1,
            const_keys: Vec::from_elem_in(None, cap, alloc),
            const_undo: Vec::new_in(alloc),
            const_mask: cap - 1,
        }
    }

    #[inline]
    fn mark(&self) -> DiseqMark {
        DiseqMark { pair_len: self.pair_undo.len(), const_len: self.const_undo.len() }
    }

    #[inline]
    fn rollback(&mut self, mark: DiseqMark) {
        while self.pair_undo.len() > mark.pair_len {
            if let Some(slot) = self.pair_undo.pop()
                && let Some(k) = self.pair_keys.get_mut(slot)
            {
                *k = None;
            }
        }
        while self.const_undo.len() > mark.const_len {
            if let Some(slot) = self.const_undo.pop()
                && let Some(k) = self.const_keys.get_mut(slot)
            {
                *k = None;
            }
        }
    }

    #[inline]
    fn insert_pair(&mut self, a: EClassId, b: EClassId) -> bool {
        if a == b || self.pair_undo.len().saturating_mul(2) >= self.pair_mask {
            return false;
        }
        let key = DiseqPair::new(a, b);
        let mut idx = key.hash() & self.pair_mask;
        for _ in 0..=self.pair_mask {
            match self.pair_keys.get(idx).copied().flatten() {
                Some(existing) if existing == key => return false,
                Some(_) => idx = (idx + 1) & self.pair_mask,
                None => {
                    if let Some(slot) = self.pair_keys.get_mut(idx) {
                        *slot = Some(key);
                    }
                    self.pair_undo.push(idx);
                    return true;
                }
            }
        }
        false
    }

    #[inline]
    fn insert_const_neq(&mut self, cls: EClassId, cval: u128) -> bool {
        if self.const_undo.len().saturating_mul(2) >= self.const_mask {
            return false;
        }
        let key = DiseqConstKey { cls: cls.0, cval };
        let mut idx = key.hash() & self.const_mask;
        for _ in 0..=self.const_mask {
            match self.const_keys.get(idx).copied().flatten() {
                Some(existing) if existing == key => return false,
                Some(_) => idx = (idx + 1) & self.const_mask,
                None => {
                    if let Some(slot) = self.const_keys.get_mut(idx) {
                        *slot = Some(key);
                    }
                    self.const_undo.push(idx);
                    return true;
                }
            }
        }
        false
    }

    /// Records `a != b` (and any implied constant disequalities `a != kb` / `b != ka`).
    #[inline]
    fn insert_neq(&mut self, a: EClassId, b: EClassId, ca: Option<u128>, cb: Option<u128>) {
        if a == b {
            return;
        }
        let _ = self.insert_pair(a, b);
        if let Some(kb) = cb {
            let _ = self.insert_const_neq(a, kb);
        }
        if let Some(ka) = ca {
            let _ = self.insert_const_neq(b, ka);
        }
    }

    #[inline]
    fn contains_pair(&self, a: EClassId, b: EClassId) -> bool {
        if a == b {
            return false;
        }
        let key = DiseqPair::new(a, b);
        let mut idx = key.hash() & self.pair_mask;
        for _ in 0..=self.pair_mask {
            match self.pair_keys.get(idx).copied().flatten() {
                Some(existing) if existing == key => return true,
                Some(_) => idx = (idx + 1) & self.pair_mask,
                None => return false,
            }
        }
        false
    }

    #[inline]
    fn contains_const_neq(&self, cls: EClassId, cval: u128) -> bool {
        let key = DiseqConstKey { cls: cls.0, cval };
        let mut idx = key.hash() & self.const_mask;
        for _ in 0..=self.const_mask {
            match self.const_keys.get(idx).copied().flatten() {
                Some(existing) if existing == key => return true,
                Some(_) => idx = (idx + 1) & self.const_mask,
                None => return false,
            }
        }
        false
    }

    /// O(1) disequality check: returns `true` when `a != b` is proven via explicit `neq` edges,
    /// value-vs-constant disequalities, distinct known constants, or distinct non-null stack slots.
    #[inline]
    fn is_neq(
        &self,
        view: &View<'_>,
        eg: &AeGraph<'_>,
        a: EClassId,
        b: EClassId,
        ca: Option<u128>,
        cb: Option<u128>,
    ) -> bool {
        if a == b {
            return false;
        }
        if let (Some(va), Some(vb)) = (ca, cb)
            && va != vb
        {
            return true;
        }
        if self.contains_pair(a, b) {
            return true;
        }
        if cb.is_some_and(|kb| self.contains_const_neq(a, kb))
            || ca.is_some_and(|ka| self.contains_const_neq(b, ka))
        {
            return true;
        }
        is_distinct_slot_or_null(view, eg, a, b)
    }

    /// Migrates active disequalities touching `old_rep` onto `new_rep` when contextual equality
    /// merges `old_rep == new_rep` (`a == b && a != c => b != c`). All migrated edges are appended
    /// to the active undo log and automatically rolled back on dominator-scope exit.
    fn propagate_eq(&mut self, old_rep: EClassId, new_rep: EClassId, new_const: Option<u128>) {
        if old_rep == new_rep {
            return;
        }
        let pair_n = self.pair_undo.len().min(256);
        for i in 0..pair_n {
            let Some(&slot) = self.pair_undo.get(i) else { break };
            if let Some(p) = self.pair_keys.get(slot).copied().flatten() {
                let other = if p.lo == old_rep.0 {
                    Some(EClassId(p.hi))
                } else if p.hi == old_rep.0 {
                    Some(EClassId(p.lo))
                } else {
                    None
                };
                if let Some(other) = other
                    && other != new_rep
                {
                    let _ = self.insert_pair(new_rep, other);
                    if let Some(k) = new_const {
                        let _ = self.insert_const_neq(other, k);
                    }
                }
            }
        }
        let const_n = self.const_undo.len().min(256);
        for i in 0..const_n {
            let Some(&slot) = self.const_undo.get(i) else { break };
            if let Some(ck) = self.const_keys.get(slot).copied().flatten()
                && ck.cls == old_rep.0
            {
                let _ = self.insert_const_neq(new_rep, ck.cval);
            }
        }
    }
}

/// Undo entry for [`ScopedCtxEq`] dominator-scope rollback.
#[derive(Clone, Copy)]
enum CtxEqUndo {
    Union {
        child: u32,
        parent: u32,
        old_parent_rank: u8,
        old_parent_rep: u32,
        old_parent_const: Option<u128>,
    },
    SetConst {
        root: u32,
        old_const: Option<u128>,
    },
}

/// Rollbackable dominator-scoped contextual equivalence & constant overlay over [`EClassId`].
///
/// Uses union-by-rank without path compression so every contextual equality (`a == b` from
/// dominating `Op::Br` or `Op::Assume`) or contextual constant (`c == true/false`) mutates O(1)
/// slots and rolls back cleanly on dominator-tree exit with zero scope leakage past merges.
struct ScopedCtxEq<'a> {
    parent: Vec<u32, Alloc<'a>>,
    rank: Vec<u8, Alloc<'a>>,
    rep: Vec<u32, Alloc<'a>>,
    ctx_const: Vec<Option<u128>, Alloc<'a>>,
    undo: Vec<CtxEqUndo, Alloc<'a>>,
}

impl<'a> ScopedCtxEq<'a> {
    fn new(hint_insts: usize, alloc: Alloc<'a>) -> Self {
        let cap = hint_insts.saturating_mul(2).max(32);
        Self {
            parent: Vec::with_capacity_in(cap, alloc),
            rank: Vec::with_capacity_in(cap, alloc),
            rep: Vec::with_capacity_in(cap, alloc),
            ctx_const: Vec::with_capacity_in(cap, alloc),
            undo: Vec::new_in(alloc),
        }
    }

    #[inline]
    fn ensure_id(&mut self, id: EClassId) {
        let target = id.idx().saturating_add(1);
        while self.parent.len() < target {
            let next = usize_u32(self.parent.len());
            self.parent.push(next);
            self.rank.push(0);
            self.rep.push(next);
            self.ctx_const.push(None);
        }
    }

    #[inline]
    fn mark(&self) -> usize {
        self.undo.len()
    }

    #[inline]
    fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some(entry) = self.undo.pop() {
                match entry {
                    CtxEqUndo::Union {
                        child,
                        parent,
                        old_parent_rank,
                        old_parent_rep,
                        old_parent_const,
                    } => {
                        if let Some(slot) = self.parent.get_mut(u32_ix(child)) {
                            *slot = child;
                        }
                        if let Some(slot) = self.rank.get_mut(u32_ix(parent)) {
                            *slot = old_parent_rank;
                        }
                        if let Some(slot) = self.rep.get_mut(u32_ix(parent)) {
                            *slot = old_parent_rep;
                        }
                        if let Some(slot) = self.ctx_const.get_mut(u32_ix(parent)) {
                            *slot = old_parent_const;
                        }
                    }
                    CtxEqUndo::SetConst { root, old_const } => {
                        if let Some(slot) = self.ctx_const.get_mut(u32_ix(root)) {
                            *slot = old_const;
                        }
                    }
                }
            }
        }
    }

    #[inline]
    fn find_root(&self, x: EClassId) -> EClassId {
        let mut cur = x.0;
        while let Some(&p) = self.parent.get(u32_ix(cur)) {
            if p == cur {
                return EClassId(cur);
            }
            cur = p;
        }
        EClassId(cur)
    }

    #[inline]
    fn rep_of(&self, x: EClassId, eg: &AeGraph<'_>) -> EClassId {
        let xr = eg.find_const(x);
        let r = self.find_root(xr);
        let rep = EClassId(self.rep.get(r.idx()).copied().unwrap_or(r.0));
        eg.find_const(rep)
    }

    #[inline]
    fn const_of(&self, x: EClassId, eg: &AeGraph<'_>) -> Option<u128> {
        let xr = eg.find_const(x);
        let r = self.find_root(xr);
        let rep = EClassId(self.rep.get(r.idx()).copied().unwrap_or(r.0));
        self.ctx_const
            .get(r.idx())
            .copied()
            .flatten()
            .or_else(|| eg.const_of(rep))
            .or_else(|| eg.const_of(xr))
    }

    #[inline]
    fn set_const(&mut self, x: EClassId, val: u128, eg: &AeGraph<'_>) {
        let xr = eg.find_const(x);
        if eg.const_of(xr).is_some() {
            return;
        }
        self.ensure_id(xr);
        let r = self.find_root(xr);
        let ri = r.idx();
        let Some(&old_const) = self.ctx_const.get(ri) else { return };
        if old_const == Some(val) {
            return;
        }
        self.undo.push(CtxEqUndo::SetConst { root: r.0, old_const });
        if let Some(slot) = self.ctx_const.get_mut(ri) {
            *slot = Some(val);
        }
    }

    /// Merges the contextual equivalence classes of `a` and `b`.
    /// Returns `Some((displaced_rep, chosen_rep, merged_const))` when two distinct classes merged.
    fn union(
        &mut self,
        a: EClassId,
        b: EClassId,
        eg: &AeGraph<'_>,
    ) -> Option<(EClassId, EClassId, Option<u128>)> {
        let ar = eg.find_const(a);
        let br = eg.find_const(b);
        self.ensure_id(ar);
        self.ensure_id(br);
        let ra = self.find_root(ar);
        let rb = self.find_root(br);
        if ra == rb {
            return None;
        }
        let rai = ra.idx();
        let rbi = rb.idx();
        let (Some(&rank_a), Some(&rank_b)) = (self.rank.get(rai), self.rank.get(rbi)) else {
            return None;
        };
        let (Some(&rep_a_raw), Some(&rep_b_raw)) = (self.rep.get(rai), self.rep.get(rbi)) else {
            return None;
        };
        let rep_a = eg.find_const(EClassId(rep_a_raw));
        let rep_b = eg.find_const(EClassId(rep_b_raw));
        let ca = self.ctx_const.get(rai).copied().flatten().or_else(|| eg.const_of(rep_a));
        let cb = self.ctx_const.get(rbi).copied().flatten().or_else(|| eg.const_of(rep_b));
        if let (Some(va), Some(vb)) = (ca, cb)
            && va != vb
        {
            return None;
        }

        let (parent, child) = if rank_a >= rank_b { (ra, rb) } else { (rb, ra) };
        let pi = parent.idx();
        let ci = child.idx();
        let old_parent_rank = self.rank.get(pi).copied().unwrap_or(0);
        let old_parent_rep = self.rep.get(pi).copied().unwrap_or(parent.0);
        let old_parent_const = self.ctx_const.get(pi).copied().flatten();

        self.undo.push(CtxEqUndo::Union {
            child: child.0,
            parent: parent.0,
            old_parent_rank,
            old_parent_rep,
            old_parent_const,
        });

        if let Some(slot) = self.parent.get_mut(ci) {
            *slot = parent.0;
        }
        if rank_a == rank_b
            && let Some(slot) = self.rank.get_mut(pi)
        {
            *slot = old_parent_rank.saturating_add(1);
        }
        // Prefer a globally constant representative, else the smaller (earlier dominating) e-class id.
        let (chosen_rep, displaced_rep) = match (
            eg.const_of(rep_a).is_some(),
            eg.const_of(rep_b).is_some(),
        ) {
            (true, false) => (rep_a, rep_b),
            (false, true) => (rep_b, rep_a),
            _ if rep_a.0 <= rep_b.0 => (rep_a, rep_b),
            _ => (rep_b, rep_a),
        };
        let merged_const = ca.or(cb);
        if let Some(slot) = self.rep.get_mut(pi) {
            *slot = chosen_rep.0;
        }
        if let Some(slot) = self.ctx_const.get_mut(pi) {
            *slot = merged_const;
        }
        Some((displaced_rep, chosen_rep, merged_const))
    }
}

/// If `idom_b` ends in `Op::Br(cond, then_blk, else_blk)` with distinct targets and EVERY path
/// entering `b` must first traverse the single branch edge `idom_b -> b` (all reachable preds of
/// `b` are either `idom_b` or back-edges dominated by `b`), returns `Some((cond, branch_truth))`.
fn dominating_br_edge_fact(
    view: &View<'_>,
    dom: &CfgAnalysis<Alloc<'_>>,
    idom_b: u32,
    b: u32,
) -> Option<(u32, bool)> {
    let term = view.terminator(Block(idom_b));
    if view.op(term) != Op::Br {
        return None;
    }
    let at = u32_ix(view.data.get(term).copied()?);
    let cond_raw = view.extra.get(at).copied()?;
    let then_blk = view.extra.get(at.checked_add(1)?).copied()?;
    let then_argc = u32_ix(view.extra.get(at.checked_add(2)?).copied()?);
    let else_at = at.checked_add(3)?.checked_add(then_argc)?;
    let else_blk = view.extra.get(else_at).copied()?;
    if then_blk == else_blk {
        return None;
    }
    let branch_truth = if b == then_blk {
        true
    } else if b == else_blk {
        false
    } else {
        return None;
    };
    let preds = dom.preds(b);
    if preds.is_empty() || !preds.iter().all(|&p| p == idom_b || dom.dominates(b, p)) {
        return None;
    }
    Some((cond_raw, branch_truth))
}

/// Enters a dominator-scoped contextual fact (`cond_cls == truth`) from an `Op::Assume` or a
/// dominating `Op::Br` edge into both [`ScopedCtxEq`] and [`DiseqTable`].
#[expect(
    clippy::too_many_arguments,
    reason = "contextual fact propagator takes disjoint read-only IR/e-graph slices alongside mutable ScopedCtxEq and DiseqTable"
)]
fn assert_contextual_fact<'a>(
    view: &View<'_>,
    eg: &AeGraph<'a>,
    inst_class: &[u32],
    cond_cls: EClassId,
    truth: bool,
    ctx_eq: &mut ScopedCtxEq<'a>,
    diseq: &mut DiseqTable<'a>,
    depth: u8,
) {
    if depth >= 4 {
        return;
    }
    let cond_root = eg.find_const(cond_cls);
    if eg.ty_of(cond_root) != Ty::I1.0 || eg.const_of(cond_root).is_some() {
        return;
    }
    let cond_rep = ctx_eq.rep_of(cond_root, eg);
    ctx_eq.set_const(cond_rep, u128::from(truth), eg);

    // Unwrap structural boolean negations (`Not`, `Xor(_, 1)`, `Select(c, 0, 1)`).
    if let ClassShape::Not(inner) = eg.shape_of(cond_root) {
        assert_contextual_fact(
            view,
            eg,
            inst_class,
            inner,
            !truth,
            ctx_eq,
            diseq,
            depth.saturating_add(1),
        );
        return;
    }

    let owner = eg.class_owner.get(cond_root.idx()).copied().unwrap_or(NONE);
    if owner == NONE {
        return;
    }
    let ci = u32_ix(owner);
    let op = view.op(ci);
    let flags = Flags(view.flags.get(ci).copied().unwrap_or(0));
    if op.info().flags.meanings_only(flags).0 != 0 {
        return;
    }

    let resolve_const = |raw: u32| -> Option<EClassId> {
        let cid = inst_class.get(u32_ix(raw)).copied().unwrap_or(NONE);
        (cid != NONE).then(|| eg.find_const(EClassId(cid)))
    };

    match op {
        Op::Icmp => {
            let Some(at) = view.data.get(ci).copied().map(u32_ix) else { return };
            let Some((cond_word, raw_a, raw_b)) = extra_triple(view, at) else { return };
            let Some(icond) = IntCond::from_word(cond_word) else { return };
            let (Some(a0), Some(b0)) = (resolve_const(raw_a), resolve_const(raw_b)) else {
                return;
            };
            let op_ty = Ty(eg.ty_of(a0));
            if !op_ty.is_scalar() || eg.ty_of(b0) != op_ty.0 {
                return;
            }
            let a = ctx_eq.rep_of(a0, eg);
            let b = ctx_eq.rep_of(b0, eg);
            let ca = ctx_eq.const_of(a, eg);
            let cb = ctx_eq.const_of(b, eg);
            let eff = if truth { icond } else { invert_int_cond(icond) };

            // Unwrap Rust `bool` (`i1` or `zext i8 (i1)`) comparisons against `0`/`1`.
            let unwrap_i1 = |cls: EClassId| -> Option<EClassId> {
                let r = eg.find_const(cls);
                if eg.ty_of(r) == Ty::I1.0 {
                    Some(r)
                } else if let ClassShape::Ext { inner, signed: false } = eg.shape_of(r) {
                    let ir = eg.find_const(inner);
                    (eg.ty_of(ir) == Ty::I1.0).then_some(ir)
                } else {
                    None
                }
            };

            match eff {
                IntCond::Eq => {
                    if let Some(kb) = cb
                        && (kb == 0 || kb == 1)
                        && let Some(inner) = unwrap_i1(a0)
                    {
                        assert_contextual_fact(
                            view,
                            eg,
                            inst_class,
                            inner,
                            kb == 1,
                            ctx_eq,
                            diseq,
                            depth.saturating_add(1),
                        );
                    } else if let Some(ka) = ca
                        && (ka == 0 || ka == 1)
                        && let Some(inner) = unwrap_i1(b0)
                    {
                        assert_contextual_fact(
                            view,
                            eg,
                            inst_class,
                            inner,
                            ka == 1,
                            ctx_eq,
                            diseq,
                            depth.saturating_add(1),
                        );
                    }
                    if let Some((displaced_rep, chosen_rep, merged_const)) =
                        ctx_eq.union(a, b, eg)
                    {
                        diseq.propagate_eq(displaced_rep, chosen_rep, merged_const);
                    }
                }
                IntCond::Ne => {
                    if let Some(kb) = cb
                        && (kb == 0 || kb == 1)
                        && let Some(inner) = unwrap_i1(a0)
                    {
                        assert_contextual_fact(
                            view,
                            eg,
                            inst_class,
                            inner,
                            kb == 0,
                            ctx_eq,
                            diseq,
                            depth.saturating_add(1),
                        );
                    } else if let Some(ka) = ca
                        && (ka == 0 || ka == 1)
                        && let Some(inner) = unwrap_i1(b0)
                    {
                        assert_contextual_fact(
                            view,
                            eg,
                            inst_class,
                            inner,
                            ka == 0,
                            ctx_eq,
                            diseq,
                            depth.saturating_add(1),
                        );
                    }
                    diseq.insert_neq(a, b, ca, cb);
                }
                // Every strict ordering `a < b` or `a > b` also implies `a != b`.
                IntCond::Ult | IntCond::Ugt | IntCond::Slt | IntCond::Sgt => {
                    diseq.insert_neq(a, b, ca, cb);
                }
                IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge => {}
            }
        }
        Op::Not => {
            if let Some(raw_inner) = view.data.get(ci).copied()
                && let Some(inner) = resolve_const(raw_inner)
            {
                assert_contextual_fact(
                    view,
                    eg,
                    inst_class,
                    inner,
                    !truth,
                    ctx_eq,
                    diseq,
                    depth.saturating_add(1),
                );
            }
        }
        Op::Xor => {
            if let Some(at) = view.data.get(ci).copied().map(u32_ix)
                && let Some((ra, rb)) = extra_pair(view, at)
                && let (Some(a0), Some(b0)) = (resolve_const(ra), resolve_const(rb))
            {
                let ca = ctx_eq.const_of(ctx_eq.rep_of(a0, eg), eg);
                let cb = ctx_eq.const_of(ctx_eq.rep_of(b0, eg), eg);
                if cb == Some(1) {
                    assert_contextual_fact(
                        view,
                        eg,
                        inst_class,
                        a0,
                        !truth,
                        ctx_eq,
                        diseq,
                        depth.saturating_add(1),
                    );
                } else if ca == Some(1) {
                    assert_contextual_fact(
                        view,
                        eg,
                        inst_class,
                        b0,
                        !truth,
                        ctx_eq,
                        diseq,
                        depth.saturating_add(1),
                    );
                }
            }
        }
        Op::And if truth => {
            if let Some(at) = view.data.get(ci).copied().map(u32_ix)
                && let Some((ra, rb)) = extra_pair(view, at)
            {
                if let Some(a0) = resolve_const(ra) {
                    assert_contextual_fact(
                        view,
                        eg,
                        inst_class,
                        a0,
                        true,
                        ctx_eq,
                        diseq,
                        depth.saturating_add(1),
                    );
                }
                if let Some(b0) = resolve_const(rb) {
                    assert_contextual_fact(
                        view,
                        eg,
                        inst_class,
                        b0,
                        true,
                        ctx_eq,
                        diseq,
                        depth.saturating_add(1),
                    );
                }
            }
        }
        Op::Or if !truth => {
            if let Some(at) = view.data.get(ci).copied().map(u32_ix)
                && let Some((ra, rb)) = extra_pair(view, at)
            {
                if let Some(a0) = resolve_const(ra) {
                    assert_contextual_fact(
                        view,
                        eg,
                        inst_class,
                        a0,
                        false,
                        ctx_eq,
                        diseq,
                        depth.saturating_add(1),
                    );
                }
                if let Some(b0) = resolve_const(rb) {
                    assert_contextual_fact(
                        view,
                        eg,
                        inst_class,
                        b0,
                        false,
                        ctx_eq,
                        diseq,
                        depth.saturating_add(1),
                    );
                }
            }
        }
        _ => {}
    }
}

/// Representative expression inside an e-class.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ENode {
    /// Original instruction from `view` (emitted with canonicalized operands and intersected flags).
    Orig(u32),
    /// Folded scalar integer constant `(ty, value masked to width)`.
    IntConst { ty: u16, val: u128 },
    /// Folded scalar float constant `(ty, bits)` (`f32`/`f64`).
    FloatConst { ty: u16, bits: u64 },
    /// Rewritten unary op (`Neg`, `Not`, `Fneg`, `Fabs`).
    Unary { op: Op, ty: u16, a: EClassId },
    /// Rewritten binary op (`Add`, `Sub`, `Mul`, `And`, `Or`, `Xor`, `Shl`, `Lshr`, `Ashr`).
    Binary { op: Op, ty: u16, a: EClassId, b: EClassId },
    /// Hardware FMA contracted from `fadd[contract](fmul(a, b), c)`.
    Fma { ty: u16, a: EClassId, b: EClassId, c: EClassId },
    /// Granlund–Montgomery magic 64-bit unsigned division / remainder (`is_rem`).
    MagicDiv64 { a: EClassId, divisor: u64, plan: MagicUdiv64, is_rem: bool },
}

/// Compact structural pattern tag on an e-class for O(1) inline reassociation and algebraic matching.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ClassShape {
    None,
    /// `base + c` modulo width (covers both `add(base, c)` and `sub(base, -c)`).
    AddConst { base: EClassId, c: u128 },
    /// `base * c` modulo width.
    MulConst { base: EClassId, c: u128 },
    /// `base & c`.
    AndConst { base: EClassId, c: u128 },
    /// `base | c`.
    OrConst { base: EClassId, c: u128 },
    /// `base ^ c`.
    XorConst { base: EClassId, c: u128 },
    /// `shl(base, k)` with `0 < k < width`.
    ShlConst { base: EClassId, k: u32 },
    /// `lshr(base, k)` with `0 < k < width`.
    LshrConst { base: EClassId, k: u32 },
    /// `neg(inner)`.
    Neg(EClassId),
    /// `not(inner)`.
    Not(EClassId),
    /// `fneg(inner)`.
    Fneg(EClassId),
    /// `fabs(inner)`.
    Fabs(EClassId),
    /// `zext(inner)` (`signed == false`) or `sext(inner)` (`signed == true`).
    Ext { inner: EClassId, signed: bool },
    /// `fmul(a, b)` for `Flags::CONTRACT` FMA fusion.
    Fmul { a: EClassId, b: EClassId },
    /// `expose(p)` or `ptr_addr(p)`.
    PtrToInt(EClassId),
    /// `from_exposed(x)`.
    IntToPtr(EClassId),
}

/// Flat acyclic e-graph with union-find e-classes and linked-list e-nodes per e-class.
struct AeGraph<'a> {
    uf_parent: Vec<u32, Alloc<'a>>,
    class_head: Vec<u32, Alloc<'a>>,
    class_ty: Vec<u16, Alloc<'a>>,
    class_owner: Vec<u32, Alloc<'a>>,
    class_const: Vec<Option<u128>, Alloc<'a>>,
    class_shape: Vec<ClassShape, Alloc<'a>>,
    best_node: Vec<ENode, Alloc<'a>>,
    best_cost: Vec<u32, Alloc<'a>>,
    enodes: Vec<ENode, Alloc<'a>>,
    enode_next: Vec<u32, Alloc<'a>>,
}

impl<'a> AeGraph<'a> {
    fn new(hint_insts: usize, alloc: Alloc<'a>) -> Self {
        let cap = hint_insts.saturating_mul(2).max(32);
        Self {
            uf_parent: Vec::with_capacity_in(cap, alloc),
            class_head: Vec::with_capacity_in(cap, alloc),
            class_ty: Vec::with_capacity_in(cap, alloc),
            class_owner: Vec::with_capacity_in(cap, alloc),
            class_const: Vec::with_capacity_in(cap, alloc),
            class_shape: Vec::with_capacity_in(cap, alloc),
            best_node: Vec::with_capacity_in(cap, alloc),
            best_cost: Vec::with_capacity_in(cap, alloc),
            enodes: Vec::with_capacity_in(cap.saturating_mul(2), alloc),
            enode_next: Vec::with_capacity_in(cap.saturating_mul(2), alloc),
        }
    }

    #[inline]
    fn find(&mut self, id: EClassId) -> EClassId {
        let mut cur = id.0;
        loop {
            let p = self.uf_parent.get(u32_ix(cur)).copied().unwrap_or(cur);
            if p == cur {
                break;
            }
            let gp = self.uf_parent.get(u32_ix(p)).copied().unwrap_or(p);
            if let Some(slot) = self.uf_parent.get_mut(u32_ix(cur)) {
                *slot = gp;
            }
            cur = gp;
        }
        EClassId(cur)
    }

    #[inline]
    fn find_const(&self, id: EClassId) -> EClassId {
        let mut cur = id.0;
        loop {
            let p = self.uf_parent.get(u32_ix(cur)).copied().unwrap_or(cur);
            if p == cur {
                return EClassId(cur);
            }
            cur = p;
        }
    }

    #[inline]
    fn make_class(&mut self, ty: u16, owner: u32, node: ENode) -> EClassId {
        let id = EClassId(usize_u32(self.uf_parent.len()));
        self.uf_parent.push(id.0);
        self.class_head.push(NONE);
        self.class_ty.push(ty);
        self.class_owner.push(owner);
        self.class_const.push(None);
        self.class_shape.push(ClassShape::None);
        self.best_node.push(node);
        self.best_cost.push(u32::MAX);
        self.add_enode(id, node);
        id
    }

    #[inline]
    fn make_synth_int_const(&mut self, ty: u16, val: u128) -> EClassId {
        let c = self.make_class(ty, NONE, ENode::IntConst { ty, val });
        if let Some(slot) = self.class_const.get_mut(c.idx()) {
            *slot = Some(val);
        }
        if let Some(bc) = self.best_cost.get_mut(c.idx()) {
            *bc = 1;
        }
        c
    }

    #[inline]
    fn add_enode(&mut self, class: EClassId, node: ENode) {
        let root = self.find(class);
        let head = self.class_head.get(root.idx()).copied().unwrap_or(NONE);
        let node_id = usize_u32(self.enodes.len());
        self.enodes.push(node);
        self.enode_next.push(head);
        if let Some(h) = self.class_head.get_mut(root.idx()) {
            *h = node_id;
        }
    }

    #[inline]
    fn set_const(&mut self, class: EClassId, val: u128) {
        let root = self.find(class);
        if let Some(slot) = self.class_const.get_mut(root.idx()) {
            *slot = Some(val);
        }
    }

    #[inline]
    fn set_shape(&mut self, class: EClassId, shape: ClassShape) {
        let root = self.find(class);
        if let Some(slot) = self.class_shape.get_mut(root.idx()) {
            *slot = shape;
        }
    }

    #[inline]
    fn const_of(&self, class: EClassId) -> Option<u128> {
        let root = self.find_const(class);
        self.class_const.get(root.idx()).copied().flatten()
    }

    #[inline]
    fn shape_of(&self, class: EClassId) -> ClassShape {
        let root = self.find_const(class);
        self.class_shape.get(root.idx()).copied().unwrap_or(ClassShape::None)
    }

    #[inline]
    fn ty_of(&self, class: EClassId) -> u16 {
        let root = self.find_const(class);
        self.class_ty.get(root.idx()).copied().unwrap_or(0)
    }

    /// Unions `child` into dominating root `dom_root` (preserving dominator-preorder ownership).
    #[inline]
    fn union_into(&mut self, dom_root: EClassId, child: EClassId) -> EClassId {
        let r_dom = self.find(dom_root);
        let r_ch = self.find(child);
        if r_dom == r_ch {
            return r_dom;
        }
        if let Some(slot) = self.uf_parent.get_mut(r_ch.idx()) {
            *slot = r_dom.0;
        }
        if self.class_const.get(r_dom.idx()).copied().flatten().is_none()
            && let Some(cv) = self.class_const.get(r_ch.idx()).copied().flatten()
            && let Some(slot) = self.class_const.get_mut(r_dom.idx())
        {
            *slot = Some(cv);
        }
        r_dom
    }

    /// Single-pass bottom-up cost-based extraction over the strictly acyclic e-graph.
    ///
    /// Returns the number of strength reductions chosen over higher-cost originals.
    fn extract_best(&mut self, view: &View<'_>, inst_class: &[u32]) -> u32 {
        let num_classes = self.uf_parent.len();
        let mut strength_chosen = 0u32;

        for ci in 0..num_classes {
            let cid = EClassId(usize_u32(ci));
            if self.uf_parent.get(ci).copied().unwrap_or(NONE) != cid.0 {
                continue;
            }
            let mut cur_cost = u32::MAX;
            let mut cur_best = self.best_node.get(ci).copied().unwrap_or(ENode::Orig(0));
            let mut node_idx = self.class_head.get(ci).copied().unwrap_or(NONE);

            while node_idx != NONE {
                let Some(&node) = self.enodes.get(u32_ix(node_idx)) else {
                    break;
                };
                let cost = self.node_cost(view, inst_class, node);
                // Prefer strictly lower cost; on tie, prefer `IntConst`/`FloatConst`, then `Orig`.
                let better = cost < cur_cost
                    || (cost == cur_cost
                        && matches!(node, ENode::IntConst { .. } | ENode::FloatConst { .. })
                        && !matches!(cur_best, ENode::IntConst { .. } | ENode::FloatConst { .. }));
                if better {
                    cur_cost = cost;
                    cur_best = node;
                }
                node_idx = self.enode_next.get(u32_ix(node_idx)).copied().unwrap_or(NONE);
            }

            if let Some(bn) = self.best_node.get_mut(ci) {
                *bn = cur_best;
            }
            if let Some(bc) = self.best_cost.get_mut(ci) {
                *bc = cur_cost;
            }

            // Count strength reductions actually selected over their original higher-cost op.
            let owner = self.class_owner.get(ci).copied().unwrap_or(NONE);
            if owner != NONE {
                let orig_op = view.op(u32_ix(owner));
                let is_sr = match (orig_op, cur_best) {
                    (Op::Mul, ENode::Binary { op: Op::Shl, .. } | ENode::Unary { op: Op::Neg, .. })
                    | (Op::Udiv, ENode::Binary { op: Op::Lshr, .. })
                    | (Op::Urem, ENode::Binary { op: Op::And, .. })
                    | (Op::Udiv | Op::Urem, ENode::MagicDiv64 { .. }) => true,
                    _ => false,
                };
                if is_sr {
                    strength_chosen = strength_chosen.saturating_add(1);
                }
            }
        }
        strength_chosen
    }

    #[inline]
    fn class_tree_cost(&self, c: EClassId) -> u32 {
        let r = self.find_const(c);
        let cost = self.best_cost.get(r.idx()).copied().unwrap_or(0);
        if cost == u32::MAX { 0 } else { cost }
    }

    /// Hardware-calibrated node cost for bottom-up extraction (AArch64/x86-64 cycle-weighted).
    fn node_cost(&self, view: &View<'_>, inst_class: &[u32], node: ENode) -> u32 {
        match node {
            ENode::IntConst { .. } | ENode::FloatConst { .. } => 1,
            ENode::Unary { op, a, .. } => {
                let c_a = self.class_tree_cost(a);
                let op_c = op_base_cost(op);
                op_c.saturating_add(c_a)
            }
            ENode::Binary { op, a, b, .. } => {
                let c_a = self.class_tree_cost(a);
                let c_b = self.class_tree_cost(b);
                let op_c = op_base_cost(op);
                op_c.saturating_add(c_a).saturating_add(c_b)
            }
            ENode::Fma { a, b, c, .. } => {
                5u32.saturating_add(self.class_tree_cost(a))
                    .saturating_add(self.class_tree_cost(b))
                    .saturating_add(self.class_tree_cost(c))
            }
            ENode::MagicDiv64 { a, plan, is_rem, .. } => {
                let base: u32 = match plan {
                    MagicUdiv64::CompareGe(_) => 3,
                    MagicUdiv64::MulShift { .. } => 7,
                    MagicUdiv64::MulAddShift { .. } => 10,
                };
                let extra: u32 = if is_rem { 4 } else { 0 };
                base.saturating_add(extra).saturating_add(self.class_tree_cost(a))
            }
            ENode::Orig(inst) => {
                let i = u32_ix(inst);
                let op = view.op(i);
                match op {
                    Op::Param | Op::Null | Op::Uninit | Op::SlotAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr => 0,
                    Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst => 1,
                    _ => {
                        let base = op_base_cost(op);
                        // Include direct pure operand tree cost so reassociated shallower trees
                        // (`x + (c1 + c2)` vs `(x + c1) + c2`) strictly win extraction!
                        let mut child_sum = 0u32;
                        match op.info().layout {
                            Layout::Data(Field::Value) => {
                                if let Some(&raw) = view.data.get(i)
                                    && let Some(&cc) = inst_class.get(u32_ix(raw))
                                    && cc != NONE
                                {
                                    child_sum = child_sum.saturating_add(self.class_tree_cost(EClassId(cc)));
                                }
                            }
                            Layout::Extra(fields) => {
                                if let Some(&at_raw) = view.data.get(i) {
                                    let mut at = u32_ix(at_raw);
                                    for &f in fields {
                                        match f {
                                            Field::Value => {
                                                if let Some(&raw) = view.extra.get(at)
                                                    && let Some(&cc) = inst_class.get(u32_ix(raw))
                                                    && cc != NONE
                                                {
                                                    child_sum = child_sum.saturating_add(
                                                        self.class_tree_cost(EClassId(cc)),
                                                    );
                                                }
                                                at += 1;
                                            }
                                            Field::IntCond | Field::FloatCond | Field::Imm | Field::Offset => {
                                                at += 1;
                                            }
                                            _ => break,
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                        base.saturating_add(child_sum)
                    }
                }
            }
        }
    }
}

#[inline]
const fn op_base_cost(op: Op) -> u32 {
    match op {
        Op::Param | Op::Null | Op::Uninit => 0,
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst => 1,
        Op::Add
        | Op::Sub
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
        | Op::Zext
        | Op::Sext
        | Op::Trunc
        | Op::Icmp
        | Op::Select
        | Op::PtrAdd
        | Op::PtrAddr
        | Op::Expose
        | Op::FromExposed
        | Op::PtrWithAddr
        | Op::Fneg
        | Op::Fabs => 2,
        Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => 3,
        Op::Fadd | Op::Fsub | Op::Fmul | Op::Fcmp => 4,
        Op::Fma => 5,
        Op::Mul | Op::Umulhi | Op::Smulhi => 6,
        Op::Fdiv | Op::Sqrt => 14,
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => 20,
        _ => 4,
    }
}

#[inline]
fn extra_pair(view: &View<'_>, at: usize) -> Option<(u32, u32)> {
    let a = *view.extra.get(at)?;
    let b = *view.extra.get(at.checked_add(1)?)?;
    Some((a, b))
}

#[inline]
fn extra_triple(view: &View<'_>, at: usize) -> Option<(u32, u32, u32)> {
    let a = *view.extra.get(at)?;
    let b = *view.extra.get(at.checked_add(1)?)?;
    let c = *view.extra.get(at.checked_add(2)?)?;
    Some((a, b, c))
}

fn is_pure_non_sret_call(view: &View<'_>, inst: usize) -> bool {
    if view.op(inst) != Op::Call {
        return false;
    }
    let flags = Flags(view.flags.get(inst).copied().unwrap_or(0));
    if !flags.contains(Flags::PURE) {
        return false;
    }
    let Some(&at_raw) = view.data.get(inst) else {
        return false;
    };
    let at = u32_ix(at_raw);
    let Some(&sig_raw) = view.extra.get(at + 1) else {
        return false;
    };
    let Some(sig) = view.sigs.get(u32_ix(sig_raw)) else {
        return false;
    };
    let p_start = u32_ix(sig.first);
    let p_len = usize::from(sig.params);
    let Some(params) = view.sig_params.get(p_start..p_start + p_len) else {
        return false;
    };
    for p in params {
        if p.facts != NONE {
            return false;
        }
    }
    true
}

fn is_value_only_pure_call(view: &View<'_>, inst: usize) -> bool {
    if !is_pure_non_sret_call(view, inst) {
        return false;
    }
    let Some(&at_raw) = view.data.get(inst) else {
        return false;
    };
    let at = u32_ix(at_raw);
    let Some(&argc) = view.extra.get(at + 2) else {
        return false;
    };
    let argc = u32_ix(argc);
    let Some(args) = view.extra.get(at + 3..at + 3 + argc) else {
        return false;
    };
    for &arg in args {
        let Some(&ty_raw) = view.tys.get(u32_ix(arg)) else {
            return false;
        };
        let ty = Ty(ty_raw);
        if !ty.is_scalar() || ty.is_ptr() {
            return false;
        }
    }
    true
}

fn same_pure_call(view: &View<'_>, eg: &AeGraph<'_>, inst_class: &[u32], a: usize, b: usize) -> bool {
    if view.tys.get(a) != view.tys.get(b) {
        return false;
    }
    let (Some(&at_a), Some(&at_b)) = (view.data.get(a), view.data.get(b)) else {
        return false;
    };
    let (ia, ib) = (u32_ix(at_a), u32_ix(at_b));
    let (Some(&ref_a), Some(&sig_a), Some(&argc_a)) =
        (view.extra.get(ia), view.extra.get(ia + 1), view.extra.get(ia + 2))
    else {
        return false;
    };
    let (Some(&ref_b), Some(&sig_b), Some(&argc_b)) =
        (view.extra.get(ib), view.extra.get(ib + 1), view.extra.get(ib + 2))
    else {
        return false;
    };
    if ref_a != ref_b || sig_a != sig_b || argc_a != argc_b {
        return false;
    }
    let argc = u32_ix(argc_a);
    let (Some(args_a), Some(args_b)) =
        (view.extra.get(ia + 3..ia + 3 + argc), view.extra.get(ib + 3..ib + 3 + argc))
    else {
        return false;
    };
    for (&va, &vb) in args_a.iter().zip(args_b.iter()) {
        let ca = inst_class.get(u32_ix(va)).copied().unwrap_or(NONE);
        let cb = inst_class.get(u32_ix(vb)).copied().unwrap_or(NONE);
        if ca == NONE || cb == NONE || eg.find_const(EClassId(ca)) != eg.find_const(EClassId(cb)) {
            return false;
        }
    }
    true
}

/// Exact iterated-dominance-frontier check for safe cross-block memory forwarding.
///
/// Block `b` may inherit `idom(b)`'s `mem_known` facts iff NO block that may write memory can
/// reach `b` via a path bypassing `idom(b)` (i.e. `b` is not in the iterated dominance frontier
/// of any memory-writing block).
fn compute_can_inherit_idom_mem<'a>(
    view: &View<'_>,
    dom: &CfgAnalysis<Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Vec<bool, Alloc<'a>> {
    let blocks = view.blocks();
    let mut writes_mem = Vec::from_elem_in(false, blocks, alloc);
    for b in 0..blocks {
        if !dom.is_reachable(usize_u32(b)) {
            continue;
        }
        for inst in view.block(Block(usize_u32(b))) {
            let op = view.op(inst);
            let flags = Flags(view.flags.get(inst).copied().unwrap_or(0));
            let is_writer = match op {
                Op::Call if is_pure_non_sret_call(view, inst) => false,
                Op::Load => flags.contains(Flags::VOLATILE),
                Op::Store
                | Op::Call
                | Op::CallIndirect
                | Op::Invoke
                | Op::InvokeIndirect
                | Op::Memcpy
                | Op::Memmove
                | Op::Memset
                | Op::MaskedStore
                | Op::Scatter
                | Op::AtomicLoad
                | Op::AtomicStore
                | Op::AtomicRmw
                | Op::Cmpxchg
                | Op::Fence
                | Op::Asm
                | Op::AsmBr
                | Op::TargetIntrinsic
                | Op::SlotLive
                | Op::SlotDead => true,
                _ => false,
            };
            if is_writer {
                if let Some(slot) = writes_mem.get_mut(b) {
                    *slot = true;
                }
                break;
            }
        }
    }

    let mut in_idf = Vec::from_elem_in(false, blocks, alloc);
    let mut work: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(blocks, alloc);
    for b in 0..blocks {
        if writes_mem.get(b).copied().unwrap_or(false) {
            work.push(usize_u32(b));
        }
    }
    let mut visited = Vec::from_elem_in(false, blocks, alloc);
    let mut dfs_stack: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(blocks, alloc);
    while let Some(w) = work.pop() {
        visited.fill(false);
        dfs_stack.clear();
        dfs_stack.push(w);
        if let Some(slot) = visited.get_mut(u32_ix(w)) {
            *slot = true;
        }
        while let Some(u) = dfs_stack.pop() {
            for &succ in dom.succs(u) {
                let si = u32_ix(succ);
                if dom.idom(succ) != w && !in_idf.get(si).copied().unwrap_or(true) {
                    if let Some(slot) = in_idf.get_mut(si) {
                        *slot = true;
                    }
                    work.push(succ);
                }
            }
            for &child in dom.dom_children(u) {
                let ci = u32_ix(child);
                if !visited.get(ci).copied().unwrap_or(true) {
                    if let Some(slot) = visited.get_mut(ci) {
                        *slot = true;
                    }
                    dfs_stack.push(child);
                }
            }
        }
    }

    let mut can_inherit = Vec::from_elem_in(false, blocks, alloc);
    for b in 1..blocks {
        let b_u32 = usize_u32(b);
        if dom.is_reachable(b_u32)
            && dom.idom(b_u32) != NONE
            && !dom.preds(b_u32).is_empty()
            && !in_idf.get(b).copied().unwrap_or(true)
            && let Some(slot) = can_inherit.get_mut(b)
        {
            *slot = true;
        }
    }
    can_inherit
}

/// Runs the single-pass Cranelift-style Acyclic E-Graph optimizer on `view`.
pub fn aegraph_optimize<'a>(
    view: View<'_>,
    opts: AegraphOpts,
    alloc: Alloc<'a>,
) -> Result<AegraphOutput<'a>, SimplifyError> {
    if view.blocks() == 0 {
        return Err(SimplifyError::Refused { inst: 0, what: "a function with no blocks" });
    }
    let blocks = view.blocks();
    let len = view.len();
    let ptr_bits = view.head.ptr_bits;

    let dom = CfgAnalysis::build(&view, alloc);
    let loops = dom.loops(alloc);
    let mut natural_loops = 0u32;
    for b in 0..blocks {
        if loops.is_header(usize_u32(b)) {
            natural_loops = natural_loops.saturating_add(1);
        }
    }

    let mut stats = AegraphStats {
        insts_before: usize_u32(len),
        natural_loops,
        ..AegraphStats::default()
    };

    let mut eg = AeGraph::new(len, alloc);
    let mut gvn = ScopedGvn::new(len, alloc);
    // Dominator-scoped contextual equivalence/constant overlay (`ScopedCtxEq`) and POPL '25 native
    // disequality graph (`DiseqTable`), rolled back cleanly on dominator-tree scope exit.
    let mut ctx_eq = ScopedCtxEq::new(len, alloc);
    let mut diseq = DiseqTable::new(len, alloc);
    // Contextually-known constant condition/scrutinee recorded at `Op::Br`/`Op::Switch` sites.
    let mut term_const: Vec<Option<u128>, Alloc<'a>> = Vec::from_elem_in(None, len, alloc);
    // Maps each original LIR instruction index -> its canonical e-class id (or `NONE` if unreachable).
    let mut inst_class: Vec<u32, Alloc<'a>> = Vec::from_elem_in(NONE, len, alloc);
    // Intersected flags for deduplicated original instructions.
    let mut flags_and: Vec<u8, Alloc<'a>> = Vec::from_elem_in(u8::MAX, len, alloc);
    // Whether an original instruction is forced-kept (e.g. non-forwarded load or trapping div/rem).
    let mut inst_kept: Vec<bool, Alloc<'a>> = Vec::from_elem_in(true, len, alloc);
    // Whether an original `Udiv`/`Sdiv`/`Urem`/`Srem` was proven trap-free.
    let mut trap_free: Vec<bool, Alloc<'a>> = Vec::from_elem_in(false, len, alloc);

    // Dominator-scoped memory forwarding state: `(ptr_cls, off, ty, align, range, val_cls)`.
    let mut mem_known: Vec<(u32, i32, u16, u8, u32, u32), Alloc<'a>> = Vec::new_in(alloc);
    let mut mem_saved: Vec<(u32, i32, u16, u8, u32, u32), Alloc<'a>> = Vec::new_in(alloc);
    let can_inherit_idom_mem = compute_can_inherit_idom_mem(&view, &dom, alloc);

    // Dominator-scoped verified `Flags::PURE` value-only `Op::Call` stack.
    let mut pure_calls: Vec<u32, Alloc<'a>> = Vec::new_in(alloc);

    // Phase 1: Single linear dominator-tree preorder DFS with scoped GVN + contextual eq/diseq + inline rewrites.
    enum Frame {
        Enter(u32),
        Exit {
            gvn_mark: usize,
            mem_mark: usize,
            pure_mark: usize,
            eq_mark: usize,
            diseq_mark: DiseqMark,
        },
    }
    let mut dfs: Vec<Frame, Alloc<'a>> = Vec::with_capacity_in(blocks.saturating_mul(2), alloc);
    if dom.is_reachable(0) {
        dfs.push(Frame::Enter(0));
    }

    while let Some(frame) = dfs.pop() {
        match frame {
            Frame::Exit { gvn_mark, mem_mark, pure_mark, eq_mark, diseq_mark } => {
                gvn.rollback(gvn_mark);
                pure_calls.truncate(pure_mark);
                ctx_eq.rollback(eq_mark);
                diseq.rollback(diseq_mark);
                mem_known.clear();
                if let Some(saved) = mem_saved.get(mem_mark..) {
                    mem_known.extend_from_slice(saved);
                }
                mem_saved.truncate(mem_mark);
            }
            Frame::Enter(b) => {
                let gvn_mark = gvn.mark();
                let mem_mark = mem_saved.len();
                let pure_mark = pure_calls.len();
                let eq_mark = ctx_eq.mark();
                let diseq_mark = diseq.mark();
                mem_saved.extend_from_slice(&mem_known);
                dfs.push(Frame::Exit { gvn_mark, mem_mark, pure_mark, eq_mark, diseq_mark });
                for &child in dom.dom_children(b).iter().rev() {
                    dfs.push(Frame::Enter(child));
                }

                // Enter dominating `Op::Br` edge predicate (`a == b` on true edge, `a != b` on
                // false edge) into `ScopedCtxEq` + `DiseqTable` for `b`'s dominator subtree.
                if b != 0 {
                    let idom_b = dom.idom(b);
                    if idom_b != NONE
                        && idom_b != b
                        && let Some((br_cond, branch_truth)) =
                            dominating_br_edge_fact(&view, &dom, idom_b, b)
                        && let Some(cond_cid) = inst_class.get(u32_ix(br_cond)).copied()
                        && cond_cid != NONE
                    {
                        assert_contextual_fact(
                            &view,
                            &eg,
                            &inst_class,
                            EClassId(cond_cid),
                            branch_truth,
                            &mut ctx_eq,
                            &mut diseq,
                            0,
                        );
                    }
                }

                if !can_inherit_idom_mem.get(u32_ix(b)).copied().unwrap_or(false) {
                    mem_known.clear();
                }

                let range = view.block(Block(b));
                for inst in range {
                    let inst_u32 = usize_u32(inst);
                    let op = view.op(inst);
                    let flags = Flags(view.flags.get(inst).copied().unwrap_or(0));
                    let ty = Ty(view.tys.get(inst).copied().unwrap_or(0));

                    // Helper to resolve an operand instruction to its current canonical e-class.
                    let resolve = |eg: &mut AeGraph<'a>, inst_class: &[u32], raw: u32| -> Option<EClassId> {
                        let cid = inst_class.get(u32_ix(raw)).copied().unwrap_or(NONE);
                        if cid == NONE { None } else { Some(eg.find(EClassId(cid))) }
                    };

                    // Memory operations & pure calls: update dominator-scoped memory state.
                    match op {
                        Op::Load if !flags.contains(Flags::VOLATILE) => {
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            if let Some(&at_raw) = view.data.get(inst)
                                && let Some((raw_ptr, raw_off)) = extra_pair(&view, u32_ix(at_raw))
                                && let Some(ptr_cls) = resolve(&mut eg, &inst_class, raw_ptr)
                            {
                                let off = raw_off.cast_signed();
                                let mem_attrs = view.mem_attrs(inst);
                                let align = mem_attrs.map_or(0, |m| m.align);
                                let range_id = mem_attrs.map_or(0, |m| m.range);
                                if let Some(&(_, _, _, prev_align, _, prev_val_cls)) = mem_known.iter().find(
                                    |&&(p, o, t, _, prev_range, _)| {
                                        p == ptr_cls.0
                                            && o == off
                                            && t == ty.0
                                            && (prev_range == 0 || prev_range == range_id)
                                    },
                                ) {
                                    let prev_root = eg.find(EClassId(prev_val_cls));
                                    eg.union_into(prev_root, c);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    if align <= prev_align
                                        && let Some(k) = inst_kept.get_mut(inst)
                                    {
                                        *k = false;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                } else if mem_known.len() < 32 {
                                    mem_known.push((ptr_cls.0, off, ty.0, align, range_id, c.0));
                                }
                            }
                            continue;
                        }
                        Op::Store if !flags.contains(Flags::VOLATILE) => {
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            mem_known.clear();
                            if let Some(&at_raw) = view.data.get(inst)
                                && let Some((raw_val, raw_ptr, raw_off)) = extra_triple(&view, u32_ix(at_raw))
                                && let (Some(val_cls), Some(ptr_cls)) = (
                                    resolve(&mut eg, &inst_class, raw_val),
                                    resolve(&mut eg, &inst_class, raw_ptr),
                                )
                                && let Some(&val_ty) = view.tys.get(u32_ix(raw_val))
                            {
                                let off = raw_off.cast_signed();
                                let align = view.mem_attrs(inst).map_or(0, |m| m.align);
                                mem_known.push((ptr_cls.0, off, val_ty, align, 0, val_cls.0));
                            }
                            continue;
                        }
                        Op::Call if is_pure_non_sret_call(&view, inst) => {
                            // Verified pure calls never clobber `mem_known`.
                            if is_value_only_pure_call(&view, inst)
                                && let Some(&prev_inst) = pure_calls
                                    .iter()
                                    .find(|&&p| same_pure_call(&view, &eg, &inst_class, u32_ix(p), inst))
                                && let Some(prev_cls) = resolve(&mut eg, &inst_class, prev_inst)
                            {
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_cls.0;
                                }
                                if let Some(k) = inst_kept.get_mut(inst) {
                                    *k = false;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            if is_value_only_pure_call(&view, inst) {
                                pure_calls.push(inst_u32);
                            }
                            continue;
                        }
                        Op::Load
                        | Op::Store
                        | Op::Call
                        | Op::CallIndirect
                        | Op::Invoke
                        | Op::InvokeIndirect
                        | Op::Memcpy
                        | Op::Memmove
                        | Op::Memset
                        | Op::MaskedStore
                        | Op::Scatter
                        | Op::AtomicLoad
                        | Op::AtomicStore
                        | Op::AtomicRmw
                        | Op::Cmpxchg
                        | Op::Fence
                        | Op::Asm
                        | Op::AsmBr
                        | Op::TargetIntrinsic
                        | Op::SlotLive
                        | Op::SlotDead => {
                            mem_known.clear();
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            continue;
                        }
                        _ => {}
                    }

                    // Record dominator-scoped contextual assumptions (`Op::Assume`) immediately
                    // into `ScopedCtxEq` + `DiseqTable` for subsequent ops in `b` and `b`'s subtree.
                    if op == Op::Assume {
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        if let Some(cond_raw) = view.data.get(inst).copied()
                            && let Some(cond_cls) = resolve(&mut eg, &inst_class, cond_raw)
                        {
                            assert_contextual_fact(
                                &view,
                                &eg,
                                &inst_class,
                                cond_cls,
                                true,
                                &mut ctx_eq,
                                &mut diseq,
                                0,
                            );
                        }
                        continue;
                    }
                    // Record contextually-known constant `Op::Br` / `Op::Switch` conditions so
                    // Phase 3 folds them to `Op::Jump` even when the condition is only constant
                    // inside the active dominator scope (from `Op::Assume` or a dominating branch).
                    if op == Op::Br {
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        if let Some(&at_raw) = view.data.get(inst)
                            && let Some(&cond_raw) = view.extra.get(u32_ix(at_raw))
                            && let Some(cond_cls) = resolve(&mut eg, &inst_class, cond_raw)
                            && let Some(cv) = ctx_eq.const_of(cond_cls, &eg)
                            && let Some(slot) = term_const.get_mut(inst)
                        {
                            *slot = Some(cv);
                        }
                        continue;
                    }
                    if op == Op::Switch {
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        if let Some(&at_raw) = view.data.get(inst)
                            && let Some(&scrut_raw) = view.extra.get(u32_ix(at_raw))
                            && let Some(scrut_cls) = resolve(&mut eg, &inst_class, scrut_raw)
                            && let Some(sv) = ctx_eq.const_of(scrut_cls, &eg)
                            && let Some(slot) = term_const.get_mut(inst)
                        {
                            *slot = Some(sv);
                        }
                        continue;
                    }
                    // Deduplicate `Op::Null` and `Op::SlotAddr` so pointer `Icmp` / `DiseqTable`
                    // sees canonical allocation e-classes in O(1).
                    if op == Op::Null && ty == Ty::PTR {
                        let key = GvnKey {
                            op: Op::Null.to_byte(),
                            cond: 0,
                            ty: ty.0,
                            a: 0,
                            b: 0,
                            c: 0,
                        };
                        if let Some(prev) = gvn.lookup(key) {
                            let prev_root = eg.find(prev);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = prev_root.0;
                            }
                            stats.cse_hits = stats.cse_hits.saturating_add(1);
                            continue;
                        }
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                        let _ = gvn.get_or_insert(key, c);
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        continue;
                    }
                    if op == Op::SlotAddr
                        && ty == Ty::PTR
                        && let Some(&slot_id) = view.data.get(inst)
                    {
                        let key = GvnKey {
                            op: Op::SlotAddr.to_byte(),
                            cond: 0,
                            ty: ty.0,
                            a: slot_id,
                            b: 0,
                            c: 0,
                        };
                        if let Some(prev) = gvn.lookup(key) {
                            let prev_root = eg.find(prev);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = prev_root.0;
                            }
                            stats.cse_hits = stats.cse_hits.saturating_add(1);
                            continue;
                        }
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                        let _ = gvn.get_or_insert(key, c);
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        continue;
                    }

                    // Constants: record exact bit value and deduplicate in scoped GVN.
                    if op == Op::Iconst {
                        if let Some((bits, _)) = scalar_int_bits(ty, ptr_bits) {
                            let val = iconst_decode(view.data.get(inst).copied().unwrap_or(0), bits);
                            if val <= u128::from(u64::MAX) {
                                let key = GvnKey {
                                    op: Op::Iconst.to_byte(),
                                    cond: 0,
                                    ty: ty.0,
                                    a: low_u32(val),
                                    b: low_u32(val >> 32),
                                    c: 0,
                                };
                                if let Some(prev) = gvn.lookup(key) {
                                    let prev_root = eg.find(prev);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                eg.set_const(c, val);
                                let _ = gvn.get_or_insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            eg.set_const(c, val);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            continue;
                        }
                    }
                    if op == Op::IconstWide {
                        if let Some((bits, _)) = scalar_int_bits(ty, ptr_bits)
                            && let Some(&at_raw) = view.data.get(inst)
                        {
                            let at = u32_ix(at_raw);
                            let nw = u32_ix(ty.const_words());
                            if let Some(words) = view.extra.get(at..at + nw) {
                                let val = wide_decode(words, bits);
                                if val <= u128::from(u64::MAX) {
                                    let key = GvnKey {
                                        op: Op::Iconst.to_byte(),
                                        cond: 0,
                                        ty: ty.0,
                                        a: low_u32(val),
                                        b: low_u32(val >> 32),
                                        c: 0,
                                    };
                                    if let Some(prev) = gvn.lookup(key) {
                                        let prev_root = eg.find(prev);
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = prev_root.0;
                                        }
                                        stats.cse_hits = stats.cse_hits.saturating_add(1);
                                        continue;
                                    }
                                    let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                    eg.set_const(c, val);
                                    let _ = gvn.get_or_insert(key, c);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                eg.set_const(c, val);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                        }
                    }
                    if op == Op::Fconst && ty.is_scalar() && ty.is_float() {
                        let bits = view.data.get(inst).copied().unwrap_or(0);
                        let key = GvnKey { op: Op::Fconst.to_byte(), cond: 0, ty: ty.0, a: bits, b: 0, c: 0 };
                        if let Some(prev) = gvn.lookup(key) {
                            let prev_root = eg.find(prev);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = prev_root.0;
                            }
                            stats.cse_hits = stats.cse_hits.saturating_add(1);
                            continue;
                        }
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                        eg.set_const(c, u128::from(bits));
                        let _ = gvn.get_or_insert(key, c);
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        continue;
                    }
                    if op == Op::FconstWide && ty.is_scalar() && ty.is_float() && ty.const_words() == 2 {
                        if let Some(&at_raw) = view.data.get(inst)
                            && let Some((lo, hi)) = extra_pair(&view, u32_ix(at_raw))
                        {
                            let key = GvnKey { op: Op::FconstWide.to_byte(), cond: 0, ty: ty.0, a: lo, b: hi, c: 0 };
                            if let Some(prev) = gvn.lookup(key) {
                                let prev_root = eg.find(prev);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_root.0;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            eg.set_const(c, u128::from(lo) | (u128::from(hi) << 32));
                            let _ = gvn.get_or_insert(key, c);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            continue;
                        }
                    }

                    // Hardware FMA contraction: `fadd[contract](fmul(a, b), c)` -> `fma(a, b, c)`.
                    if opts.hardware_fma
                        && op == Op::Fadd
                        && ty.is_scalar()
                        && ty.is_float()
                        && flags.contains(Flags::CONTRACT)
                        && let Some(&at_raw) = view.data.get(inst)
                        && let Some((ra, rb)) = extra_pair(&view, u32_ix(at_raw))
                        && let (Some(a), Some(b)) = (resolve(&mut eg, &inst_class, ra), resolve(&mut eg, &inst_class, rb))
                    {
                        let fma_ops = match (eg.shape_of(a), eg.shape_of(b)) {
                            (ClassShape::Fmul { a: ma, b: mb }, _) => Some((ma, mb, b)),
                            (_, ClassShape::Fmul { a: ma, b: mb }) => Some((ma, mb, a)),
                            _ => None,
                        };
                        if let Some((fa, fb, fc)) = fma_ops {
                            let (ka, kb) = if fa.0 > fb.0 { (fb, fa) } else { (fa, fb) };
                            let key = GvnKey { op: 0xFE, cond: flags.0, ty: ty.0, a: ka.0, b: kb.0, c: fc.0 };
                            if let Some(prev) = gvn.lookup(key) {
                                let prev_root = eg.find(prev);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_root.0;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            eg.add_enode(c, ENode::Fma { ty: ty.0, a: fa, b: fb, c: fc });
                            let _ = gvn.get_or_insert(key, c);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            stats.rewrites = stats.rewrites.saturating_add(1);
                            continue;
                        }
                    }

                    // Never rewrite or GVN instructions with meaning flags (volatile/atomic/fence).
                    if op.info().flags.meanings_only(flags).0 != 0 {
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        continue;
                    }

                    // Pure SSA expression insertion + inline rewrite rules + scoped hash-consing GVN.
                    match op {
                        Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => {
                            let Some((bits, _)) = scalar_int_bits(ty, ptr_bits) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let Some(a_raw) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let a = ctx_eq.rep_of(a_raw, &eg);

                            // 1. Constant fold unary integer op (including contextually known constants).
                            if let Some(ca) = ctx_eq.const_of(a, &eg)
                                && let Some(res) = eval_int_unary(op, ca, bits)
                            {
                                let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, res, &mut stats);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }

                            // 2. Double-neg / double-not involution: `neg(neg(x)) -> x`, `not(not(x)) -> x`.
                            if (op == Op::Neg && matches!(eg.shape_of(a), ClassShape::Neg(_)))
                                || (op == Op::Not && matches!(eg.shape_of(a), ClassShape::Not(_)))
                            {
                                let inner = match eg.shape_of(a) {
                                    ClassShape::Neg(x) | ClassShape::Not(x) => {
                                        let r = eg.find(x);
                                        ctx_eq.rep_of(r, &eg)
                                    }
                                    _ => a,
                                };
                                if let Some(cv) = ctx_eq.const_of(inner, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv, &mut stats);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                } else if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = inner.0;
                                }
                                stats.rewrites = stats.rewrites.saturating_add(1);
                                continue;
                            }

                            // 3. Scoped GVN lookup/insert.
                            let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: a.0, b: 0, c: 0 };
                            if let Some(prev) = gvn.lookup(key) {
                                let prev_root = eg.find(prev);
                                if let Some(cv) = ctx_eq.const_of(prev_root, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv, &mut stats);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_root.0;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if op == Op::Neg {
                                eg.set_shape(c, ClassShape::Neg(a));
                            } else if op == Op::Not {
                                eg.set_shape(c, ClassShape::Not(a));
                            }
                            let _ = gvn.get_or_insert(key, c);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::Add
                        | Op::Sub
                        | Op::Mul
                        | Op::And
                        | Op::Or
                        | Op::Xor
                        | Op::Shl
                        | Op::Lshr
                        | Op::Ashr
                        | Op::Rotl
                        | Op::Rotr
                        | Op::Udiv
                        | Op::Urem
                        | Op::Sdiv
                        | Op::Srem
                        | Op::Umin
                        | Op::Umax
                        | Op::Smin
                        | Op::Smax
                        | Op::UaddSat
                        | Op::SaddSat
                        | Op::UsubSat
                        | Op::SsubSat => {
                            let Some((bits, mask)) = scalar_int_bits(ty, ptr_bits) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let Some(&at_raw) = view.data.get(inst) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let Some((ra, rb)) = extra_pair(&view, u32_ix(at_raw)) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let (Some(a_raw), Some(b_raw)) =
                                (resolve(&mut eg, &inst_class, ra), resolve(&mut eg, &inst_class, rb))
                            else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let a = ctx_eq.rep_of(a_raw, &eg);
                            let b = ctx_eq.rep_of(b_raw, &eg);
                            let ca = ctx_eq.const_of(a, &eg);
                            let cb = ctx_eq.const_of(b, &eg);
                            let safe_div = is_trap_free_div_rem(op, cb, mask);
                            if safe_div && matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) {
                                if let Some(slot) = trap_free.get_mut(inst) {
                                    *slot = true;
                                }
                            }

                            // 1. Exact constant folding (never drops trapping div/rem).
                            if let (Some(va), Some(vb)) = (ca, cb)
                                && safe_div
                                && let Some(res) = eval_int_binary(op, va, vb, bits)
                            {
                                let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, res, &mut stats);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }

                            // 2. Inline algebraic identity & absorbing rules.
                            let mut folded_cls: Option<EClassId> = None;
                            let mut folded_const: Option<u128> = None;
                            match op {
                                Op::Add => {
                                    if cb == Some(0) {
                                        folded_cls = Some(a);
                                    } else if ca == Some(0) {
                                        folded_cls = Some(b);
                                    } else if matches!(eg.shape_of(b), ClassShape::Neg(x) if ctx_eq.rep_of(x, &eg) == a)
                                        || matches!(eg.shape_of(a), ClassShape::Neg(x) if ctx_eq.rep_of(x, &eg) == b)
                                    {
                                        folded_const = Some(0);
                                    }
                                }
                                Op::Sub => {
                                    if cb == Some(0) {
                                        folded_cls = Some(a);
                                    } else if a == b {
                                        folded_const = Some(0);
                                    } else if ca == Some(0)
                                        && let ClassShape::Neg(inner) = eg.shape_of(b)
                                    {
                                        let r = eg.find(inner);
                                        folded_cls = Some(ctx_eq.rep_of(r, &eg));
                                    }
                                }
                                Op::Mul => {
                                    if ca == Some(0) || cb == Some(0) {
                                        folded_const = Some(0);
                                    } else if cb == Some(1) {
                                        folded_cls = Some(a);
                                    } else if ca == Some(1) {
                                        folded_cls = Some(b);
                                    }
                                }
                                Op::And => {
                                    if ca == Some(0) || cb == Some(0) {
                                        folded_const = Some(0);
                                    } else if a == b || cb == Some(mask) {
                                        folded_cls = Some(a);
                                    } else if ca == Some(mask) {
                                        folded_cls = Some(b);
                                    } else if matches!(eg.shape_of(b), ClassShape::Not(x) if ctx_eq.rep_of(x, &eg) == a)
                                        || matches!(eg.shape_of(a), ClassShape::Not(x) if ctx_eq.rep_of(x, &eg) == b)
                                    {
                                        folded_const = Some(0);
                                    }
                                }
                                Op::Or => {
                                    if ca == Some(mask) || cb == Some(mask) {
                                        folded_const = Some(mask);
                                    } else if a == b || cb == Some(0) {
                                        folded_cls = Some(a);
                                    } else if ca == Some(0) {
                                        folded_cls = Some(b);
                                    } else if matches!(eg.shape_of(b), ClassShape::Not(x) if ctx_eq.rep_of(x, &eg) == a)
                                        || matches!(eg.shape_of(a), ClassShape::Not(x) if ctx_eq.rep_of(x, &eg) == b)
                                    {
                                        folded_const = Some(mask);
                                    }
                                }
                                Op::Xor => {
                                    if a == b {
                                        folded_const = Some(0);
                                    } else if cb == Some(0) {
                                        folded_cls = Some(a);
                                    } else if ca == Some(0) {
                                        folded_cls = Some(b);
                                    } else if matches!(eg.shape_of(b), ClassShape::Not(x) if ctx_eq.rep_of(x, &eg) == a)
                                        || matches!(eg.shape_of(a), ClassShape::Not(x) if ctx_eq.rep_of(x, &eg) == b)
                                    {
                                        folded_const = Some(mask);
                                    }
                                }
                                Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr => {
                                    if let Some(sh) = cb
                                        && (sh % u128::from(bits)) == 0
                                    {
                                        folded_cls = Some(a);
                                    }
                                }
                                Op::Udiv => {
                                    if cb == Some(1) {
                                        folded_cls = Some(a);
                                    }
                                }
                                Op::Urem => {
                                    if cb == Some(1) {
                                        folded_const = Some(0);
                                    }
                                }
                                Op::Sdiv => {
                                    if cb == Some(1) && mask != 1 {
                                        folded_cls = Some(a);
                                    }
                                }
                                Op::Srem => {
                                    if cb == Some(1) && mask != 1 {
                                        folded_const = Some(0);
                                    }
                                }
                                Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                                    if a == b {
                                        folded_cls = Some(a);
                                    }
                                }
                                _ => {}
                            }

                            if let Some(target) = folded_cls {
                                if let Some(cv) = ctx_eq.const_of(target, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv, &mut stats);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                } else if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = target.0;
                                }
                                if safe_div && matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) {
                                    if let Some(k) = inst_kept.get_mut(inst) {
                                        *k = false;
                                    }
                                }
                                stats.rewrites = stats.rewrites.saturating_add(1);
                                continue;
                            }
                            if let Some(cval) = folded_const {
                                let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cval, &mut stats);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                if safe_div && matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) {
                                    if let Some(k) = inst_kept.get_mut(inst) {
                                        *k = false;
                                    }
                                }
                                stats.rewrites = stats.rewrites.saturating_add(1);
                                continue;
                            }

                            // 3. Inline associative constant reassociation:
                            //    `(x + c1) + c2 -> x + (c1 + c2)`, `(x + c1) - c2 -> x + (c1 - c2)`,
                            //    `(x * c1) * c2 -> x * (c1 * c2)`, `(x & c1) & c2`, `(x | c1) | c2`,
                            //    `(x ^ c1) ^ c2`, and shift chaining `shl(shl(x, k1), k2)`.
                            if let Some(reassoc_cls) = try_inline_reassoc(
                                &mut eg,
                                &mut gvn,
                                op,
                                ty.0,
                                bits,
                                mask,
                                inst_u32,
                                a,
                                b,
                                ca,
                                cb,
                                &mut stats,
                            ) {
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = reassoc_cls.0;
                                }
                                continue;
                            }

                            // Potentially trapping div/rem with non-constant/unsafe divisor: keep pinned, skip GVN.
                            if matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) && !safe_div {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }

                            // 4. Scoped hash-consing GVN lookup (commutative ops canonicalized by e-class id).
                            let (ka, kb) = if is_commutative(op) && a.0 > b.0 { (b, a) } else { (a, b) };
                            let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: ka.0, b: kb.0, c: 0 };
                            if let Some(prev) = gvn.lookup(key) {
                                let prev_root = eg.find(prev);
                                if let Some(cv) = ctx_eq.const_of(prev_root, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv, &mut stats);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    if safe_div
                                        && matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem)
                                        && let Some(k) = inst_kept.get_mut(inst)
                                    {
                                        *k = false;
                                    }
                                    continue;
                                }
                                intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_root.0;
                                }
                                if safe_div && matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) {
                                    if let Some(k) = inst_kept.get_mut(inst) {
                                        *k = false;
                                    }
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }

                            // 5. Create new e-class + add competing inline strength-reduction / canonical e-nodes!
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            let _ = gvn.get_or_insert(key, c);

                            // Record structural shape for downstream inline reassociation.
                            record_binary_shape(&mut eg, c, op, bits, mask, a, b, ca, cb);

                            // Add lower-cost equivalent e-nodes directly into `c` for bottom-up extraction!
                            match op {
                                Op::Mul => {
                                    let pow2_pair = cb
                                        .and_then(is_pow2_gt1)
                                        .map(|k| (a, k))
                                        .or_else(|| ca.and_then(is_pow2_gt1).map(|k| (b, k)));
                                    if let Some((base, k)) = pow2_pair
                                        && k < bits
                                    {
                                        let k_cls = lookup_or_synth_int_const(&mut eg, &gvn, ty.0, u128::from(k));
                                        let shl_key = GvnKey {
                                            op: Op::Shl.to_byte(),
                                            cond: 0,
                                            ty: ty.0,
                                            a: base.0,
                                            b: k_cls.0,
                                            c: 0,
                                        };
                                        if let Some(prev) = gvn.lookup(shl_key) {
                                            let prev_root = eg.find(prev);
                                            eg.union_into(prev_root, c);
                                            if let Some(slot) = inst_class.get_mut(inst) {
                                                *slot = prev_root.0;
                                            }
                                            stats.cse_hits = stats.cse_hits.saturating_add(1);
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                            continue;
                                        }
                                        eg.add_enode(c, ENode::Binary { op: Op::Shl, ty: ty.0, a: base, b: k_cls });
                                        eg.set_shape(c, ClassShape::ShlConst { base, k });
                                        let _ = gvn.get_or_insert(shl_key, c);
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                    } else if cb == Some(mask) || ca == Some(mask) {
                                        // `x * -1 -> neg(x)` (cost 2 vs mul cost 6).
                                        let base = if cb == Some(mask) { a } else { b };
                                        let neg_key = GvnKey {
                                            op: Op::Neg.to_byte(),
                                            cond: 0,
                                            ty: ty.0,
                                            a: base.0,
                                            b: 0,
                                            c: 0,
                                        };
                                        if let Some(prev) = gvn.lookup(neg_key) {
                                            let prev_root = eg.find(prev);
                                            eg.union_into(prev_root, c);
                                            if let Some(slot) = inst_class.get_mut(inst) {
                                                *slot = prev_root.0;
                                            }
                                            stats.cse_hits = stats.cse_hits.saturating_add(1);
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                            continue;
                                        }
                                        eg.add_enode(c, ENode::Unary { op: Op::Neg, ty: ty.0, a: base });
                                        eg.set_shape(c, ClassShape::Neg(base));
                                        let _ = gvn.get_or_insert(neg_key, c);
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                    }
                                }
                                Op::Udiv => {
                                    if let Some(d) = cb {
                                        if let Some(k) = is_pow2_gt1(d)
                                            && k < bits
                                        {
                                            let k_cls = lookup_or_synth_int_const(&mut eg, &gvn, ty.0, u128::from(k));
                                            let lshr_key = GvnKey {
                                                op: Op::Lshr.to_byte(),
                                                cond: 0,
                                                ty: ty.0,
                                                a: a.0,
                                                b: k_cls.0,
                                                c: 0,
                                            };
                                            if let Some(prev) = gvn.lookup(lshr_key) {
                                                let prev_root = eg.find(prev);
                                                eg.union_into(prev_root, c);
                                                if let Some(slot) = inst_class.get_mut(inst) {
                                                    *slot = prev_root.0;
                                                }
                                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                                stats.rewrites = stats.rewrites.saturating_add(1);
                                                continue;
                                            }
                                            eg.add_enode(c, ENode::Binary { op: Op::Lshr, ty: ty.0, a, b: k_cls });
                                            eg.set_shape(c, ClassShape::LshrConst { base: a, k });
                                            let _ = gvn.get_or_insert(lshr_key, c);
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                        } else if opts.magic_udiv64
                                            && bits == 64
                                            && let Ok(d64) = u64::try_from(d)
                                            && let Some(plan) = compute_magic_udiv64(d64)
                                        {
                                            eg.add_enode(
                                                c,
                                                ENode::MagicDiv64 { a, divisor: d64, plan, is_rem: false },
                                            );
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                        }
                                    }
                                }
                                Op::Urem => {
                                    if let Some(d) = cb {
                                        if let Some(k) = is_pow2_gt1(d)
                                            && k < bits
                                        {
                                            let m_val = d - 1;
                                            let m_cls = lookup_or_synth_int_const(&mut eg, &gvn, ty.0, m_val);
                                            let (ka, kb) = if a.0 > m_cls.0 { (m_cls, a) } else { (a, m_cls) };
                                            let and_key = GvnKey {
                                                op: Op::And.to_byte(),
                                                cond: 0,
                                                ty: ty.0,
                                                a: ka.0,
                                                b: kb.0,
                                                c: 0,
                                            };
                                            if let Some(prev) = gvn.lookup(and_key) {
                                                let prev_root = eg.find(prev);
                                                eg.union_into(prev_root, c);
                                                if let Some(slot) = inst_class.get_mut(inst) {
                                                    *slot = prev_root.0;
                                                }
                                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                                stats.rewrites = stats.rewrites.saturating_add(1);
                                                continue;
                                            }
                                            eg.add_enode(c, ENode::Binary { op: Op::And, ty: ty.0, a, b: m_cls });
                                            eg.set_shape(c, ClassShape::AndConst { base: a, c: m_val });
                                            let _ = gvn.get_or_insert(and_key, c);
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                        } else if opts.magic_udiv64
                                            && bits == 64
                                            && let Ok(d64) = u64::try_from(d)
                                            && let Some(plan) = compute_magic_udiv64(d64)
                                        {
                                            eg.add_enode(
                                                c,
                                                ENode::MagicDiv64 { a, divisor: d64, plan, is_rem: true },
                                            );
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                        }
                                    }
                                }
                                Op::Xor => {
                                    if cb == Some(mask) || ca == Some(mask) {
                                        let base = if cb == Some(mask) { a } else { b };
                                        let not_key = GvnKey {
                                            op: Op::Not.to_byte(),
                                            cond: 0,
                                            ty: ty.0,
                                            a: base.0,
                                            b: 0,
                                            c: 0,
                                        };
                                        if let Some(prev) = gvn.lookup(not_key) {
                                            let prev_root = eg.find(prev);
                                            eg.union_into(prev_root, c);
                                            if let Some(slot) = inst_class.get_mut(inst) {
                                                *slot = prev_root.0;
                                            }
                                            stats.cse_hits = stats.cse_hits.saturating_add(1);
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                            continue;
                                        }
                                        eg.add_enode(c, ENode::Unary { op: Op::Not, ty: ty.0, a: base });
                                        eg.set_shape(c, ClassShape::Not(base));
                                        let _ = gvn.get_or_insert(not_key, c);
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                    }
                                }
                                _ => {}
                            }

                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::Zext | Op::Sext | Op::Trunc => {
                            let Some((bits, mask)) = scalar_int_bits(ty, ptr_bits) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let Some(a_raw) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let a = ctx_eq.rep_of(a_raw, &eg);
                            let src_ty = Ty(eg.ty_of(a));
                            if src_ty == ty {
                                if let Some(cv) = ctx_eq.const_of(a, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv & mask, &mut stats);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                } else if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = a.0;
                                }
                                stats.rewrites = stats.rewrites.saturating_add(1);
                                continue;
                            }
                            // `trunc(zext|sext(inner)) -> inner` when `ty(inner) == ty`.
                            if op == Op::Trunc
                                && let ClassShape::Ext { inner, .. } = eg.shape_of(a)
                            {
                                let r = eg.find(inner);
                                let inner_root = ctx_eq.rep_of(r, &eg);
                                if eg.ty_of(inner_root) == ty.0 {
                                    if let Some(cv) = ctx_eq.const_of(inner_root, &eg) {
                                        let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv & mask, &mut stats);
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                    } else if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = inner_root.0;
                                    }
                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                    continue;
                                }
                            }
                            // Constant fold scalar int conversions (including contextually known constants).
                            if let Some(ca) = ctx_eq.const_of(a, &eg)
                                && let Some((src_bits, _)) = scalar_int_bits(src_ty, ptr_bits)
                            {
                                let _ = bits;
                                let res = match op {
                                    Op::Sext => sext_val(ca, src_bits).cast_unsigned() & mask,
                                    _ => ca & mask,
                                };
                                let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, res, &mut stats);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: a.0, b: 0, c: 0 };
                            if let Some(prev) = gvn.lookup(key) {
                                let prev_root = eg.find(prev);
                                if let Some(cv) = ctx_eq.const_of(prev_root, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv & mask, &mut stats);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_root.0;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if op == Op::Zext {
                                eg.set_shape(c, ClassShape::Ext { inner: a, signed: false });
                            } else if op == Op::Sext {
                                eg.set_shape(c, ClassShape::Ext { inner: a, signed: true });
                            }
                            let _ = gvn.get_or_insert(key, c);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::PtrAdd => {
                            if let Some(&at_raw) = view.data.get(inst)
                                && let Some((ra, rb)) = extra_pair(&view, u32_ix(at_raw))
                                && let (Some(a), Some(b)) =
                                    (resolve(&mut eg, &inst_class, ra), resolve(&mut eg, &inst_class, rb))
                            {
                                if eg.const_of(b) == Some(0) {
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = a.0;
                                    }
                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                    continue;
                                }
                                let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: a.0, b: b.0, c: 0 };
                                if let Some(prev) = gvn.lookup(key) {
                                    let prev_root = eg.find(prev);
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                let _ = gvn.get_or_insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::FromExposed => {
                            if let Some(a) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            {
                                if let ClassShape::PtrToInt(p) = eg.shape_of(a) {
                                    let p_root = eg.find(p);
                                    if eg.ty_of(p_root) == ty.0 {
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = p_root.0;
                                        }
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                        continue;
                                    }
                                }
                                let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: a.0, b: 0, c: 0 };
                                if let Some(prev) = gvn.lookup(key) {
                                    let prev_root = eg.find(prev);
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                eg.set_shape(c, ClassShape::IntToPtr(a));
                                let _ = gvn.get_or_insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::PtrAddr | Op::Expose => {
                            if let Some(a) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            {
                                if let ClassShape::IntToPtr(x) = eg.shape_of(a) {
                                    let x_root = eg.find(x);
                                    if eg.ty_of(x_root) == ty.0 {
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = x_root.0;
                                        }
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                        continue;
                                    }
                                }
                                let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: a.0, b: 0, c: 0 };
                                if let Some(prev) = gvn.lookup(key) {
                                    let prev_root = eg.find(prev);
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                eg.set_shape(c, ClassShape::PtrToInt(a));
                                let _ = gvn.get_or_insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::Icmp => {
                            if let Some(&at_raw) = view.data.get(inst)
                                && let Some((cond_raw, ra, rb)) = extra_triple(&view, u32_ix(at_raw))
                                && let Some(cond) = IntCond::from_word(cond_raw)
                                && let (Some(a_raw), Some(b_raw)) =
                                    (resolve(&mut eg, &inst_class, ra), resolve(&mut eg, &inst_class, rb))
                            {
                                let op_ty = Ty(eg.ty_of(a_raw));
                                let a = ctx_eq.rep_of(a_raw, &eg);
                                let b = ctx_eq.rep_of(b_raw, &eg);
                                let ca = ctx_eq.const_of(a, &eg);
                                let cb = ctx_eq.const_of(b, &eg);
                                if ty == Ty::I1 {
                                    // 1. Exact constant comparison fold (including contextually known constants).
                                    if let (Some(va), Some(vb)) = (ca, cb)
                                        && let Some((op_bits, _)) = scalar_int_bits(op_ty, ptr_bits)
                                    {
                                        let truth = u128::from(eval_int_cmp(cond, va, vb, op_bits));
                                        let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, truth, &mut stats);
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                        continue;
                                    }
                                    // 2. Reflexive or dominator-scoped contextual equality (`a == b`).
                                    //    For pointers merged only contextually (`a_raw != b_raw`), fold
                                    //    only `Eq`/`Ne` to stay provenance-sound for ordering compares.
                                    if a == b
                                        && (!op_ty.is_ptr()
                                            || a_raw == b_raw
                                            || matches!(cond, IntCond::Eq | IntCond::Ne))
                                    {
                                        let truth = match cond {
                                            IntCond::Eq
                                            | IntCond::Ule
                                            | IntCond::Uge
                                            | IntCond::Sle
                                            | IntCond::Sge => 1u128,
                                            IntCond::Ne
                                            | IntCond::Ult
                                            | IntCond::Ugt
                                            | IntCond::Slt
                                            | IntCond::Sgt => 0u128,
                                        };
                                        let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, truth, &mut stats);
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                        continue;
                                    }
                                    // 3. POPL '25 native disequality graph (`DiseqTable`): fold
                                    //    `icmp eq(a, b) -> 0` and `icmp ne(a, b) -> 1` in O(1) for
                                    //    proven `a != b`, `x != k`, and distinct non-ZST stack slots / null.
                                    if op_ty.is_scalar()
                                        && matches!(cond, IntCond::Eq | IntCond::Ne)
                                        && diseq.is_neq(&view, &eg, a, b, ca, cb)
                                    {
                                        let truth = u128::from(cond == IntCond::Ne);
                                        let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, truth, &mut stats);
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                        continue;
                                    }
                                    // 4. Unwrap Rust `bool` round-trips:
                                    //    `icmp ne (zext(c: i1)), 0 -> c`, `icmp eq (zext(c: i1)), 1 -> c`.
                                    let unwrap_bool = |eg: &AeGraph<'_>, v: EClassId| -> Option<EClassId> {
                                        if eg.ty_of(v) == Ty::I1.0 {
                                            Some(v)
                                        } else if let ClassShape::Ext { inner, signed: false } = eg.shape_of(v) {
                                            let r = eg.find_const(inner);
                                            (eg.ty_of(r) == Ty::I1.0).then_some(r)
                                        } else {
                                            None
                                        }
                                    };
                                    let bool_folded = match cond {
                                        IntCond::Ne if cb == Some(0) => {
                                            unwrap_bool(&eg, a_raw).or_else(|| unwrap_bool(&eg, a))
                                        }
                                        IntCond::Ne if ca == Some(0) => {
                                            unwrap_bool(&eg, b_raw).or_else(|| unwrap_bool(&eg, b))
                                        }
                                        IntCond::Eq if cb == Some(1) => {
                                            unwrap_bool(&eg, a_raw).or_else(|| unwrap_bool(&eg, a))
                                        }
                                        IntCond::Eq if ca == Some(1) => {
                                            unwrap_bool(&eg, b_raw).or_else(|| unwrap_bool(&eg, b))
                                        }
                                        _ => None,
                                    };
                                    if let Some(inner) = bool_folded {
                                        let inner_rep = ctx_eq.rep_of(inner, &eg);
                                        if let Some(cv) = ctx_eq.const_of(inner_rep, &eg) {
                                            let c = register_folded_int(
                                                &mut eg,
                                                &mut gvn,
                                                ty.0,
                                                inst_u32,
                                                cv & 1,
                                                &mut stats,
                                            );
                                            if let Some(slot) = inst_class.get_mut(inst) {
                                                *slot = c.0;
                                            }
                                        } else if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = inner_rep.0;
                                        }
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                        continue;
                                    }
                                    // 5. Canonicalize `icmp(c, a, b)` for GVN (commute `Eq`/`Ne` and swap order).
                                    let (a_gvn, b_gvn) = if op_ty.is_ptr() && !matches!(cond, IntCond::Eq | IntCond::Ne) {
                                        (a_raw, b_raw)
                                    } else {
                                        (a, b)
                                    };
                                    let (ka, kb, kcond) = match cond {
                                        IntCond::Eq | IntCond::Ne if a_gvn.0 > b_gvn.0 => {
                                            (b_gvn, a_gvn, int_cond_byte(cond))
                                        }
                                        IntCond::Ugt => (b_gvn, a_gvn, int_cond_byte(IntCond::Ult)),
                                        IntCond::Uge => (b_gvn, a_gvn, int_cond_byte(IntCond::Ule)),
                                        IntCond::Sgt => (b_gvn, a_gvn, int_cond_byte(IntCond::Slt)),
                                        IntCond::Sge => (b_gvn, a_gvn, int_cond_byte(IntCond::Sle)),
                                        _ => (a_gvn, b_gvn, int_cond_byte(cond)),
                                    };
                                    let key = GvnKey { op: Op::Icmp.to_byte(), cond: kcond, ty: ty.0, a: ka.0, b: kb.0, c: 0 };
                                    if let Some(prev) = gvn.lookup(key) {
                                        let prev_root = eg.find(prev);
                                        if let Some(cv) = ctx_eq.const_of(prev_root, &eg) {
                                            let c = register_folded_int(
                                                &mut eg,
                                                &mut gvn,
                                                ty.0,
                                                inst_u32,
                                                cv & 1,
                                                &mut stats,
                                            );
                                            if let Some(slot) = inst_class.get_mut(inst) {
                                                *slot = c.0;
                                            }
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                        } else {
                                            if let Some(slot) = inst_class.get_mut(inst) {
                                                *slot = prev_root.0;
                                            }
                                            stats.cse_hits = stats.cse_hits.saturating_add(1);
                                        }
                                        continue;
                                    }
                                    let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                    let _ = gvn.get_or_insert(key, c);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::Select => {
                            if let Some(&at_raw) = view.data.get(inst)
                                && let Some((rc, rt, rf)) = extra_triple(&view, u32_ix(at_raw))
                                && let (Some(cond_raw_cls), Some(t_raw_cls), Some(f_raw_cls)) = (
                                    resolve(&mut eg, &inst_class, rc),
                                    resolve(&mut eg, &inst_class, rt),
                                    resolve(&mut eg, &inst_class, rf),
                                )
                            {
                                let cond_c = ctx_eq.rep_of(cond_raw_cls, &eg);
                                // Only unify `Select` arms through contextual equality for scalar
                                // integers — pointer provenance stays strictly untouched!
                                let is_scalar_int = ty.is_scalar() && ty.is_int();
                                let (t, f) = if is_scalar_int {
                                    (ctx_eq.rep_of(t_raw_cls, &eg), ctx_eq.rep_of(f_raw_cls, &eg))
                                } else {
                                    (t_raw_cls, f_raw_cls)
                                };
                                // 1. `select(c, x, x) -> x`.
                                if t == f {
                                    if is_scalar_int
                                        && let Some(cv) = ctx_eq.const_of(t, &eg)
                                    {
                                        let c = register_folded_int(
                                            &mut eg,
                                            &mut gvn,
                                            ty.0,
                                            inst_u32,
                                            cv,
                                            &mut stats,
                                        );
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                    } else if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = t.0;
                                    }
                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                    continue;
                                }
                                // 2. `select(const_bool, t, f) -> t | f`.
                                if eg.ty_of(cond_c) == Ty::I1.0
                                    && let Some(cv) = ctx_eq.const_of(cond_c, &eg)
                                {
                                    let chosen = if (cv & 1) != 0 { t } else { f };
                                    if is_scalar_int
                                        && let Some(cval) = ctx_eq.const_of(chosen, &eg)
                                    {
                                        let c = register_folded_int(
                                            &mut eg,
                                            &mut gvn,
                                            ty.0,
                                            inst_u32,
                                            cval,
                                            &mut stats,
                                        );
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                    } else if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = chosen.0;
                                    }
                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                    continue;
                                }
                                // 3. Boolean select identities (`Ty::I1`):
                                //    `select(c, 1, 0) -> c`, `select(c, 0, 1) -> not(c)`.
                                if ty == Ty::I1 && eg.ty_of(cond_c) == Ty::I1.0 {
                                    let ct = ctx_eq.const_of(t, &eg);
                                    let cf = ctx_eq.const_of(f, &eg);
                                    if ct == Some(1) && cf == Some(0) {
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = cond_c.0;
                                        }
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                        continue;
                                    }
                                    if ct == Some(0) && cf == Some(1) {
                                        let not_key = GvnKey {
                                            op: Op::Not.to_byte(),
                                            cond: 0,
                                            ty: ty.0,
                                            a: cond_c.0,
                                            b: 0,
                                            c: 0,
                                        };
                                        if let Some(prev) = gvn.lookup(not_key) {
                                            let prev_root = eg.find(prev);
                                            if let Some(slot) = inst_class.get_mut(inst) {
                                                *slot = prev_root.0;
                                            }
                                            stats.cse_hits = stats.cse_hits.saturating_add(1);
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                            continue;
                                        }
                                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                        eg.add_enode(c, ENode::Unary { op: Op::Not, ty: ty.0, a: cond_c });
                                        eg.set_shape(c, ClassShape::Not(cond_c));
                                        let _ = gvn.get_or_insert(not_key, c);
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                        continue;
                                    }
                                }
                                let key = GvnKey {
                                    op: Op::Select.to_byte(),
                                    cond: 0,
                                    ty: ty.0,
                                    a: cond_c.0,
                                    b: t.0,
                                    c: f.0,
                                };
                                if let Some(prev) = gvn.lookup(key) {
                                    let prev_root = eg.find(prev);
                                    if is_scalar_int
                                        && let Some(cv) = ctx_eq.const_of(prev_root, &eg)
                                    {
                                        let c = register_folded_int(
                                            &mut eg,
                                            &mut gvn,
                                            ty.0,
                                            inst_u32,
                                            cv,
                                            &mut stats,
                                        );
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                        continue;
                                    }
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                let _ = gvn.get_or_insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround
                            if ty.is_scalar() && ty.is_float() =>
                        {
                            if let Some(a) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            {
                                // Exact IEEE-754 bit-exact unary float constant folding (`fneg`, `fabs`).
                                if let Some(ca) = eg.const_of(a).and_then(|v| u64::try_from(v).ok())
                                    && let Some(res) = eval_float_unary(op, ty, ca)
                                {
                                    let c = register_folded_float(&mut eg, &mut gvn, ty, inst_u32, res, &mut stats);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                // `fneg(fneg(x)) == x`.
                                if op == Op::Fneg
                                    && let ClassShape::Fneg(inner) = eg.shape_of(a)
                                {
                                    let r = eg.find(inner);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = r.0;
                                    }
                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                    continue;
                                }
                                // `fabs(fabs(x)) == fabs(x)`.
                                if op == Op::Fabs && matches!(eg.shape_of(a), ClassShape::Fabs(_)) {
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = a.0;
                                    }
                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                    continue;
                                }
                                // `fabs(fneg(x))` canonicalizes to `fabs(x)`.
                                let canon_a = if op == Op::Fabs
                                    && let ClassShape::Fneg(inner) = eg.shape_of(a)
                                {
                                    eg.find(inner)
                                } else {
                                    a
                                };
                                let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: canon_a.0, b: 0, c: 0 };
                                if let Some(prev) = gvn.lookup(key) {
                                    let prev_root = eg.find(prev);
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    if canon_a != a {
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                    } else {
                                        stats.cse_hits = stats.cse_hits.saturating_add(1);
                                    }
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if op == Op::Fneg {
                                    eg.set_shape(c, ClassShape::Fneg(a));
                                } else if op == Op::Fabs {
                                    eg.set_shape(c, ClassShape::Fabs(canon_a));
                                }
                                let _ = gvn.get_or_insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::Fadd
                        | Op::Fsub
                        | Op::Fmul
                        | Op::Fdiv
                        | Op::FminNum
                        | Op::FmaxNum
                        | Op::Fminimum
                        | Op::Fmaximum
                        | Op::Fcopysign
                            if ty.is_scalar() && ty.is_float() =>
                        {
                            if let Some(&at_raw) = view.data.get(inst)
                                && let Some((ra, rb)) = extra_pair(&view, u32_ix(at_raw))
                                && let (Some(a), Some(b)) =
                                    (resolve(&mut eg, &inst_class, ra), resolve(&mut eg, &inst_class, rb))
                            {
                                if let (Some(ca), Some(cb)) = (
                                    eg.const_of(a).and_then(|v| u64::try_from(v).ok()),
                                    eg.const_of(b).and_then(|v| u64::try_from(v).ok()),
                                ) && let Some(res) = eval_float_binary(op, ty, ca, cb)
                                {
                                    let c = register_folded_float(&mut eg, &mut gvn, ty, inst_u32, res, &mut stats);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: a.0, b: b.0, c: 0 };
                                if let Some(prev) = gvn.lookup(key) {
                                    let prev_root = eg.find(prev);
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                if op == Op::Fmul && (flags.0 == 0 || flags.contains(Flags::CONTRACT)) {
                                    eg.set_shape(c, ClassShape::Fmul { a, b });
                                }
                                let _ = gvn.get_or_insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Op::Fcmp => {
                            if let Some(&at_raw) = view.data.get(inst)
                                && let Some((cond_raw, ra, rb)) = extra_triple(&view, u32_ix(at_raw))
                                && let Some(cond) = FloatCond::from_word(cond_raw)
                                && let (Some(a), Some(b)) =
                                    (resolve(&mut eg, &inst_class, ra), resolve(&mut eg, &inst_class, rb))
                            {
                                let op_ty = Ty(eg.ty_of(a));
                                if ty == Ty::I1
                                    && let (Some(ca), Some(cb)) = (
                                        eg.const_of(a).and_then(|v| u64::try_from(v).ok()),
                                        eg.const_of(b).and_then(|v| u64::try_from(v).ok()),
                                    )
                                    && let Some(truth) = eval_float_cmp(cond, op_ty, ca, cb)
                                {
                                    let c = register_folded_int(
                                        &mut eg,
                                        &mut gvn,
                                        ty.0,
                                        inst_u32,
                                        u128::from(truth),
                                        &mut stats,
                                    );
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                let cond_u8 = u8::try_from(cond_raw).unwrap_or(0);
                                let key = GvnKey { op: Op::Fcmp.to_byte(), cond: cond_u8, ty: ty.0, a: a.0, b: b.0, c: 0 };
                                if let Some(prev) = gvn.lookup(key) {
                                    let prev_root = eg.find(prev);
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                                let _ = gvn.get_or_insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        _ => {
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32));
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }
                    }
                }
            }
        }
    }

    stats.eclasses_created = usize_u32(eg.uf_parent.len());
    stats.enodes_created = usize_u32(eg.enodes.len());

    // Phase 2: Single-pass bottom-up cost-based extraction over the acyclic e-graph.
    stats.strength_reductions = eg.extract_best(&view, &inst_class);

    // Phase 3: Constant-branch folding + liveness-guided single-pass SSA elaboration.
    let func = elaborate(
        &view,
        &eg,
        &inst_class,
        &term_const,
        &flags_and,
        &inst_kept,
        &trap_free,
        &mut stats,
        alloc,
    )?;

    Ok(AegraphOutput { func, stats })
}

#[inline]
fn intersect_owner_flags(eg: &AeGraph<'_>, root: EClassId, flags: u8, flags_and: &mut [u8]) {
    let owner = eg.class_owner.get(root.idx()).copied().unwrap_or(NONE);
    if owner != NONE
        && let Some(slot) = flags_and.get_mut(u32_ix(owner))
    {
        *slot &= flags;
    }
}

fn register_folded_int<'a>(
    eg: &mut AeGraph<'a>,
    gvn: &mut ScopedGvn<'a>,
    ty: u16,
    inst_u32: u32,
    val: u128,
    stats: &mut AegraphStats,
) -> EClassId {
    stats.constants_folded = stats.constants_folded.saturating_add(1);
    if val <= u128::from(u64::MAX) {
        let key = GvnKey {
            op: Op::Iconst.to_byte(),
            cond: 0,
            ty,
            a: low_u32(val),
            b: low_u32(val >> 32),
            c: 0,
        };
        if let Some(prev) = gvn.lookup(key) {
            let prev_root = eg.find(prev);
            stats.cse_hits = stats.cse_hits.saturating_add(1);
            return prev_root;
        }
        let c = eg.make_class(ty, inst_u32, ENode::IntConst { ty, val });
        eg.set_const(c, val);
        let _ = gvn.get_or_insert(key, c);
        return c;
    }
    let c = eg.make_class(ty, inst_u32, ENode::IntConst { ty, val });
    eg.set_const(c, val);
    c
}

fn register_folded_float<'a>(
    eg: &mut AeGraph<'a>,
    gvn: &mut ScopedGvn<'a>,
    ty: Ty,
    inst_u32: u32,
    bits: u64,
    stats: &mut AegraphStats,
) -> EClassId {
    stats.constants_folded = stats.constants_folded.saturating_add(1);
    let key = match ty.elem() {
        Scalar::F32 => GvnKey {
            op: Op::Fconst.to_byte(),
            cond: 0,
            ty: ty.0,
            a: u32::try_from(bits).unwrap_or(0),
            b: 0,
            c: 0,
        },
        Scalar::F64 => GvnKey {
            op: Op::FconstWide.to_byte(),
            cond: 0,
            ty: ty.0,
            a: low_u32(u128::from(bits)),
            b: low_u32(u128::from(bits >> 32)),
            c: 0,
        },
        _ => GvnKey::EMPTY,
    };
    if key != GvnKey::EMPTY
        && let Some(prev) = gvn.lookup(key)
    {
        let prev_root = eg.find(prev);
        stats.cse_hits = stats.cse_hits.saturating_add(1);
        return prev_root;
    }
    let c = eg.make_class(ty.0, inst_u32, ENode::FloatConst { ty: ty.0, bits });
    eg.set_const(c, u128::from(bits));
    if key != GvnKey::EMPTY {
        let _ = gvn.get_or_insert(key, c);
    }
    c
}

#[expect(clippy::too_many_arguments, reason = "hot-path e-class algebraic shape recorder taking split scalar operand components")]
fn record_binary_shape(
    eg: &mut AeGraph<'_>,
    class: EClassId,
    op: Op,
    bits: u32,
    mask: u128,
    a: EClassId,
    b: EClassId,
    ca: Option<u128>,
    cb: Option<u128>,
) {
    match op {
        Op::Add => {
            if let Some(c) = cb {
                eg.set_shape(class, ClassShape::AddConst { base: a, c: c & mask });
            } else if let Some(c) = ca {
                eg.set_shape(class, ClassShape::AddConst { base: b, c: c & mask });
            }
        }
        Op::Sub => {
            if let Some(c) = cb {
                eg.set_shape(class, ClassShape::AddConst { base: a, c: c.wrapping_neg() & mask });
            }
        }
        Op::Mul => {
            if let Some(c) = cb {
                eg.set_shape(class, ClassShape::MulConst { base: a, c: c & mask });
            } else if let Some(c) = ca {
                eg.set_shape(class, ClassShape::MulConst { base: b, c: c & mask });
            }
        }
        Op::And => {
            if let Some(c) = cb {
                eg.set_shape(class, ClassShape::AndConst { base: a, c: c & mask });
            } else if let Some(c) = ca {
                eg.set_shape(class, ClassShape::AndConst { base: b, c: c & mask });
            }
        }
        Op::Or => {
            if let Some(c) = cb {
                eg.set_shape(class, ClassShape::OrConst { base: a, c: c & mask });
            } else if let Some(c) = ca {
                eg.set_shape(class, ClassShape::OrConst { base: b, c: c & mask });
            }
        }
        Op::Xor => {
            if let Some(c) = cb {
                eg.set_shape(class, ClassShape::XorConst { base: a, c: c & mask });
            } else if let Some(c) = ca {
                eg.set_shape(class, ClassShape::XorConst { base: b, c: c & mask });
            }
        }
        Op::Shl => {
            if let Some(sh) = cb {
                let k = u32::try_from(sh % u128::from(bits)).unwrap_or(0);
                if k > 0 && k < bits {
                    eg.set_shape(class, ClassShape::ShlConst { base: a, k });
                }
            }
        }
        Op::Lshr => {
            if let Some(sh) = cb {
                let k = u32::try_from(sh % u128::from(bits)).unwrap_or(0);
                if k > 0 && k < bits {
                    eg.set_shape(class, ClassShape::LshrConst { base: a, k });
                }
            }
        }
        _ => {}
    }
}

/// Fires inline associative constant reassociation & shift-chaining rules:
/// - `(x + c1) + c2 -> x + (c1 + c2)` (and `sub` variants, collapsing to `x` if combined == 0)
/// - `(x * c1) * c2 -> x * (c1 * c2)` (chaining into `0`, `x`, `neg(x)`, or `shl(x, k)`)
/// - `(x & c1) & c2 -> x & (c1 & c2)`, `(x | c1) | c2`, `(x ^ c1) ^ c2`
/// - `shl(shl(x, k1), k2) -> shl(x, k1 + k2)` and `lshr(lshr(x, k1), k2) -> lshr(x, k1 + k2)`
#[expect(clippy::too_many_arguments, reason = "hot-path inline reassociation taking split e-graph, GVN, scalar type, operand classes, and constants")]
fn try_inline_reassoc<'a>(
    eg: &mut AeGraph<'a>,
    gvn: &mut ScopedGvn<'a>,
    op: Op,
    ty: u16,
    bits: u32,
    mask: u128,
    inst_u32: u32,
    a: EClassId,
    b: EClassId,
    ca: Option<u128>,
    cb: Option<u128>,
    stats: &mut AegraphStats,
) -> Option<EClassId> {
    match op {
        Op::Add | Op::Sub => {
            let (base, c1, c2) = if op == Op::Add {
                if let Some(k2) = cb
                    && let ClassShape::AddConst { base, c: k1 } = eg.shape_of(a)
                {
                    (eg.find(base), k1, k2)
                } else if let Some(k2) = ca
                    && let ClassShape::AddConst { base, c: k1 } = eg.shape_of(b)
                {
                    (eg.find(base), k1, k2)
                } else {
                    return None;
                }
            } else if let Some(k2) = cb
                && let ClassShape::AddConst { base, c: k1 } = eg.shape_of(a)
            {
                (eg.find(base), k1, k2.wrapping_neg() & mask)
            } else {
                return None;
            };
            let combined = c1.wrapping_add(c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == 0 {
                return Some(base);
            }
            let c_cls = lookup_or_synth_int_const(eg, gvn, ty, combined);
            let (ka, kb) = if base.0 > c_cls.0 { (c_cls, base) } else { (base, c_cls) };
            let key = GvnKey { op: Op::Add.to_byte(), cond: 0, ty, a: ka.0, b: kb.0, c: 0 };
            if let Some(prev) = gvn.lookup(key) {
                stats.cse_hits = stats.cse_hits.saturating_add(1);
                return Some(eg.find(prev));
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32));
            eg.add_enode(c, ENode::Binary { op: Op::Add, ty, a: base, b: c_cls });
            eg.set_shape(c, ClassShape::AddConst { base, c: combined });
            let _ = gvn.get_or_insert(key, c);
            Some(c)
        }

        Op::Mul => {
            let (base, c1, c2) = if let Some(k2) = cb
                && let ClassShape::MulConst { base, c: k1 } = eg.shape_of(a)
            {
                (eg.find(base), k1, k2)
            } else if let Some(k2) = ca
                && let ClassShape::MulConst { base, c: k1 } = eg.shape_of(b)
            {
                (eg.find(base), k1, k2)
            } else {
                return None;
            };
            let combined = c1.wrapping_mul(c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == 0 {
                return Some(register_folded_int(eg, gvn, ty, inst_u32, 0, stats));
            }
            if combined == 1 {
                return Some(base);
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32));
            if let Some(k) = is_pow2_gt1(combined)
                && k < bits
            {
                let k_cls = eg.make_synth_int_const(ty, u128::from(k));
                eg.add_enode(c, ENode::Binary { op: Op::Shl, ty, a: base, b: k_cls });
                eg.set_shape(c, ClassShape::ShlConst { base, k });
            } else if combined == mask {
                eg.add_enode(c, ENode::Unary { op: Op::Neg, ty, a: base });
                eg.set_shape(c, ClassShape::Neg(base));
            } else {
                let k_cls = lookup_or_synth_int_const(eg, gvn, ty, combined);
                eg.add_enode(c, ENode::Binary { op: Op::Mul, ty, a: base, b: k_cls });
                eg.set_shape(c, ClassShape::MulConst { base, c: combined });
            }
            Some(c)
        }

        Op::And => {
            let (base, c1, c2) = if let Some(k2) = cb
                && let ClassShape::AndConst { base, c: k1 } = eg.shape_of(a)
            {
                (eg.find(base), k1, k2)
            } else if let Some(k2) = ca
                && let ClassShape::AndConst { base, c: k1 } = eg.shape_of(b)
            {
                (eg.find(base), k1, k2)
            } else {
                return None;
            };
            let combined = (c1 & c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == 0 {
                return Some(register_folded_int(eg, gvn, ty, inst_u32, 0, stats));
            }
            if combined == mask {
                return Some(base);
            }
            let k_cls = lookup_or_synth_int_const(eg, gvn, ty, combined);
            let (ka, kb) = if base.0 > k_cls.0 { (k_cls, base) } else { (base, k_cls) };
            let key = GvnKey { op: Op::And.to_byte(), cond: 0, ty, a: ka.0, b: kb.0, c: 0 };
            if let Some(prev) = gvn.lookup(key) {
                stats.cse_hits = stats.cse_hits.saturating_add(1);
                return Some(eg.find(prev));
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32));
            eg.add_enode(c, ENode::Binary { op: Op::And, ty, a: base, b: k_cls });
            eg.set_shape(c, ClassShape::AndConst { base, c: combined });
            let _ = gvn.get_or_insert(key, c);
            Some(c)
        }

        Op::Or => {
            let (base, c1, c2) = if let Some(k2) = cb
                && let ClassShape::OrConst { base, c: k1 } = eg.shape_of(a)
            {
                (eg.find(base), k1, k2)
            } else if let Some(k2) = ca
                && let ClassShape::OrConst { base, c: k1 } = eg.shape_of(b)
            {
                (eg.find(base), k1, k2)
            } else {
                return None;
            };
            let combined = (c1 | c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == mask {
                return Some(register_folded_int(eg, gvn, ty, inst_u32, mask, stats));
            }
            if combined == 0 {
                return Some(base);
            }
            let k_cls = lookup_or_synth_int_const(eg, gvn, ty, combined);
            let (ka, kb) = if base.0 > k_cls.0 { (k_cls, base) } else { (base, k_cls) };
            let key = GvnKey { op: Op::Or.to_byte(), cond: 0, ty, a: ka.0, b: kb.0, c: 0 };
            if let Some(prev) = gvn.lookup(key) {
                stats.cse_hits = stats.cse_hits.saturating_add(1);
                return Some(eg.find(prev));
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32));
            eg.add_enode(c, ENode::Binary { op: Op::Or, ty, a: base, b: k_cls });
            eg.set_shape(c, ClassShape::OrConst { base, c: combined });
            let _ = gvn.get_or_insert(key, c);
            Some(c)
        }

        Op::Xor => {
            let (base, c1, c2) = if let Some(k2) = cb
                && let ClassShape::XorConst { base, c: k1 } = eg.shape_of(a)
            {
                (eg.find(base), k1, k2)
            } else if let Some(k2) = ca
                && let ClassShape::XorConst { base, c: k1 } = eg.shape_of(b)
            {
                (eg.find(base), k1, k2)
            } else {
                return None;
            };
            let combined = (c1 ^ c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == 0 {
                return Some(base);
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32));
            if combined == mask {
                eg.add_enode(c, ENode::Unary { op: Op::Not, ty, a: base });
                eg.set_shape(c, ClassShape::Not(base));
            } else {
                let k_cls = lookup_or_synth_int_const(eg, gvn, ty, combined);
                let (ka, kb) = if base.0 > k_cls.0 { (k_cls, base) } else { (base, k_cls) };
                let key = GvnKey { op: Op::Xor.to_byte(), cond: 0, ty, a: ka.0, b: kb.0, c: 0 };
                if let Some(prev) = gvn.lookup(key) {
                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                    return Some(eg.find(prev));
                }
                eg.add_enode(c, ENode::Binary { op: Op::Xor, ty, a: base, b: k_cls });
                eg.set_shape(c, ClassShape::XorConst { base, c: combined });
                let _ = gvn.get_or_insert(key, c);
            }
            Some(c)
        }

        Op::Shl => {
            let k2 = u32::try_from(cb? % u128::from(bits)).ok()?;
            let ClassShape::ShlConst { base, k: k1 } = eg.shape_of(a) else {
                return None;
            };
            let base = eg.find(base);
            let sum = k1.saturating_add(k2);
            if sum >= bits {
                stats.rewrites = stats.rewrites.saturating_add(1);
                return Some(register_folded_int(eg, gvn, ty, inst_u32, 0, stats));
            }
            stats.rewrites = stats.rewrites.saturating_add(1);
            let k_cls = eg.make_synth_int_const(ty, u128::from(sum));
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32));
            eg.add_enode(c, ENode::Binary { op: Op::Shl, ty, a: base, b: k_cls });
            eg.set_shape(c, ClassShape::ShlConst { base, k: sum });
            Some(c)
        }

        Op::Lshr => {
            let k2 = u32::try_from(cb? % u128::from(bits)).ok()?;
            let ClassShape::LshrConst { base, k: k1 } = eg.shape_of(a) else {
                return None;
            };
            let base = eg.find(base);
            let sum = k1.saturating_add(k2);
            if sum >= bits {
                stats.rewrites = stats.rewrites.saturating_add(1);
                return Some(register_folded_int(eg, gvn, ty, inst_u32, 0, stats));
            }
            stats.rewrites = stats.rewrites.saturating_add(1);
            let k_cls = eg.make_synth_int_const(ty, u128::from(sum));
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32));
            eg.add_enode(c, ENode::Binary { op: Op::Lshr, ty, a: base, b: k_cls });
            eg.set_shape(c, ClassShape::LshrConst { base, k: sum });
            Some(c)
        }

        _ => None,
    }
}

/// Reuses an existing dominating constant e-class when available in `gvn`, else allocates a
/// synthetic constant e-class (materialized inline right before use during elaboration).
#[inline]
fn lookup_or_synth_int_const<'a>(
    eg: &mut AeGraph<'a>,
    gvn: &ScopedGvn<'a>,
    ty: u16,
    val: u128,
) -> EClassId {
    if val <= u128::from(u64::MAX) {
        let key = GvnKey {
            op: Op::Iconst.to_byte(),
            cond: 0,
            ty,
            a: low_u32(val),
            b: low_u32(val >> 32),
            c: 0,
        };
        if let Some(prev) = gvn.lookup(key) {
            return eg.find(prev);
        }
    }
    eg.make_synth_int_const(ty, val)
}

/// Forward operand reference fixup for non-RPO dominating blocks.
#[derive(Clone, Copy, Debug)]
struct ClassFixup {
    in_extra: bool,
    pos: usize,
    target_class: EClassId,
}

/// Phase 3: Constant-branch folding + integrated liveness/DCE + single-pass SSA emission.
#[expect(clippy::too_many_arguments, reason = "elaboration phase takes disjoint read-only analysis slices alongside mutable stats and allocator")]
fn elaborate<'a>(
    view: &View<'_>,
    eg: &AeGraph<'a>,
    inst_class: &[u32],
    term_const: &[Option<u128>],
    flags_and: &[u8],
    inst_kept: &[bool],
    trap_free: &[bool],
    stats: &mut AegraphStats,
    alloc: Alloc<'a>,
) -> Result<Func<Alloc<'a>>, SimplifyError> {
    let blocks = view.blocks();
    let len = view.len();
    let ptr_bits = view.head.ptr_bits;

    let class_of_inst = |inst: u32| -> Option<EClassId> {
        let cid = inst_class.get(u32_ix(inst)).copied().unwrap_or(NONE);
        (cid != NONE).then(|| eg.find_const(EClassId(cid)))
    };

    // 1. Fold constant `Op::Br` (or identical-target `Br`) and constant `Op::Switch` to `Jump`.
    //    `jump_target[term]` = `Some((target_block, extra_args_start, extra_args_len))`.
    let mut jump_choice: Vec<Option<(u32, usize, usize)>, Alloc<'a>> = Vec::from_elem_in(None, len, alloc);
    for b in 0..blocks {
        let range = view.block(Block(usize_u32(b)));
        if range.is_empty() {
            continue;
        }
        let term = range.end - 1;
        if inst_class.get(term).copied().unwrap_or(NONE) == NONE {
            continue;
        }
        match view.op(term) {
            Op::Br => {
                if let Some(&at_raw) = view.data.get(term) {
                    let at = u32_ix(at_raw);
                    if let Some(&cond_raw) = view.extra.get(at)
                        && let Some(&then_blk) = view.extra.get(at + 1)
                        && let Some(&then_n_raw) = view.extra.get(at + 2)
                    {
                        let then_n = u32_ix(then_n_raw);
                        let else_at = at + 3 + then_n;
                        if let Some(&else_blk) = view.extra.get(else_at)
                            && let Some(&else_n_raw) = view.extra.get(else_at + 1)
                        {
                            let else_n = u32_ix(else_n_raw);
                            let cond_const = term_const
                                .get(term)
                                .copied()
                                .flatten()
                                .or_else(|| class_of_inst(cond_raw).and_then(|c| eg.const_of(c)));
                            if let Some(cv) = cond_const {
                                let chosen = if (cv & 1) != 0 {
                                    (then_blk, at + 3, then_n)
                                } else {
                                    (else_blk, else_at + 2, else_n)
                                };
                                if let Some(slot) = jump_choice.get_mut(term) {
                                    *slot = Some(chosen);
                                }
                                stats.branches_folded = stats.branches_folded.saturating_add(1);
                            } else if then_blk == else_blk && then_n == else_n {
                                let same_args = (0..then_n).all(|k| {
                                    let a1 = view.extra.get(at + 3 + k).copied().unwrap_or(NONE);
                                    let a2 = view.extra.get(else_at + 2 + k).copied().unwrap_or(NONE);
                                    matches!((class_of_inst(a1), class_of_inst(a2)), (Some(x), Some(y)) if x == y)
                                });
                                if same_args {
                                    if let Some(slot) = jump_choice.get_mut(term) {
                                        *slot = Some((then_blk, at + 3, then_n));
                                    }
                                    stats.branches_folded = stats.branches_folded.saturating_add(1);
                                }
                            }
                        }
                    }
                }
            }
            Op::Switch => {
                if let Some(&at_raw) = view.data.get(term) {
                    let at = u32_ix(at_raw);
                    if let Some(&scrut_raw) = view.extra.get(at)
                        && let Some(s_cls) = class_of_inst(scrut_raw)
                        && let Some(sv) = term_const
                            .get(term)
                            .copied()
                            .flatten()
                            .or_else(|| eg.const_of(s_cls))
                        && let Some(&def_blk) = view.extra.get(at + 1)
                        && let Some(&def_n_raw) = view.extra.get(at + 2)
                    {
                        let def_n = u32_ix(def_n_raw);
                        let scrut_ty = Ty(eg.ty_of(s_cls));
                        let cwords = u32_ix(scrut_ty.const_words());
                        let bits = scrut_ty.bits(ptr_bits);
                        let cases_at = at + 3 + def_n;
                        if let Some(&ncases_raw) = view.extra.get(cases_at) {
                            let ncases = u32_ix(ncases_raw);
                            let mut cur = cases_at + 1;
                            let mut chosen = (def_blk, at + 3, def_n);
                            for _ in 0..ncases {
                                let Some(val_words) = view.extra.get(cur..cur + cwords) else {
                                    break;
                                };
                                let case_val = wide_decode(val_words, bits);
                                cur += cwords;
                                let Some(&c_blk) = view.extra.get(cur) else {
                                    break;
                                };
                                let Some(&c_n_raw) = view.extra.get(cur + 1) else {
                                    break;
                                };
                                let c_n = u32_ix(c_n_raw);
                                cur += 2;
                                if case_val == sv {
                                    chosen = (c_blk, cur, c_n);
                                    break;
                                }
                                cur += c_n;
                            }
                            if let Some(slot) = jump_choice.get_mut(term) {
                                *slot = Some(chosen);
                            }
                            stats.branches_folded = stats.branches_folded.saturating_add(1);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // 2. Compute post-folding reachable blocks & compact `block_map`.
    let mut reached = Vec::from_elem_in(false, blocks, alloc);
    let mut blk_work: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(blocks, alloc);
    if blocks > 0 {
        reached[0] = true;
        blk_work.push(0);
    }
    while let Some(b) = blk_work.pop() {
        let range = view.block(Block(b));
        if range.is_empty() {
            continue;
        }
        let term = range.end - 1;
        if let Some((target_blk, _, _)) = jump_choice.get(term).copied().flatten() {
            let ti = u32_ix(target_blk);
            if ti < blocks && !reached.get(ti).copied().unwrap_or(true) {
                reached[ti] = true;
                blk_work.push(target_blk);
            }
        } else {
            blaze_lir::cfg::for_each_succ(view, b, |succ| {
                let si = u32_ix(succ);
                if si < blocks && !reached.get(si).copied().unwrap_or(true) {
                    reached[si] = true;
                    blk_work.push(succ);
                }
            });
        }
    }
    let mut block_map = Vec::from_elem_in(NONE, blocks, alloc);
    let mut next_blk = 0u32;
    for b in 0..blocks {
        if reached.get(b).copied().unwrap_or(false) {
            block_map[b] = next_blk;
            next_blk = next_blk.saturating_add(1);
        }
    }

    // 3. Reverse-worklist liveness over chosen `best_node`s (integrated DCE).
    let num_classes = eg.uf_parent.len();
    let mut class_live = Vec::from_elem_in(false, num_classes, alloc);
    let mut pinned = Vec::from_elem_in(false, len, alloc);
    let mut work: Vec<EClassId, Alloc<'a>> = Vec::with_capacity_in(len, alloc);

    let mark_class = |c: EClassId, class_live: &mut [bool], work: &mut Vec<EClassId, Alloc<'a>>| {
        let r = eg.find_const(c);
        if !class_live.get(r.idx()).copied().unwrap_or(true) {
            if let Some(slot) = class_live.get_mut(r.idx()) {
                *slot = true;
            }
            work.push(r);
        }
    };

    for b in 0..blocks {
        if !reached.get(b).copied().unwrap_or(false) {
            continue;
        }
        let range = view.block(Block(usize_u32(b)));
        let term = range.end.saturating_sub(1);
        for inst in range {
            let op = view.op(inst);
            let flags = Flags(view.flags.get(inst).copied().unwrap_or(0));
            let is_root = inst == term
                || op == Op::Param
                || op.info().result == Res::None
                || op.info().flags.meanings_only(flags).0 != 0
                || match op {
                    Op::Load => inst_kept.get(inst).copied().unwrap_or(true),
                    Op::Call => inst_kept.get(inst).copied().unwrap_or(true),
                    Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => {
                        !trap_free.get(inst).copied().unwrap_or(false)
                    }
                    Op::FptoUi | Op::FptoSi => flags != Flags::NONE,
                    _ => !is_removable_pure_op(op),
                };
            if is_root {
                if let Some(slot) = pinned.get_mut(inst) {
                    *slot = true;
                }
                // Mark operands of this root instruction live.
                if let Some((_, arg_start, arg_len)) = jump_choice.get(inst).copied().flatten() {
                    if let Some(args) = view.extra.get(arg_start..arg_start + arg_len) {
                        for &raw in args {
                            if let Some(cc) = class_of_inst(raw) {
                                mark_class(cc, &mut class_live, &mut work);
                            }
                        }
                    }
                } else {
                    super::lir_helpers::for_each_use(view, inst, |raw| {
                        if let Some(cc) = class_of_inst(raw) {
                            mark_class(cc, &mut class_live, &mut work);
                        }
                    });
                }
            }
        }
    }

    while let Some(c) = work.pop() {
        let Some(&node) = eg.best_node.get(c.idx()) else {
            continue;
        };
        match node {
            ENode::IntConst { .. } | ENode::FloatConst { .. } => {}
            ENode::Unary { a, .. } => mark_class(a, &mut class_live, &mut work),
            ENode::Binary { a, b, .. } => {
                mark_class(a, &mut class_live, &mut work);
                mark_class(b, &mut class_live, &mut work);
            }
            ENode::Fma { a, b, c: fc, .. } => {
                mark_class(a, &mut class_live, &mut work);
                mark_class(b, &mut class_live, &mut work);
                mark_class(fc, &mut class_live, &mut work);
            }
            ENode::MagicDiv64 { a, .. } => mark_class(a, &mut class_live, &mut work),
            ENode::Orig(orig_inst) => {
                super::lir_helpers::for_each_use(view, u32_ix(orig_inst), |raw| {
                    if let Some(cc) = class_of_inst(raw) {
                        mark_class(cc, &mut class_live, &mut work);
                    }
                });
            }
        }
    }

    // 4. Single-pass linear SSA emission with forward-operand fixups.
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

    let mut class_emitted: Vec<u32, Alloc<'a>> = Vec::from_elem_in(NONE, num_classes, alloc);
    let mut fixups: Vec<ClassFixup, Alloc<'a>> = Vec::new_in(alloc);

    for b in 0..blocks {
        if !reached.get(b).copied().unwrap_or(false) {
            continue;
        }
        func.block_starts.push(usize_u32(func.ops.len()));
        func.block_kinds.push(view.block_kinds.get(b).copied().unwrap_or(0));

        let range = view.block(Block(usize_u32(b)));
        for inst in range {
            let inst_u32 = usize_u32(inst);
            let is_pinned = pinned.get(inst).copied().unwrap_or(false);
            let cls_opt = class_of_inst(inst_u32);

            let owns_live_class = cls_opt.is_some_and(|c| {
                eg.class_owner.get(c.idx()).copied().unwrap_or(NONE) == inst_u32
                    && class_live.get(c.idx()).copied().unwrap_or(false)
            });

            if !is_pinned && !owns_live_class {
                stats.dead_elided = stats.dead_elided.saturating_add(1);
                continue;
            }

            // If this instruction is a folded `Br`/`Switch`, emit `Op::Jump` directly.
            if let Some((target_blk, arg_start, arg_len)) = jump_choice.get(inst).copied().flatten() {
                let extra_at = usize_u32(func.extra.len());
                let mapped_blk = block_map.get(u32_ix(target_blk)).copied().unwrap_or(0);
                func.extra.push(mapped_blk);
                func.extra.push(usize_u32(arg_len));
                if let Some(args) = view.extra.get(arg_start..arg_start + arg_len) {
                    for &raw in args {
                        let val_pos = func.extra.len();
                        let val_word = resolve_emitted_operand(
                            raw,
                            eg,
                            inst_class,
                            &class_emitted,
                            &mut fixups,
                            true,
                            val_pos,
                        );
                        func.extra.push(val_word);
                    }
                }
                push_raw_inst(&mut func, Op::Jump, Flags::NONE, Ty::NONE, extra_at, 0, view_loc(view, inst));
                continue;
            }

            // Pinned instruction that does NOT own its e-class (e.g. an alignment-kept forwarded
            // load whose users point to the dominating load/store, or void side-effecting ops):
            // emit original instruction as-is, without overwriting the dominating class's emitted value.
            if is_pinned && !owns_live_class {
                let new_v = emit_orig_inst(
                    view,
                    inst,
                    flags_and.get(inst).copied().unwrap_or(u8::MAX),
                    eg,
                    inst_class,
                    &block_map,
                    &class_emitted,
                    &mut fixups,
                    &mut func,
                );
                if let Some(c) = cls_opt
                    && eg.class_owner.get(c.idx()).copied().unwrap_or(NONE) == inst_u32
                    && let Some(slot) = class_emitted.get_mut(c.idx())
                {
                    *slot = new_v;
                }
                continue;
            }

            // Emit the bottom-up selected lowest-cost `best_node` for `c`!
            if let Some(c) = cls_opt {
                let loc = view_loc(view, inst);
                let node = eg.best_node.get(c.idx()).copied().unwrap_or(ENode::Orig(inst_u32));
                let emitted_v = emit_enode(
                    view,
                    inst,
                    node,
                    flags_and,
                    eg,
                    inst_class,
                    &block_map,
                    &class_emitted,
                    &mut fixups,
                    loc,
                    &mut func,
                );
                if let Some(slot) = class_emitted.get_mut(c.idx()) {
                    *slot = emitted_v;
                }
            }
        }
    }

    // 5. Patch forward references from non-RPO dominating blocks.
    for fx in fixups.iter() {
        let r = eg.find_const(fx.target_class);
        let mapped = class_emitted.get(r.idx()).copied().unwrap_or(NONE);
        if mapped == NONE {
            return Err(SimplifyError::Refused {
                inst: 0,
                what: "aegraph forward value fixup unresolved",
            });
        }
        if fx.in_extra {
            if let Some(slot) = func.extra.get_mut(fx.pos) {
                *slot = mapped;
            }
        } else if let Some(slot) = func.data.get_mut(fx.pos) {
            *slot = mapped;
        }
    }

    stats.insts_after = usize_u32(func.ops.len());
    verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(func)
}

#[inline]
fn view_loc(view: &View<'_>, inst: usize) -> u32 {
    view.locs.get(inst).copied().unwrap_or(0)
}

#[inline]
fn push_raw_inst(
    func: &mut Func<Alloc<'_>>,
    op: Op,
    flags: Flags,
    ty: Ty,
    data: u32,
    attr: u32,
    loc: u32,
) -> u32 {
    let id = usize_u32(func.ops.len());
    func.ops.push(op.to_byte());
    func.flags.push(flags.0);
    func.tys.push(ty.0);
    func.data.push(data);
    func.attrs.push(attr);
    func.locs.push(loc);
    id
}

fn emit_int_const(func: &mut Func<Alloc<'_>>, ty: Ty, val: u128, loc: u32) -> u32 {
    let bits = ty.bits(func.head.ptr_bits);
    let masked = val & int_mask(bits);
    if bits <= 32 {
        return push_raw_inst(func, Op::Iconst, Flags::NONE, ty, low_u32(masked), 0, loc);
    }
    let signed = sext_val(masked, bits);
    match i32::try_from(signed) {
        Ok(small) => push_raw_inst(func, Op::Iconst, Flags::NONE, ty, small.cast_unsigned(), 0, loc),
        Err(_) => {
            let at = usize_u32(func.extra.len());
            let nw = ty.const_words();
            for i in 0..nw {
                func.extra.push(low_u32(masked >> (i * 32)));
            }
            push_raw_inst(func, Op::IconstWide, Flags::NONE, ty, at, 0, loc)
        }
    }
}

fn emit_float_const(func: &mut Func<Alloc<'_>>, ty: Ty, bits: u64, loc: u32) -> u32 {
    match ty.elem() {
        Scalar::F32 => push_raw_inst(
            func,
            Op::Fconst,
            Flags::NONE,
            ty,
            u32::try_from(bits).unwrap_or(0),
            0,
            loc,
        ),
        Scalar::F64 => {
            let at = usize_u32(func.extra.len());
            func.extra.push(low_u32(u128::from(bits)));
            func.extra.push(low_u32(u128::from(bits >> 32)));
            push_raw_inst(func, Op::FconstWide, Flags::NONE, ty, at, 0, loc)
        }
        _ => push_raw_inst(func, Op::Fconst, Flags::NONE, ty, 0, 0, loc),
    }
}

#[inline]
fn resolve_emitted_operand(
    raw_inst: u32,
    eg: &AeGraph<'_>,
    inst_class: &[u32],
    class_emitted: &[u32],
    fixups: &mut Vec<ClassFixup, Alloc<'_>>,
    in_extra: bool,
    pos: usize,
) -> u32 {
    let cid = inst_class.get(u32_ix(raw_inst)).copied().unwrap_or(NONE);
    if cid == NONE {
        return 0;
    }
    let root = eg.find_const(EClassId(cid));
    let mapped = class_emitted.get(root.idx()).copied().unwrap_or(NONE);
    if mapped != NONE {
        mapped
    } else {
        fixups.push(ClassFixup { in_extra, pos, target_class: root });
        0
    }
}

#[inline]
fn resolve_class_operand(
    c: EClassId,
    eg: &AeGraph<'_>,
    class_emitted: &[u32],
    fixups: &mut Vec<ClassFixup, Alloc<'_>>,
    in_extra: bool,
    pos: usize,
    loc: u32,
    func: &mut Func<Alloc<'_>>,
) -> u32 {
    let root = eg.find_const(c);
    let mapped = class_emitted.get(root.idx()).copied().unwrap_or(NONE);
    if mapped != NONE {
        return mapped;
    }
    // Synthetic constant e-class (`owner == NONE`): materialize right before use!
    if eg.class_owner.get(root.idx()).copied().unwrap_or(NONE) == NONE {
        if let Some(ENode::IntConst { ty, val }) = eg.best_node.get(root.idx()).copied() {
            return emit_int_const(func, Ty(ty), val, loc);
        }
    }
    fixups.push(ClassFixup { in_extra, pos, target_class: root });
    0
}

#[expect(clippy::too_many_arguments, reason = "elaboration emitter taking disjoint read-only e-graph/remapping slices and output function builder")]
fn emit_enode(
    view: &View<'_>,
    inst: usize,
    node: ENode,
    flags_and: &[u8],
    eg: &AeGraph<'_>,
    inst_class: &[u32],
    block_map: &[u32],
    class_emitted: &[u32],
    fixups: &mut Vec<ClassFixup, Alloc<'_>>,
    loc: u32,
    func: &mut Func<Alloc<'_>>,
) -> u32 {
    match node {
        ENode::Orig(orig_inst) => emit_orig_inst(
            view,
            u32_ix(orig_inst),
            flags_and.get(u32_ix(orig_inst)).copied().unwrap_or(u8::MAX),
            eg,
            inst_class,
            block_map,
            class_emitted,
            fixups,
            func,
        ),
        ENode::IntConst { ty, val } => emit_int_const(func, Ty(ty), val, loc),
        ENode::FloatConst { ty, bits } => emit_float_const(func, Ty(ty), bits, loc),
        ENode::Unary { op, ty, a } => {
            let data_pos = func.ops.len();
            let a_v = resolve_class_operand(a, eg, class_emitted, fixups, false, data_pos, loc, func);
            // Re-check `data_pos` in case `a` materialized a synthetic const before us.
            let final_pos = func.ops.len();
            if final_pos != data_pos
                && let Some(last) = fixups.last_mut()
                && !last.in_extra
                && last.pos == data_pos
            {
                last.pos = final_pos;
            }
            push_raw_inst(func, op, Flags::NONE, Ty(ty), a_v, 0, loc)
        }
        ENode::Binary { op, ty, a, b } => {
            // Materialize any synthetic constants BEFORE allocating `extra` words.
            let a_root = eg.find_const(a);
            let b_root = eg.find_const(b);
            let a_pre = if eg.class_owner.get(a_root.idx()).copied().unwrap_or(NONE) == NONE {
                if let Some(ENode::IntConst { ty: cty, val }) = eg.best_node.get(a_root.idx()).copied() {
                    Some(emit_int_const(func, Ty(cty), val, loc))
                } else {
                    None
                }
            } else {
                None
            };
            let b_pre = if eg.class_owner.get(b_root.idx()).copied().unwrap_or(NONE) == NONE {
                if let Some(ENode::IntConst { ty: cty, val }) = eg.best_node.get(b_root.idx()).copied() {
                    Some(emit_int_const(func, Ty(cty), val, loc))
                } else {
                    None
                }
            } else {
                None
            };
            let at = usize_u32(func.extra.len());
            let pos_a = func.extra.len();
            let va = match a_pre {
                Some(v) => v,
                None => resolve_class_operand(a_root, eg, class_emitted, fixups, true, pos_a, loc, func),
            };
            func.extra.push(va);
            let pos_b = func.extra.len();
            let vb = match b_pre {
                Some(v) => v,
                None => resolve_class_operand(b_root, eg, class_emitted, fixups, true, pos_b, loc, func),
            };
            func.extra.push(vb);
            push_raw_inst(func, op, Flags::NONE, Ty(ty), at, 0, loc)
        }
        ENode::Fma { ty, a, b, c: fc } => {
            let at = usize_u32(func.extra.len());
            let pa = func.extra.len();
            let va = resolve_class_operand(a, eg, class_emitted, fixups, true, pa, loc, func);
            func.extra.push(va);
            let pb = func.extra.len();
            let vb = resolve_class_operand(b, eg, class_emitted, fixups, true, pb, loc, func);
            func.extra.push(vb);
            let pc = func.extra.len();
            let vc = resolve_class_operand(fc, eg, class_emitted, fixups, true, pc, loc, func);
            func.extra.push(vc);
            push_raw_inst(func, Op::Fma, Flags::NONE, Ty(ty), at, 0, loc)
        }
        ENode::MagicDiv64 { a, divisor, plan, is_rem } => {
            let _ = inst;
            let a_root = eg.find_const(a);
            let push_bin = |func: &mut Func<Alloc<'_>>, op: Op, lhs: u32, rhs: u32| -> u32 {
                let at = usize_u32(func.extra.len());
                func.extra.push(lhs);
                func.extra.push(rhs);
                push_raw_inst(func, op, Flags::NONE, Ty::I64, at, 0, loc)
            };
            let push_bin_fix = |func: &mut Func<Alloc<'_>>,
                                fixups: &mut Vec<ClassFixup, Alloc<'_>>,
                                op: Op,
                                lhs_cls: EClassId,
                                rhs: u32|
             -> u32 {
                let at = usize_u32(func.extra.len());
                let pl = func.extra.len();
                let vl = resolve_class_operand(lhs_cls, eg, class_emitted, fixups, true, pl, loc, func);
                func.extra.push(vl);
                func.extra.push(rhs);
                push_raw_inst(func, op, Flags::NONE, Ty::I64, at, 0, loc)
            };

            let quot = match plan {
                MagicUdiv64::CompareGe(d) => {
                    let c_d = emit_int_const(func, Ty::I64, u128::from(d), loc);
                    let at = usize_u32(func.extra.len());
                    func.extra.push(IntCond::Uge as u32);
                    let pa = func.extra.len();
                    let va = resolve_class_operand(a_root, eg, class_emitted, fixups, true, pa, loc, func);
                    func.extra.push(va);
                    func.extra.push(c_d);
                    let cmp = push_raw_inst(func, Op::Icmp, Flags::NONE, Ty::I1, at, 0, loc);
                    push_raw_inst(func, Op::Zext, Flags::NONE, Ty::I64, cmp, 0, loc)
                }
                MagicUdiv64::MulShift { magic, shift } => {
                    let c_m = emit_int_const(func, Ty::I64, u128::from(magic), loc);
                    let hi = push_bin_fix(func, fixups, Op::Umulhi, a_root, c_m);
                    if shift == 0 {
                        hi
                    } else {
                        let c_s = emit_int_const(func, Ty::I64, u128::from(shift), loc);
                        push_bin(func, Op::Lshr, hi, c_s)
                    }
                }
                MagicUdiv64::MulAddShift { magic, post_shift } => {
                    let c_m = emit_int_const(func, Ty::I64, u128::from(magic), loc);
                    let q = push_bin_fix(func, fixups, Op::Umulhi, a_root, c_m);
                    let diff = push_bin_fix(func, fixups, Op::Sub, a_root, q);
                    let c_one = emit_int_const(func, Ty::I64, 1, loc);
                    let half = push_bin(func, Op::Lshr, diff, c_one);
                    let sum = push_bin(func, Op::Add, half, q);
                    if post_shift == 0 {
                        sum
                    } else {
                        let c_s = emit_int_const(func, Ty::I64, u128::from(post_shift), loc);
                        push_bin(func, Op::Lshr, sum, c_s)
                    }
                }
            };
            if !is_rem {
                quot
            } else {
                let c_d = emit_int_const(func, Ty::I64, u128::from(divisor), loc);
                let prod = push_bin(func, Op::Mul, quot, c_d);
                push_bin_fix(func, fixups, Op::Sub, a_root, prod)
            }
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "original-instruction emitter taking disjoint read-only e-graph/remapping slices and output function builder")]
fn emit_orig_inst(
    view: &View<'_>,
    inst: usize,
    flags_mask: u8,
    eg: &AeGraph<'_>,
    inst_class: &[u32],
    block_map: &[u32],
    class_emitted: &[u32],
    fixups: &mut Vec<ClassFixup, Alloc<'_>>,
    func: &mut Func<Alloc<'_>>,
) -> u32 {
    let op = view.op(inst);
    let flags = Flags(view.flags.get(inst).copied().unwrap_or(0) & flags_mask);
    let ty = Ty(view.tys.get(inst).copied().unwrap_or(0));
    let attr = view.attrs.get(inst).copied().unwrap_or(0);
    let loc = view_loc(view, inst);

    let data = match op.info().layout {
        Layout::None => 0,
        Layout::Data(Field::Value) => {
            let raw = view.data.get(inst).copied().unwrap_or(0);
            resolve_emitted_operand(raw, eg, inst_class, class_emitted, fixups, false, func.ops.len())
        }
        Layout::Data(Field::Block) => {
            let raw = view.data.get(inst).copied().unwrap_or(0);
            block_map.get(u32_ix(raw)).copied().unwrap_or(0)
        }
        Layout::Data(_) => view.data.get(inst).copied().unwrap_or(0),
        Layout::Extra(fields) => {
            let start = usize_u32(func.extra.len());
            let mut at = u32_ix(view.data.get(inst).copied().unwrap_or(0));
            let mut scrutinee: Option<u32> = None;
            let words = view.extra;

            let emit_target = |at: &mut usize,
                               func: &mut Func<Alloc<'_>>,
                               fixups: &mut Vec<ClassFixup, Alloc<'_>>| {
                let raw_blk = words.get(*at).copied().unwrap_or(0);
                let n = u32_ix(words.get(*at + 1).copied().unwrap_or(0));
                func.extra.push(block_map.get(u32_ix(raw_blk)).copied().unwrap_or(0));
                func.extra.push(usize_u32(n));
                for k in 0..n {
                    let raw_v = words.get(*at + 2 + k).copied().unwrap_or(0);
                    let pos = func.extra.len();
                    let w = resolve_emitted_operand(raw_v, eg, inst_class, class_emitted, fixups, true, pos);
                    func.extra.push(w);
                }
                *at += 2 + n;
            };

            for &field in fields {
                match field {
                    Field::Value => {
                        let raw_v = words.get(at).copied().unwrap_or(0);
                        scrutinee = Some(raw_v);
                        let pos = func.extra.len();
                        let w = resolve_emitted_operand(raw_v, eg, inst_class, class_emitted, fixups, true, pos);
                        func.extra.push(w);
                        at += 1;
                    }
                    Field::Block => {
                        let raw_blk = words.get(at).copied().unwrap_or(0);
                        func.extra.push(block_map.get(u32_ix(raw_blk)).copied().unwrap_or(0));
                        at += 1;
                    }
                    Field::Imm
                    | Field::Offset
                    | Field::IntCond
                    | Field::FloatCond
                    | Field::Rmw
                    | Field::Ref
                    | Field::Sig
                    | Field::Slot
                    | Field::Intrinsic
                    | Field::Asm => {
                        func.extra.push(words.get(at).copied().unwrap_or(0));
                        at += 1;
                    }
                    Field::Target => emit_target(&mut at, func, fixups),
                    Field::Values => {
                        let n = u32_ix(words.get(at).copied().unwrap_or(0));
                        func.extra.push(usize_u32(n));
                        for k in 0..n {
                            let raw_v = words.get(at + 1 + k).copied().unwrap_or(0);
                            let pos = func.extra.len();
                            let w =
                                resolve_emitted_operand(raw_v, eg, inst_class, class_emitted, fixups, true, pos);
                            func.extra.push(w);
                        }
                        at += 1 + n;
                    }
                    Field::Blocks => {
                        let n = u32_ix(words.get(at).copied().unwrap_or(0));
                        func.extra.push(usize_u32(n));
                        for k in 0..n {
                            let raw_b = words.get(at + 1 + k).copied().unwrap_or(0);
                            func.extra.push(block_map.get(u32_ix(raw_b)).copied().unwrap_or(0));
                        }
                        at += 1 + n;
                    }
                    Field::Mask => {
                        let n = u32_ix(words.get(at).copied().unwrap_or(0));
                        func.extra.push(usize_u32(n));
                        if let Some(slice) = words.get(at + 1..at + 1 + n) {
                            func.extra.extend_from_slice(slice);
                        }
                        at += 1 + n;
                    }
                    Field::Const => {
                        let nw = u32_ix(ty.const_words());
                        if let Some(slice) = words.get(at..at + nw) {
                            func.extra.extend_from_slice(slice);
                        }
                        at += nw;
                    }
                    Field::Cases => {
                        let width = scrutinee
                            .and_then(|s| view.tys.get(u32_ix(s)).copied())
                            .map_or(0, |t| u32_ix(Ty(t).const_words()));
                        let n = u32_ix(words.get(at).copied().unwrap_or(0));
                        func.extra.push(usize_u32(n));
                        at += 1;
                        for _ in 0..n {
                            if let Some(slice) = words.get(at..at + width) {
                                func.extra.extend_from_slice(slice);
                            }
                            at += width;
                            emit_target(&mut at, func, fixups);
                        }
                    }
                }
            }
            start
        }
    };

    let _ = RefKind::Func;
    push_raw_inst(func, op, flags, ty, data, attr, loc)
}

#[cfg(test)]
mod tests {
    use blaze_code::image::ImageError;
    use blaze_code::place::{At, PlaceError, Words};
    use blaze_code::record::{Space, Symbol, Target};
    use blaze_launch_rt::exec::Executable;
    use blaze_lir::{
        Block, Flags, IntCond, Op, Ty, VerifiedFunc,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        egraph::{RegBudget, opt_optimize_fixpoint_core},
        eval::{self, Outcome, Val},
        func::{BlockKind, Conv, SlotKind},
        verify::{verify, verify_in},
    };
    use blaze_own::{AVec, Alloc};
    use blaze_tier::{
        Arch, Emitted, Machine, Names, Os, Outside, RoutinePlaces, Tier,
        record::{encode, place, read, seal},
    };

    use super::{AegraphOpts, aegraph_optimize};
    use crate::POLL_PAGE;
    use crate::Reference;
    use crate::opt::Optimizer;

    const MAC_ARM64: Machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: Machine::LSE };

    struct NoNames;
    impl Names for NoNames {
        fn name(&self, _of: Outside) -> Option<blaze_tier::Named<'_>> {
            None
        }
        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    struct LeafWords {
        page: u64,
    }
    impl Words for LeafWords {
        fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
            Err(ImageError::Unbound { target })
        }
        fn value(&mut self, target: Target) -> Result<u64, ImageError> {
            if target.space == Space::Outside && target.symbol == Symbol::of_name(POLL_PAGE) {
                Ok(self.page)
            } else {
                Err(ImageError::Unbound { target })
            }
        }
    }

    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    fn load_exec(emitted: Emitted<'static>) -> Executable {
        let sealed = seal(emitted).expect("emitted record must seal cleanly");
        let mut bytes: AVec<'static, u8> = AVec::new_in(Alloc::global());
        encode(&sealed, &mut bytes);
        let view = read(&bytes).expect("encoded record must read back");
        let code_bytes = view.code().len();
        let relro_len = view.relro().len();
        let align = 1usize << view.relro_align();
        let sym = Symbol::of_name("blaze-emit aegraph test");
        let mut done: Result<(), PlaceError> = Ok(());
        let exec = Executable::written(code_bytes, 8192 + relro_len + align, |code, data| {
            let poll_skip = (4096 - data.as_ptr() as usize % 4096) % 4096;
            let (poll_and_pad, rest) = data.split_at_mut(poll_skip + 4096);
            let poll = &mut poll_and_pad[poll_skip..];
            poll.fill(0);
            let skip = (align - rest.as_ptr() as usize % align) % align;
            let relro = &mut rest[skip..skip + relro_len];
            let at = At { code: code.as_ptr() as u64, relro: relro.as_ptr() as u64 };
            let mut words = LeafWords { page: poll.as_ptr() as u64 };
            done = place(&view, sym, at, &mut words, code, relro);
        })
        .expect("W^X exec mapping must succeed");
        done.expect("place must succeed");
        exec
    }

    /// Builds a rich multi-pattern SSA function exercising every single-pass aegraph rule:
    /// - Algebraic identities: `x + 0`, `x * 1`, `x * 0`, `x ^ x`, `x & x`, `x | x`, `x - x`,
    ///   `neg(neg(x))`, `not(not(x))`
    /// - Constant folding: `(17 + 25) * 2` -> `84`
    /// - Associative reassociation: `((x + 3) + 5) - 8` -> `x`, `(y + 10) + 22` -> `y + 32`
    /// - Strength reduction: `x * 8 -> shl x, 3`, `udiv y, 16 -> lshr y, 4`, `urem y, 32 -> and y, 31`
    /// - Cmp / Select simplification: `icmp eq x, x -> 1`, `select(1, a, b) -> a`, `select(c, v, v) -> v`
    /// - Cross-block dominating CSE: `(x + y)` computed in entry and reused (commuted `y + x`) in a dominated block!
    fn build_torture_fn(alloc: Alloc<'_>) -> VerifiedFunc<Alloc<'_>> {
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let dom_child = b.create_block(BlockKind::Normal);
        let dead_blk = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let c0 = b.iconst(Ty::I64, 0);
        let c1 = b.iconst(Ty::I64, 1);
        let c3 = b.iconst(Ty::I64, 3);
        let c5 = b.iconst(Ty::I64, 5);
        let c8 = b.iconst(Ty::I64, 8);
        let c10 = b.iconst(Ty::I64, 10);
        let c16 = b.iconst(Ty::I64, 16);
        let c17 = b.iconst(Ty::I64, 17);
        let c22 = b.iconst(Ty::I64, 22);
        let c25 = b.iconst(Ty::I64, 25);
        let c32 = b.iconst(Ty::I64, 32);
        let c2 = b.iconst(Ty::I64, 2);

        // Constant fold chain: (17 + 25) * 2 = 84.
        let cf1 = b.binary(Op::Add, Flags::NONE, c17, c25);
        let cf2 = b.binary(Op::Mul, Flags::NONE, cf1, c2);

        // Algebraic identities & absorbing elements.
        let id1 = b.binary(Op::Add, Flags::NONE, x, c0); // x
        let id2 = b.binary(Op::Mul, Flags::NONE, id1, c1); // x
        let abs0 = b.binary(Op::Mul, Flags::NONE, y, c0); // 0
        let xor0 = b.binary(Op::Xor, Flags::NONE, x, x); // 0
        let and_self = b.binary(Op::And, Flags::NONE, id2, id2); // x
        let or_self = b.binary(Op::Or, Flags::NONE, and_self, and_self); // x
        let sub0 = b.binary(Op::Sub, Flags::NONE, y, y); // 0
        let n1 = b.unary(Op::Neg, Flags::NONE, or_self);
        let n2 = b.unary(Op::Neg, Flags::NONE, n1); // x
        let nt1 = b.unary(Op::Not, Flags::NONE, n2);
        let nt2 = b.unary(Op::Not, Flags::NONE, nt1); // x

        // Reassociation chain: ((x + 3) + 5) - 8 -> x; (y + 10) + 22 -> y + 32.
        let r1 = b.binary(Op::Add, Flags::NONE, nt2, c3);
        let r2 = b.binary(Op::Add, Flags::NONE, r1, c5);
        let r3 = b.binary(Op::Sub, Flags::NONE, r2, c8); // collapses to x!
        let ry1 = b.binary(Op::Add, Flags::NONE, y, c10);
        let ry2 = b.binary(Op::Add, Flags::NONE, ry1, c22); // y + 32!

        // Strength reduction: mul 8 -> shl 3, udiv 16 -> lshr 4, urem 32 -> and 31.
        let sr_mul = b.binary(Op::Mul, Flags::NONE, r3, c8);
        let sr_div = b.binary(Op::Udiv, Flags::NONE, ry2, c16);
        let sr_rem = b.binary(Op::Urem, Flags::NONE, y, c32);

        // Dominating sum (x + y) for cross-block commuted CSE.
        let dom_sum = b.binary(Op::Add, Flags::NONE, x, y);

        // Reflexive cmp -> constant true -> folds branch & elides dead_blk!
        let cmp_true = b.icmp(IntCond::Eq, x, x);
        let sel1 = b.select(Flags::NONE, cmp_true, sr_mul, abs0); // sr_mul
        let sel2 = b.select(Flags::NONE, cmp_true, sr_div, sr_div); // sr_div

        let partial = b.binary(Op::Add, Flags::NONE, sel1, sel2);
        let partial2 = b.binary(Op::Add, Flags::NONE, partial, sr_rem);
        let partial3 = b.binary(Op::Add, Flags::NONE, partial2, cf2);
        let partial4 = b.binary(Op::Add, Flags::NONE, partial3, xor0);
        let partial5 = b.binary(Op::Add, Flags::NONE, partial4, sub0);
        b.br(Flags::NONE, cmp_true, (dom_child, &[]), (dead_blk, &[]));

        b.begin(dead_blk);
        b.ret(&[c0]);

        b.begin(dom_child);
        // Cross-block commuted CSE: `y + x` hits dominating `x + y`!
        let cse_sum = b.binary(Op::Add, Flags::NONE, y, x);
        // Cross-block duplicate `x * 8` hits dominating `sr_mul`!
        let c8_dup = b.iconst(Ty::I64, 8);
        let cse_mul = b.binary(Op::Mul, Flags::NONE, x, c8_dup);
        let t1 = b.binary(Op::Add, Flags::NONE, partial5, dom_sum);
        let t2 = b.binary(Op::Add, Flags::NONE, t1, cse_sum);
        let out = b.binary(Op::Add, Flags::NONE, t2, cse_mul);
        b.ret(&[out]);

        b.finish_verified().expect("torture LIR verifies")
    }

    /// Builds a loop-bearing benchmark workload with redundant arithmetic, CSE, strength reduction,
    /// and constant reassociation so we can measure single-pass `aegraph_optimize` vs legacy
    /// multi-round `opt_optimize_fixpoint_core`.
    fn build_bench_fn(alloc: Alloc<'_>, chain_len: usize) -> VerifiedFunc<Alloc<'_>> {
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let a = b.param(Ty::I64);
        let k = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let eight = b.iconst(Ty::I64, 8);
        let sixteen = b.iconst(Ty::I64, 16);
        let c7 = b.iconst(Ty::I64, 7);
        let c9 = b.iconst(Ty::I64, 9);
        let base_sum = b.binary(Op::Add, Flags::NONE, a, k);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let mut v = acc;
        for step in 0..chain_len {
            let add0 = b.binary(Op::Add, Flags::NONE, i, zero);
            let mul1 = b.binary(Op::Mul, Flags::NONE, add0, one);
            let sh = b.binary(Op::Mul, Flags::NONE, mul1, eight);
            let q = b.binary(Op::Udiv, Flags::NONE, sh, sixteen);
            let r = b.binary(Op::Urem, Flags::NONE, i, sixteen);
            let dup_sum = b.binary(Op::Add, Flags::NONE, k, a); // CSE hits `base_sum`!
            let t1 = b.binary(Op::Add, Flags::NONE, q, c7);
            let t2 = b.binary(Op::Add, Flags::NONE, t1, c9); // reassociates to q + 16!
            let s = b.binary(Op::Add, Flags::NONE, t2, r);
            let s2 = b.binary(Op::Add, Flags::NONE, s, dup_sum);
            let xor_z = b.binary(Op::Xor, Flags::NONE, base_sum, base_sum);
            let s3 = b.binary(Op::Add, Flags::NONE, s2, xor_z);
            let step_c = b.iconst(Ty::I64, (step as u128) & 15);
            let s4 = b.binary(Op::Add, Flags::NONE, s3, step_c);
            v = b.binary(Op::Add, Flags::NONE, v, s4);
        }
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[next_i, v]));

        b.begin(exit);
        b.ret(&[acc]);
        b.finish_verified().expect("bench LIR verifies")
    }

    #[test]
    fn aegraph_single_pass_causal_proof_and_arm64_equivalence() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let func = build_torture_fn(alloc);

        // 1. Run single-pass `aegraph_optimize` directly and verify Rule 23 causal counters!
        let out = aegraph_optimize(func.view(), AegraphOpts::new(true), alloc)
            .expect("single-pass aegraph must succeed and verify");
        assert!(out.stats.cse_hits > 0, "expected CSE hits > 0, got {:?}", out.stats);
        assert!(out.stats.rewrites > 0, "expected rewrites > 0, got {:?}", out.stats);
        assert!(out.stats.constants_folded > 0, "expected constant folds > 0, got {:?}", out.stats);
        assert!(out.stats.strength_reductions >= 3, "expected >= 3 strength reductions (mul/udiv/urem), got {:?}", out.stats);
        assert!(out.stats.dead_elided > 0, "expected integrated DCE dead_elided > 0, got {:?}", out.stats);
        assert!(out.stats.branches_folded > 0, "expected constant branch folded, got {:?}", out.stats);
        assert!(
            out.stats.insts_after < out.stats.insts_before,
            "instruction count must shrink: before={} after={}",
            out.stats.insts_before,
            out.stats.insts_after
        );
        // Verify zero `Mul`/`Udiv`/`Urem` remain after single-pass strength reduction!
        let opt_view = out.func.view();
        assert_eq!(
            (0..opt_view.len()).filter(|&i| matches!(opt_view.op(i), Op::Mul | Op::Udiv | Op::Urem)).count(),
            0,
            "all pow2 Mul/Udiv/Urem must be strength-reduced in one single pass"
        );
        assert_eq!(opt_view.blocks(), 2, "dead_blk must be pruned after constant branch folding");

        // 2. Reference evaluator equivalence across edge inputs.
        let inputs: &[(i64, i64)] = &[
            (0, 0),
            (1, 2),
            (7, 33),
            (-5, 100),
            (i64::MAX, 17),
            (i64::MIN, -1),
            (0x1234_5678, 0x9ABC_DEF0),
        ];
        for &(x, y) in inputs {
            let ref_res = eval::run_in(
                func.view(),
                &[Val::Int(x as u64 as u128), Val::Int(y as u64 as u128)],
                10_000,
                alloc,
            )
            .expect("reference eval");
            let opt_res = eval::run_in(
                opt_view,
                &[Val::Int(x as u64 as u128), Val::Int(y as u64 as u128)],
                10_000,
                alloc,
            )
            .expect("aegraph eval");
            assert_eq!(ref_res, opt_res, "eval mismatch on ({x}, {y})");
        }

        // 3. Native ARM64 hardware execution: Optimizer agrees bit-for-bit with Reference tier AND eval!
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let em_opt = Optimizer::standalone()
                .emit(func.verified(), &NoNames, MAC_ARM64, Alloc::global())
                .expect("Optimizer AArch64 emit succeeds");
            let em_ref = Reference
                .emit(func.verified(), &NoNames, MAC_ARM64, Alloc::global())
                .expect("Reference AArch64 emit succeeds");
            let exec_opt = load_exec(em_opt);
            let exec_ref = load_exec(em_ref);
            let opt_fn: extern "C" fn(i64, i64) -> i64 = unsafe { exec_opt.as_fn() };
            let ref_fn: extern "C" fn(i64, i64) -> i64 = unsafe { exec_ref.as_fn() };
            for &(x, y) in inputs {
                let outcome = eval::run_in(
                    func.view(),
                    &[Val::Int(x as u64 as u128), Val::Int(y as u64 as u128)],
                    10_000,
                    alloc,
                )
                .unwrap();
                let Outcome::Returned(vals) = outcome else {
                    panic!("expected Returned");
                };
                let Val::Int(expected) = vals[0] else { panic!("expected Int") };
                assert_eq!(
                    opt_fn(x, y) as u64,
                    expected as u64,
                    "native ARM64 Optimizer vs eval mismatch on ({x}, {y})"
                );
                assert_eq!(
                    opt_fn(x, y),
                    ref_fn(x, y),
                    "native ARM64 Optimizer vs Reference tier mismatch on ({x}, {y})"
                );
            }
        }
    }

    #[test]
    fn aegraph_magic_udiv_urem_and_store_load_forwarding_arm64() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Function with non-pow2 `udiv`/`urem` by 10 + stack-slot store-to-load forwarding.
        let func = {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(8, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let p = b.slot_addr(slot);
            b.store(Flags::NONE, x, p, 0, MemAttrs::aligned(3));
            let lx = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            let c10 = b.iconst(Ty::I64, 10);
            let q = b.binary(Op::Udiv, Flags::NONE, lx, c10);
            let r = b.binary(Op::Urem, Flags::NONE, lx, c10);
            let c100 = b.iconst(Ty::I64, 100);
            let scaled = b.binary(Op::Mul, Flags::NONE, q, c100);
            let sum = b.binary(Op::Add, Flags::NONE, scaled, r);
            b.ret(&[sum]);
            b.finish_verified().expect("magic div LIR verifies")
        };

        let out = aegraph_optimize(func.view(), AegraphOpts::new(true), alloc)
            .expect("aegraph magic udiv/urem succeeds");
        assert!(out.stats.cse_hits >= 1, "store-to-load forward must register CSE hit: {:?}", out.stats);
        assert!(out.stats.strength_reductions >= 2, "udiv/urem 10 must strength reduce: {:?}", out.stats);
        let ov = out.func.view();
        assert_eq!(
            (0..ov.len()).filter(|&i| matches!(ov.op(i), Op::Udiv | Op::Urem)).count(),
            0,
            "udiv/urem by 10 must be lowered to magic multiply"
        );

        let inputs: &[u64] = &[0, 1, 9, 10, 11, 99, 123456789, u64::MAX / 2, u64::MAX - 1, u64::MAX];
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let em_opt = Optimizer::standalone().emit(func.verified(), &NoNames, MAC_ARM64, Alloc::global()).unwrap();
            let em_ref = Reference.emit(func.verified(), &NoNames, MAC_ARM64, Alloc::global()).unwrap();
            let exec_opt = load_exec(em_opt);
            let exec_ref = load_exec(em_ref);
            let f_opt: extern "C" fn(u64) -> u64 = unsafe { exec_opt.as_fn() };
            let f_ref: extern "C" fn(u64) -> u64 = unsafe { exec_ref.as_fn() };
            for &x in inputs {
                let expected = (x / 10).wrapping_mul(100).wrapping_add(x % 10);
                assert_eq!(f_opt(x), expected, "native ARM64 magic div mismatch for x={x}");
                assert_eq!(f_opt(x), f_ref(x), "native ARM64 Optimizer vs Reference mismatch for x={x}");
            }
        }

        for &x in inputs {
            let ref_res = eval::run_in(func.view(), &[Val::Int(u128::from(x))], 10_000, alloc).unwrap();
            let opt_res = eval::run_in(ov, &[Val::Int(u128::from(x))], 10_000, alloc).unwrap();
            assert_eq!(ref_res, opt_res, "eval magic div mismatch for x={x}");
        }
    }

    #[test]
    fn aegraph_non_rpo_dominating_block_fixups_sound() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        // Block 0 jumps to Block 2 (which defines `v = x + y` and dominates Block 1),
        // then Block 2 jumps to Block 1 (which computes commuted `y + x` and `v * 8`).
        let func = {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [b0, b1, b2] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(b0);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            b.jump((b2, &[]));
            b.begin(b1);
            let v_in = b.param(Ty::I64);
            let c8 = b.iconst(Ty::I64, 8);
            let m = b.binary(Op::Mul, Flags::NONE, v_in, c8);
            let dup = b.binary(Op::Add, Flags::NONE, y, x);
            let out = b.binary(Op::Add, Flags::NONE, m, dup);
            b.ret(&[out]);
            b.begin(b2);
            let s = b.binary(Op::Add, Flags::NONE, x, y);
            b.jump((b1, &[s]));
            b.finish_verified().expect("non-RPO LIR verifies")
        };

        let out = aegraph_optimize(func.view(), AegraphOpts::new(true), alloc)
            .expect("non-RPO aegraph must verify cleanly");
        assert!(out.stats.cse_hits >= 1, "cross-block non-RPO CSE must fire");
        assert!(out.stats.strength_reductions >= 1, "mul 8 must strength reduce");
        let ov = out.func.view();
        verify(ov).expect("re-verify output");

        for &(x, y) in &[(3i64, 4i64), (-11, 29), (1000, -500)] {
            let r1 = eval::run_in(
                func.view(),
                &[Val::Int(x as u64 as u128), Val::Int(y as u64 as u128)],
                10_000,
                alloc,
            )
            .unwrap();
            let r2 = eval::run_in(
                ov,
                &[Val::Int(x as u64 as u128), Val::Int(y as u64 as u128)],
                10_000,
                alloc,
            )
            .unwrap();
            assert_eq!(r1, r2);
        }
    }

    #[test]
    fn aegraph_benchmark_vs_legacy_multi_round_fixpoint() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let func = build_bench_fn(alloc, 12);

        // Verify semantic equivalence between legacy multi-round fixpoint and single-pass aegraph!
        let (legacy_fn, legacy_stats, legacy_rounds) =
            opt_optimize_fixpoint_core(func.view(), RegBudget::AARCH64, 3, alloc).unwrap();
        let single_out = aegraph_optimize(func.view(), AegraphOpts::new(true), alloc).unwrap();
        assert!(single_out.stats.cse_hits > 0);
        assert!(single_out.stats.strength_reductions > 0);
        assert!(single_out.stats.natural_loops == 1);

        for &(n, a, k) in &[(0i64, 5i64, 9i64), (1, 10, 20), (17, -3, 42)] {
            let args = [
                Val::Int(n as u64 as u128),
                Val::Int(a as u64 as u128),
                Val::Int(k as u64 as u128),
            ];
            let r_ref = eval::run_in(func.view(), &args, 100_000, alloc).unwrap();
            let r_leg = eval::run_in(legacy_fn.view(), &args, 100_000, alloc).unwrap();
            let r_new = eval::run_in(single_out.func.view(), &args, 100_000, alloc).unwrap();
            assert_eq!(r_ref, r_leg);
            assert_eq!(r_ref, r_new);
        }

        // Native ARM64 execution check on the loop benchmark function!
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let em_opt = Optimizer::standalone().emit(func.verified(), &NoNames, MAC_ARM64, Alloc::global()).unwrap();
            let em_ref = Reference.emit(func.verified(), &NoNames, MAC_ARM64, Alloc::global()).unwrap();
            let exec_opt = load_exec(em_opt);
            let exec_ref = load_exec(em_ref);
            let f_opt: extern "C" fn(i64, i64, i64) -> i64 = unsafe { exec_opt.as_fn() };
            let f_ref: extern "C" fn(i64, i64, i64) -> i64 = unsafe { exec_ref.as_fn() };
            let outcome = eval::run_in(
                func.view(),
                &[Val::Int(17), Val::Int((-3i64) as u64 as u128), Val::Int(42)],
                100_000,
                alloc,
            )
            .unwrap();
            let Outcome::Returned(vals) = outcome else {
                panic!("expected Returned");
            };
            let Val::Int(expected) = vals[0] else { panic!("expected Int") };
            assert_eq!(f_opt(17, -3, 42) as u64, expected as u64);
            assert_eq!(f_opt(17, -3, 42), f_ref(17, -3, 42));
        }

        // Apples-to-apples wall-time micro-benchmark:
        // Legacy multi-round `opt_optimize_fixpoint_core(max_rounds=3)` vs single-pass `aegraph_optimize`.
        const ITERS: usize = 64;
        // Warmup
        let _ = opt_optimize_fixpoint_core(func.view(), RegBudget::AARCH64, 3, alloc).unwrap();
        let _ = aegraph_optimize(func.view(), AegraphOpts::new(true), alloc).unwrap();

        let t_legacy = std::time::Instant::now();
        for _ in 0..ITERS {
            let _ = std::hint::black_box(
                opt_optimize_fixpoint_core(func.view(), RegBudget::AARCH64, 3, alloc).unwrap(),
            );
        }
        let legacy_us = t_legacy.elapsed().as_micros();

        let t_aegraph = std::time::Instant::now();
        for _ in 0..ITERS {
            let _ = std::hint::black_box(
                aegraph_optimize(func.view(), AegraphOpts::new(true), alloc).unwrap(),
            );
        }
        let aegraph_us = t_aegraph.elapsed().as_micros();

        let speedup = (legacy_us as f64) / (aegraph_us.max(1) as f64);
        std::eprintln!(
            "[bench:sota_aegraph] iters={ITERS} legacy_fixpoint(rounds={legacy_rounds},before={},after={})={legacy_us}us single_pass_aegraph(after={},cse={},rewrites={},sr={},dead={})={aegraph_us}us speedup={speedup:.2}x",
            legacy_stats.insts_before,
            legacy_stats.insts_after,
            single_out.stats.insts_after,
            single_out.stats.cse_hits,
            single_out.stats.rewrites,
            single_out.stats.strength_reductions,
            single_out.stats.dead_elided,
        );
    }

    #[test]
    fn aegraph_opt_contextual_branch_eq_diseq_zero_merge_leakage() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // 1. Diamond branch `if a == b` with downstream checks in both arms + post-merge checks.
        let func = {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let then_blk = b.create_block(BlockKind::Normal);
            let else_blk = b.create_block(BlockKind::Normal);
            let merge = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let c0 = b.iconst(Ty::I64, 0);
            let br_cond = b.icmp(IntCond::Eq, a, bv);
            b.br(Flags::NONE, br_cond, (then_blk, &[]), (else_blk, &[]));

            // True arm: `a == b` enters `ScopedCtxEq` -> `a == b -> 1`, `a != b -> 0`, `a - b -> 0`.
            b.begin(then_blk);
            let eq_t = b.icmp(IntCond::Eq, a, bv);
            let ne_t = b.icmp(IntCond::Ne, a, bv);
            let diff_t = b.binary(Op::Sub, Flags::NONE, a, bv);
            let eq_t64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, eq_t);
            let ne_t64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, ne_t);
            b.jump((merge, &[eq_t64, ne_t64, diff_t]));

            // False arm: `a != b` enters `DiseqTable` -> `a == b -> 0`, `a != b -> 1`.
            b.begin(else_blk);
            let eq_f = b.icmp(IntCond::Eq, a, bv);
            let ne_f = b.icmp(IntCond::Ne, a, bv);
            let eq_f64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, eq_f);
            let ne_f64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, ne_f);
            b.jump((merge, &[eq_f64, ne_f64, c0]));

            // Merge: both branch scopes rolled back -> ZERO leakage!
            b.begin(merge);
            let arm_eq = b.param(Ty::I64);
            let arm_ne = b.param(Ty::I64);
            let arm_diff = b.param(Ty::I64);
            let post_eq = b.icmp(IntCond::Eq, a, bv);
            let post_ne = b.icmp(IntCond::Ne, a, bv);
            let post_eq64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, post_eq);
            let post_ne64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, post_ne);
            let s1 = b.iconst(Ty::I64, 1);
            let s2 = b.iconst(Ty::I64, 2);
            let s3 = b.iconst(Ty::I64, 3);
            let s4 = b.iconst(Ty::I64, 4);
            let p1 = b.binary(Op::Shl, Flags::NONE, arm_ne, s1);
            let p2 = b.binary(Op::Shl, Flags::NONE, post_eq64, s2);
            let p3 = b.binary(Op::Shl, Flags::NONE, post_ne64, s3);
            let p4 = b.binary(Op::Shl, Flags::NONE, arm_diff, s4);
            let m0 = b.binary(Op::Or, Flags::NONE, arm_eq, p1);
            let m1 = b.binary(Op::Or, Flags::NONE, m0, p2);
            let m2 = b.binary(Op::Or, Flags::NONE, m1, p3);
            let packed = b.binary(Op::Or, Flags::NONE, m2, p4);
            b.ret(&[packed]);

            b.finish_verified().expect("diamond contextual eq/diseq LIR verifies")
        };

        let out = aegraph_optimize(func.view(), AegraphOpts::new(true), alloc)
            .expect("aegraph_optimize succeeds");
        let ov = out.func.view();
        verify_in(ov, alloc).expect("optimized diamond IR verifies");

        // Causal proof: both arms fold all downstream `icmp` and `sub` away; merge stays dynamic.
        assert!(ov.blocks() >= 4, "diamond blocks must remain live");
        assert!(
            !ov.block(Block(1)).any(|i| matches!(ov.op(i), Op::Icmp | Op::Sub)),
            "true arm must fold downstream `a == b`, `a != b`, and `a - b`"
        );
        assert!(
            !ov.block(Block(2)).any(|i| ov.op(i) == Op::Icmp),
            "false arm must fold downstream `a == b` and `a != b` via DiseqTable"
        );
        let total_icmps = (0..ov.len()).filter(|&i| ov.op(i) == Op::Icmp).count();
        assert!(
            total_icmps <= 2,
            "expected <= 2 icmps after arm folding + GVN, got {total_icmps}"
        );

        for (av, bv_val) in [
            (0u128, 0u128),
            (42, 42),
            (u128::from(u64::MAX), u128::from(u64::MAX)),
            (0, 1),
            (1, 0),
            (42, 99),
            (u128::from(u64::MAX), 0),
        ] {
            let args = [Val::Int(av), Val::Int(bv_val)];
            let before = eval::run_in(func.view(), &args, 10_000, alloc).expect("eval before");
            let after = eval::run_in(ov, &args, 10_000, alloc).expect("eval after");
            assert_eq!(after, before, "eval mismatch on ({av}, {bv_val})");
            let expected = if av == bv_val { 0b0101u128 } else { 0b1010u128 };
            match &after {
                Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(expected)]),
                other => panic!("expected Returned, got {other:?}"),
            }
        }

        // 2. Transitive equality + disequality propagation (`a != c` && `a == b` => `b != c`)
        //    with exact rollback on dominator-scope pop.
        let trans_fn = {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let then_blk = b.create_block(BlockKind::Normal);
            let else_blk = b.create_block(BlockKind::Normal);
            let merge = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let c = b.param(Ty::I64);
            let ac_ne = b.icmp(IntCond::Ne, a, c);
            b.assume(ac_ne);
            let ab_eq = b.icmp(IntCond::Eq, a, bv);
            b.br(Flags::NONE, ab_eq, (then_blk, &[]), (else_blk, &[]));

            b.begin(then_blk);
            let bc_eq_t = b.icmp(IntCond::Eq, bv, c);
            let bc_ne_t = b.icmp(IntCond::Ne, bv, c);
            let t0 = b.convert(Op::Zext, Flags::NONE, Ty::I64, bc_eq_t);
            let t1 = b.convert(Op::Zext, Flags::NONE, Ty::I64, bc_ne_t);
            b.jump((merge, &[t0, t1]));

            b.begin(else_blk);
            let bc_eq_f = b.icmp(IntCond::Eq, bv, c);
            let bc_ne_f = b.icmp(IntCond::Ne, bv, c);
            let f0 = b.convert(Op::Zext, Flags::NONE, Ty::I64, bc_eq_f);
            let f1 = b.convert(Op::Zext, Flags::NONE, Ty::I64, bc_ne_f);
            b.jump((merge, &[f0, f1]));

            b.begin(merge);
            let arm_eq = b.param(Ty::I64);
            let arm_ne = b.param(Ty::I64);
            let post_eq = b.icmp(IntCond::Eq, bv, c);
            let post_eq64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, post_eq);
            let s1 = b.iconst(Ty::I64, 1);
            let s2 = b.iconst(Ty::I64, 2);
            let p1 = b.binary(Op::Shl, Flags::NONE, arm_ne, s1);
            let p2 = b.binary(Op::Shl, Flags::NONE, post_eq64, s2);
            let o1 = b.binary(Op::Or, Flags::NONE, arm_eq, p1);
            let packed = b.binary(Op::Or, Flags::NONE, o1, p2);
            b.ret(&[packed]);

            b.finish_verified().expect("transitive eq+diseq LIR verifies")
        };

        let trans_out = aegraph_optimize(trans_fn.view(), AegraphOpts::new(true), alloc)
            .expect("transitive aegraph_optimize succeeds");
        let tv = trans_out.func.view();
        verify_in(tv, alloc).expect("optimized transitive IR verifies");
        assert!(
            !tv.block(Block(1)).any(|i| tv.op(i) == Op::Icmp),
            "true arm must fold `b == c -> 0` and `b != c -> 1` via `a == b && a != c => b != c`"
        );
        assert!(
            tv.block(Block(2)).any(|i| tv.op(i) == Op::Icmp),
            "false arm must NOT inherit `a == b` after dominator-scope rollback"
        );
        for (av, bv_val, cv) in [
            (1u128, 1u128, 2u128),
            (1, 2, 2),
            (1, 3, 2),
            (10, 10, 20),
            (10, 20, 20),
        ] {
            let args = [Val::Int(av), Val::Int(bv_val), Val::Int(cv)];
            let before = eval::run_in(trans_fn.view(), &args, 10_000, alloc).expect("eval before");
            let after = eval::run_in(tv, &args, 10_000, alloc).expect("eval after");
            assert_eq!(after, before, "transitive eval mismatch on ({av}, {bv_val}, {cv})");
        }
    }

    #[test]
    fn aegraph_opt_assume_neq_zero_eliminates_redundant_check() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        let func = {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let trap_blk = b.create_block(BlockKind::Normal);
            let ok_blk = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let x = b.param(Ty::I64);
            let c0 = b.iconst(Ty::I64, 0);
            let is_nz = b.icmp(IntCond::Ne, x, c0);
            b.assume(is_nz);
            // Redundant zero check with fresh `0` folds to `0` via `DiseqTable`, collapsing `Br` -> `Jump`.
            let c0_dup = b.iconst(Ty::I64, 0);
            let is_zero = b.icmp(IntCond::Eq, x, c0_dup);
            b.br(Flags::NONE, is_zero, (trap_blk, &[]), (ok_blk, &[]));

            b.begin(trap_blk);
            b.trap(7);

            b.begin(ok_blk);
            // Dominated block inherits `x != 0` assumption -> `icmp ne x, 0` folds to `1`.
            let still_nz = b.icmp(IntCond::Ne, x, c0_dup);
            let still_nz64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, still_nz);
            let out = b.binary(Op::Add, Flags::NONE, x, still_nz64);
            b.ret(&[out]);

            b.finish_verified().expect("assume(x != 0) LIR verifies")
        };

        let out = aegraph_optimize(func.view(), AegraphOpts::new(true), alloc)
            .expect("aegraph_optimize succeeds");
        let ov = out.func.view();
        verify_in(ov, alloc).expect("optimized assume IR verifies");

        // Causal proof: dead trap block, branch, and redundant zero checks are all eliminated.
        assert!(
            out.stats.branches_folded >= 1,
            "expected redundant zero-check branch folded: {:?}",
            out.stats
        );
        assert!(
            !(0..ov.len()).any(|i| ov.op(i) == Op::Trap),
            "dead trap block must be pruned after constant branch fold"
        );
        assert!(
            !(0..ov.len()).any(|i| ov.op(i) == Op::Br),
            "redundant zero-check branch must fold to Jump"
        );
        let icmp_count = (0..ov.len()).filter(|&i| ov.op(i) == Op::Icmp).count();
        assert_eq!(icmp_count, 1, "only the `icmp ne x, 0` feeding `Op::Assume` should remain");

        for xv in [1u64, 7, 42, u64::MAX] {
            let args = [Val::Int(u128::from(xv))];
            let before = eval::run_in(func.view(), &args, 10_000, alloc).expect("eval before");
            let after = eval::run_in(ov, &args, 10_000, alloc).expect("eval after");
            assert_eq!(after, before, "eval mismatch at x={xv}");
            let expected = u128::from(xv.wrapping_add(1));
            match &after {
                Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(expected)]),
                other => panic!("expected Returned, got {other:?}"),
            }
        }
        let ub_before = eval::run_in(func.view(), &[Val::Int(0)], 10_000, alloc).expect("eval ub before");
        let ub_after = eval::run_in(ov, &[Val::Int(0)], 10_000, alloc).expect("eval ub after");
        assert!(matches!(ub_before, Outcome::Undefined { .. }));
        assert!(matches!(ub_after, Outcome::Undefined { .. }));
    }

    #[test]
    fn aegraph_opt_diseq_distinct_non_zst_slots_and_zst_negative_control() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // 1. Positive control: distinct non-ZST stack slots, slot vs null (including ZST vs null),
        //    and deduplicated same-slot addresses all fold completely.
        let func = {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let s0 = b.slot(8, 3, SlotKind::Temp);
            let s1 = b.slot(8, 3, SlotKind::Temp);
            let z0 = b.slot(0, 0, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let p0 = b.slot_addr(s0);
            let p1 = b.slot_addr(s1);
            let p0_dup = b.slot_addr(s0);
            let pz0 = b.slot_addr(z0);
            let nullp = b.null();

            let eq_diff = b.icmp(IntCond::Eq, p0, p1); // 0
            let ne_diff = b.icmp(IntCond::Ne, p0, p1); // 1
            let eq_null = b.icmp(IntCond::Eq, p0, nullp); // 0
            let ne_null = b.icmp(IntCond::Ne, p0, nullp); // 1
            let eq_zst_null = b.icmp(IntCond::Eq, pz0, nullp); // 0
            let eq_same = b.icmp(IntCond::Eq, p0, p0_dup); // 1

            let b0 = b.convert(Op::Zext, Flags::NONE, Ty::I64, eq_diff);
            let b1 = b.convert(Op::Zext, Flags::NONE, Ty::I64, ne_diff);
            let b2 = b.convert(Op::Zext, Flags::NONE, Ty::I64, eq_null);
            let b3 = b.convert(Op::Zext, Flags::NONE, Ty::I64, ne_null);
            let b4 = b.convert(Op::Zext, Flags::NONE, Ty::I64, eq_zst_null);
            let b5 = b.convert(Op::Zext, Flags::NONE, Ty::I64, eq_same);

            let c1 = b.iconst(Ty::I64, 1);
            let c2 = b.iconst(Ty::I64, 2);
            let c3 = b.iconst(Ty::I64, 3);
            let c4 = b.iconst(Ty::I64, 4);
            let c5 = b.iconst(Ty::I64, 5);
            let s_1 = b.binary(Op::Shl, Flags::NONE, b1, c1);
            let s_2 = b.binary(Op::Shl, Flags::NONE, b2, c2);
            let s_3 = b.binary(Op::Shl, Flags::NONE, b3, c3);
            let s_4 = b.binary(Op::Shl, Flags::NONE, b4, c4);
            let s_5 = b.binary(Op::Shl, Flags::NONE, b5, c5);
            let o1 = b.binary(Op::Or, Flags::NONE, b0, s_1);
            let o2 = b.binary(Op::Or, Flags::NONE, o1, s_2);
            let o3 = b.binary(Op::Or, Flags::NONE, o2, s_3);
            let o4 = b.binary(Op::Or, Flags::NONE, o3, s_4);
            let res = b.binary(Op::Or, Flags::NONE, o4, s_5);
            b.ret(&[res]);
            b.finish_verified().expect("slot diseq LIR verifies")
        };

        let before = eval::run_in(func.view(), &[], 10_000, alloc).expect("eval before");
        let out = aegraph_optimize(func.view(), AegraphOpts::new(true), alloc)
            .expect("aegraph_optimize slot diseq succeeds");
        let ov = out.func.view();
        verify_in(ov, alloc).expect("optimized slot diseq IR verifies");
        let after = eval::run_in(ov, &[], 10_000, alloc).expect("eval after");
        assert_eq!(after, before);
        match &after {
            Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(0b10_1010u128)]),
            other => panic!("expected Returned(42), got {other:?}"),
        }
        assert!(
            !(0..ov.len()).any(|i| ov.op(i) == Op::Icmp),
            "every distinct non-ZST stack slot / null comparison must fold completely"
        );

        // 2. ZST negative control: two distinct ZST (`size == 0`) slots, or a ZST slot vs a
        //    non-ZST slot, may share an address and MUST NOT fold as disequal.
        let zst_fn = {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let z0 = b.slot(0, 0, SlotKind::Temp);
            let z1 = b.slot(0, 0, SlotKind::Temp);
            let s0 = b.slot(8, 3, SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let pz0 = b.slot_addr(z0);
            let pz1 = b.slot_addr(z1);
            let ps0 = b.slot_addr(s0);
            let cmp_zz = b.icmp(IntCond::Eq, pz0, pz1);
            let cmp_zs = b.icmp(IntCond::Eq, pz0, ps0);
            let b0 = b.convert(Op::Zext, Flags::NONE, Ty::I64, cmp_zz);
            let b1 = b.convert(Op::Zext, Flags::NONE, Ty::I64, cmp_zs);
            let c1 = b.iconst(Ty::I64, 1);
            let s_1 = b.binary(Op::Shl, Flags::NONE, b1, c1);
            let res = b.binary(Op::Or, Flags::NONE, b0, s_1);
            b.ret(&[res]);
            b.finish_verified().expect("ZST negative control LIR verifies")
        };

        // The LIR evaluator intentionally refuses comparing indeterminate ZST slot addresses:
        // both pre-opt and post-opt IR must preserve both `Op::Icmp`s (never folding to a const).
        assert!(
            eval::run_in(zst_fn.view(), &[], 10_000, alloc).is_err(),
            "ZST slot address comparison must remain indeterminate in eval before opt"
        );
        let zst_out = aegraph_optimize(zst_fn.view(), AegraphOpts::new(true), alloc)
            .expect("aegraph_optimize ZST negative control succeeds");
        let zv = zst_out.func.view();
        verify_in(zv, alloc).expect("optimized ZST negative control IR verifies");
        assert!(
            eval::run_in(zv, &[], 10_000, alloc).is_err(),
            "ZST slot address comparison must remain indeterminate in eval after opt"
        );
        let zst_icmps = (0..zv.len()).filter(|&i| zv.op(i) == Op::Icmp).count();
        assert_eq!(
            zst_icmps, 2,
            "ZST stack slot comparisons must not be folded as disequal, got {zst_icmps} icmps"
        );
    }
}
