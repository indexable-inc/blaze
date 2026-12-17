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
//!      dominator-scoped contextual `Op::Assume` and `Op::Br` edge equality/order overlays
//!      (`ScopedCtxEq`), sound dominator-scoped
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

use blaze_hash::{FixedState, OrderSet, OrderSetOpts};
use blaze_own::Alloc;
use crate::GuardedVec;

use super::{
    scratch_filled, scratch_vec,
    AlgebraicLawTable, SimplifyError,
    bce::{eval_const_range, implies},
};
use crate::{
    AlgebraicLaws, Block, Flags, FloatCond, Func, IntCond, Op, Scalar, Ty, View,
    arith::{self, low_u32},
    cfg::CfgAnalysis,
    func::{NONE, ParamKind, SigId},
    op::{ConstKind, Field, Layout, Res},
    verify::verify_in,
};

/// Plan for replacing 64-bit unsigned division `n / d` (`d >= 3`, non-power-of-2) with `umulh`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MagicUdiv64 {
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
fn compute_magic_udiv64(d: u64) -> Option<MagicUdiv64> {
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

/// Canonical e-class handle in the acyclic e-graph.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EClassId(pub u32);

impl EClassId {
    #[inline]
    fn idx(self) -> usize {
        u32_ix(self.0)
    }
}

/// Configuration for [`aegraph_optimize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AegraphOpts {
    /// Contract `fadd[contract](fmul[contract](a, b), c)` into native hardware `Op::Fma(a, b, c)`.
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
    /// Reachable branch/switch sites folded using a dominating predicate.
    pub contextual_branches_folded: u32,
    /// Reachable branches redirected away from a trap or unreachable successor.
    pub contextual_checks_eliminated: u32,
    /// Comparison and constant-expression rewrites enabled by scoped facts.
    pub contextual_equalities_rewritten: u32,
    /// Number of eligible branch-edge colors entered.
    pub colors_entered: u32,
    /// Maximum number of simultaneously active branch-edge colors.
    pub max_color_depth: u32,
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
#[derive(Debug)]
pub struct AegraphOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub stats: AegraphStats,
}

#[inline]
fn u32_ix(v: u32) -> usize {
    let Ok(i) = usize::try_from(v) else {
        return usize::MAX;
    };
    i
}

#[inline]
fn usize_u32(v: usize) -> u32 {
    let Ok(n) = u32::try_from(v) else {
        return u32::MAX;
    };
    n
}

#[inline]
fn pool_id(len: usize, offset: u32) -> Result<u32, SimplifyError> {
    // The largest record in any indexed pool fits in 64 bytes.
    if len >= u32_ix(NONE - offset).min((usize::MAX / 2) / 64) {
        return Err(SimplifyError::Refused { inst: 0, what: "aegraph index capacity" });
    }
    Ok(usize_u32(len) + offset)
}

const BAD_POOL: SimplifyError = SimplifyError::Refused { inst: 0, what: "invalid aegraph pool index" };
const BAD_BLOCK: SimplifyError = SimplifyError::Refused { inst: 0, what: "invalid aegraph block or depth" };

/// Keep the e-graph's scalar constant width check before folding raw IEEE bits.
#[inline]
fn float_const_bits(eg: &AeGraph<'_>, c: EClassId, ty: Ty) -> Option<u128> {
    let bits = eg.const_of(c)?;
    let limit = if ty.elem() == Scalar::F32 { u128::from(u32::MAX) } else { u128::from(u64::MAX) };
    (bits <= limit).then_some(bits)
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
    Some((bits, arith::mask(bits)))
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
pub(super) fn is_commutative(op: Op) -> bool {
    matches!(
        op,
        Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Umin | Op::Umax | Op::Smin | Op::Smax
    )
}

#[inline]
fn is_trap_free_div_rem(op: Op, cb: Option<u128>, mask: u128) -> bool {
    if matches!(op, Op::Sdiv | Op::Srem) {
        cb.is_some_and(|d| d != 0 && d != mask)
    } else if matches!(op, Op::Udiv | Op::Urem) {
        cb.is_some_and(|d| d != 0)
    } else {
        super::dce::removable(op)
    }
}

/// Hash-consing key for pure expressions in [`ScopedGvn`].
#[derive(Clone, Copy, PartialEq, Eq)]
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

    fn binary(op: Op, ty: Ty, a: EClassId, b: EClassId) -> Self {
        let (a, b) = if is_commutative(op) && a.0 > b.0 { (b, a) } else { (a, b) };
        Self { op: op.to_byte(), cond: 0, ty: ty.0, a: a.0, b: b.0, c: 0 }
    }

    #[inline]
    fn hash(self) -> u64 {
        let mut h = u64::from(self.op)
            | (u64::from(self.cond) << 8)
            | (u64::from(self.ty) << 16)
            | (u64::from(self.a) << 32);
        h = h.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h ^= u64::from(self.b) | (u64::from(self.c) << 32);
        // Avalanche both halves before truncating to the host's index width.
        h = (h ^ (h >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        h = (h ^ (h >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        h ^ (h >> 31)
    }
}

/// Dominator-scoped open-addressed hash-consing table with O(block-size) rollback.
struct ScopedGvn<'a> {
    keys: GuardedVec<'a, GvnKey>,
    vals: GuardedVec<'a, u32>,
    mask: usize,
    // Inserts never overwrite a binding. Reverse insertion order restores probe
    // chains by clearing each occupied slot, without copying its 16-byte key.
    undo: GuardedVec<'a, usize>,
}

impl<'a> ScopedGvn<'a> {
    fn new(hint_insts: usize, alloc: Alloc<'a>) -> Self {
        // At most two bindings per instruction (original and reduced form)
        // keep the active load at or below 2/3, even in a straight-line block.
        // This cache can stop accepting new keys when full. Restrict its
        // initial allocation to a representable power of two on narrow hosts.
        let limit = 1usize << (usize::BITS - 6);
        let cap = hint_insts.saturating_mul(3).min(limit).max(32).next_power_of_two();
        Self {
            keys: scratch_filled(cap, GvnKey::EMPTY, alloc),
            vals: scratch_filled(cap, NONE, alloc),
            mask: cap - 1,
            undo: scratch_vec(hint_insts.min(cap).max(32), alloc),
        }
    }

    #[inline]
    fn mark(&self) -> usize {
        self.undo.len()
    }

    #[inline]
    fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            if let Some(slot) = self.undo.pop() {
                if let Some(key) = self.keys.get_mut(slot) {
                    *key = GvnKey::EMPTY;
                }
                if let Some(value) = self.vals.get_mut(slot) {
                    *value = NONE;
                }
            }
        }
    }

    /// Return the existing class or the first free slot. A full table still
    /// permits a new class, just without interning it.
    #[inline]
    fn probe(&self, key: GvnKey) -> Result<EClassId, Option<usize>> {
        let hash = key.hash();
        let Ok(mask) = u64::try_from(self.mask) else { return Err(None) };
        let Ok(mut slot) = usize::try_from(hash & mask) else { return Err(None) };
        // An odd stride visits every slot in a power-of-two table. Independent
        // high bits keep colliding starts from forming a single linear cluster.
        let stride = u32_ix(super::trunc_u32(hash >> 32)) | 1;
        for _ in 0..=self.mask {
            let k = *self.keys.get(slot).ok_or(None::<usize>)?;
            if k == GvnKey::EMPTY {
                return Err(Some(slot));
            }
            if k == key {
                return Ok(EClassId(*self.vals.get(slot).ok_or(None::<usize>)?));
            }
            slot = slot.wrapping_add(stride) & self.mask;
        }
        Err(None)
    }

    #[inline]
    fn lookup(&self, key: GvnKey) -> Option<EClassId> {
        self.probe(key).ok()
    }

    fn lookup_color_unary(
        &self,
        key: GvnKey,
        ctx: &ScopedCtxEq<'_>,
        eg: &AeGraph<'_>,
    ) -> Option<EClassId> {
        ctx.aliases(EClassId(key.a), eg)
            .skip(1)
            .find_map(|alias| self.lookup(GvnKey { a: alias.0, ..key }))
    }

    /// An ancestor may have interned the expression before the active color equated its
    /// operands. Probe keys using the active aliases in the table of dominating definitions.
    fn lookup_color_binary(
        &self,
        op: Op,
        ty: Ty,
        a: EClassId,
        b: EClassId,
        ctx: &ScopedCtxEq<'_>,
        eg: &AeGraph<'_>,
    ) -> Option<EClassId> {
        for lhs in ctx.aliases(a, eg) {
            for rhs in ctx.aliases(b, eg) {
                if lhs != a || rhs != b {
                    if let Some(found) = self.lookup(GvnKey::binary(op, ty, lhs, rhs)) {
                        return Some(found);
                    }
                }
            }
        }
        None
    }

    /// Return (class, hit). No mutation of the table is possible between
    /// probing and filling a vacancy.
    #[inline]
    fn intern(
        &mut self,
        key: GvnKey,
        create: impl FnOnce() -> Result<EClassId, SimplifyError>,
    ) -> Result<(EClassId, bool), SimplifyError> {
        if key == GvnKey::EMPTY {
            return Ok((create()?, false));
        }
        let vacancy = match self.probe(key) {
            Ok(prev) => return Ok((prev, true)),
            Err(vacancy) => vacancy,
        };
        let val = create()?;
        if let Some(slot) = vacancy {
            self.bind(slot, key, val);
        }
        Ok((val, false))
    }

    #[inline]
    fn bind(&mut self, slot: usize, key: GvnKey, val: EClassId) {
        if let (Some(k), Some(v)) = (self.keys.get_mut(slot), self.vals.get_mut(slot)) {
            with alloc = self.undo.1 { self.undo.push(slot) };
            *k = key;
            *v = val.0;
        }
    }

    #[inline]
    fn insert(&mut self, key: GvnKey, val: EClassId) {
        if key != GvnKey::EMPTY {
            if let Err(Some(slot)) = self.probe(key) {
                self.bind(slot, key, val);
            }
        }
    }

    /// Pointers and scalar constants have no contextual operands or flags.
    fn intern_leaf(
        &mut self,
        key: GvnKey,
        value: Option<u128>,
        inst: u32,
        eg: &mut AeGraph<'a>,
        stats: &mut AegraphStats,
    ) -> Result<EClassId, SimplifyError> {
        let (class, hit) = self.intern(key, || {
            let c = eg.make_class(key.ty, inst, ENode::Orig(inst))?;
            if let Some(bits) = value {
                eg.set_const(c, bits)?;
            }
            Ok(c)
        })?;
        if hit {
            stats.cse_hits = stats.cse_hits.saturating_add(1);
            Ok(eg.find(class))
        } else {
            Ok(class)
        }
    }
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
    let left = view.op(ai).constant_kind();
    let right = view.op(bi).constant_kind();
    if left == ConstKind::Null || right == ConstKind::Null {
        return left == ConstKind::SlotAddr || right == ConstKind::SlotAddr;
    }
    if left != ConstKind::SlotAddr || right != ConstKind::SlotAddr {
        return false;
    }
    let Some(sa) = view.data.get(ai).copied() else { return false };
    let Some(sb) = view.data.get(bi).copied() else { return false };
    if sa == sb {
        return false;
    }
    let size_a = view.slots.get(u32_ix(sa)).map_or(0, |s| s.size);
    let size_b = view.slots.get(u32_ix(sb)).map_or(0, |s| s.size);
    size_a > 0 && size_b > 0
}

/// An active dominator scope. The root holds unconditional facts.
#[derive(Clone, Copy, PartialEq, Eq)]
struct ColorId(u32);

impl ColorId {
    const ROOT: Self = Self(0);
}

#[derive(Clone, Copy)]
struct ColorFrame {
    id: ColorId,
    parent: ColorId,
    fact_mark: usize,
    link_mark: usize,
    edge_depth: u32,
}

#[derive(Clone, Copy)]
struct ColorClass {
    parent: EClassId,
    rank: u8,
    rep: EClassId,
    constant: ConstId,
}

impl ColorClass {
    fn const_id(self, eg: &AeGraph<'_>) -> Option<ConstId> {
        if self.constant.0 != NONE { Some(self.constant) } else { eg.const_id(self.rep) }
    }
}

#[derive(Clone, Copy)]
struct ColorVersion {
    frame: ColorId,
    depth: u32,
    previous: u32,
    class: ColorClass,
}

const _: () = {
    assert!(core::mem::size_of::<ColorId>() == 4);
    assert!(core::mem::size_of::<ColorClass>() == 16);
    assert!(core::mem::size_of::<ColorVersion>() == 28);
};

#[derive(Clone, Copy)]
struct ColorRelation {
    cond: IntCond,
    a: EClassId,
    b: EClassId,
}

/// Sparse union-by-rank and predicate overlays on the shared base e-graph.
///
/// Class updates are versioned by dominator scope. A stale per-class version is skipped
/// by checking its color against the active frame at that depth. This makes exit a
/// constant-time frame pop, even when assumptions in the block made many updates.
struct ScopedCtxEq<'a> {
    active: ColorId,
    frames: GuardedVec<'a, ColorFrame>,
    heads: GuardedVec<'a, core::cell::Cell<u32>>,
    versions: GuardedVec<'a, ColorVersion>,
    relations: GuardedVec<'a, ColorRelation>,
    links: GuardedVec<'a, (EClassId, EClassId)>,
}

impl<'a> ScopedCtxEq<'a> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self {
            active: ColorId::ROOT,
            frames: scratch_vec(0, alloc),
            heads: scratch_vec(0, alloc),
            versions: scratch_vec(0, alloc),
            relations: scratch_vec(0, alloc),
            links: scratch_vec(0, alloc),
        }
    }

    fn enter(&mut self, block: u32, edge: bool) -> u32 {
        let id = ColorId(block);
        let edge_depth = self.frames.last().map_or(0, |f| f.edge_depth) + u32::from(edge);
        with alloc = self.frames.1 { self.frames.push(ColorFrame {
            id,
            parent: self.active,
            fact_mark: self.relations.len(),
            link_mark: self.links.len(),
            edge_depth,
        }) };
        self.active = id;
        edge_depth
    }

    fn exit(&mut self) {
        if let Some(frame) = self.frames.pop() {
            self.active = frame.parent;
            self.relations.truncate(frame.fact_mark);
            self.links.truncate(frame.link_mark);
        }
    }

    fn version(&self, class: EClassId) -> u32 {
        let Some(head) = self.heads.get(class.idx()) else { return NONE };
        let mut index = head.get();
        while let Some(version) = self.versions.get(u32_ix(index)) {
            if self.frames.get(u32_ix(version.depth)).is_some_and(|f| f.id == version.frame) {
                break;
            }
            index = version.previous;
        }
        // A popped scope can never become active again in the dominator DFS.
        head.set(index);
        index
    }

    fn class(&self, id: EClassId) -> ColorClass {
        self.versions.get(u32_ix(self.version(id))).map_or(
            ColorClass { parent: id, rank: 0, rep: id, constant: ConstId(NONE) },
            |v| v.class,
        )
    }

    fn update(&mut self, id: EClassId, class: ColorClass) -> Result<(), SimplifyError> {
        while self.heads.len() <= id.idx() {
            with alloc = self.heads.1 { self.heads.push(core::cell::Cell::new(NONE)) };
        }
        let previous = self.version(id);
        if let Some(version) = self.versions.get_mut(u32_ix(previous))
            .filter(|version| version.frame == self.active)
        {
            version.class = class;
            return Ok(());
        }
        let index = pool_id(self.versions.len(), 0)?;
        let depth = self.frames.len().checked_sub(1).ok_or(SimplifyError::Refused {
            inst: 0, what: "aegraph update without active color",
        })?;
        with alloc = self.versions.1 { self.versions.push(ColorVersion {
            frame: self.active,
            depth: pool_id(depth, 0)?,
            previous,
            class,
        }) };
        self.heads.get(id.idx()).ok_or(BAD_POOL)?.set(index);
        Ok(())
    }

    fn root(&self, eg: &AeGraph<'_>, x: EClassId) -> (EClassId, ColorClass) {
        let mut cur = eg.find_const(x);
        loop {
            let class = self.class(cur);
            if class.parent == cur {
                return (cur, class);
            }
            cur = class.parent;
        }
    }

    #[inline]
    fn rep_of(&self, x: EClassId, eg: &AeGraph<'_>) -> EClassId {
        eg.find_const(self.root(eg, x).1.rep)
    }

    #[inline]
    fn const_id(&self, x: EClassId, eg: &AeGraph<'_>) -> Option<ConstId> {
        let class = self.root(eg, x).1;
        class.const_id(eg)
    }

    #[inline]
    fn const_of(&self, x: EClassId, eg: &AeGraph<'_>) -> Option<u128> {
        self.const_id(x, eg).and_then(|id| eg.constant_bits(id))
    }

    fn set_truth(&mut self, x: EClassId, truth: bool, eg: &AeGraph<'_>) -> Result<(), SimplifyError> {
        let (root, mut class) = self.root(eg, x);
        if class.const_id(eg).is_none() {
            class.constant = ConstId(u32::from(truth));
            self.update(root, class)?;
        }
        Ok(())
    }

    fn union(&mut self, a: EClassId, b: EClassId, eg: &AeGraph<'_>) -> Result<(), SimplifyError> {
        let (ra, ca) = self.root(eg, a);
        let (rb, cb) = self.root(eg, b);
        if ra == rb {
            return Ok(());
        }
        let const_a = ca.const_id(eg);
        let const_b = cb.const_id(eg);
        if const_a.zip(const_b).is_some_and(|(a, b)| a != b) {
            return Ok(());
        }
        let (parent, mut parent_class, child, mut child_class) = if ca.rank >= cb.rank {
            (ra, ca, rb, cb)
        } else {
            (rb, cb, ra, ca)
        };
        child_class.parent = parent;
        if ca.rank == cb.rank {
            parent_class.rank = parent_class.rank.saturating_add(1);
        }
        // The earlier representative dominates both equality operands at the assertion site.
        let rep_a = eg.find_const(ca.rep);
        let rep_b = eg.find_const(cb.rep);
        parent_class.rep = match (eg.const_of(rep_a), eg.const_of(rep_b)) {
            (Some(_), None) => rep_a,
            (None, Some(_)) => rep_b,
            (None, None) | (Some(_), Some(_)) => {
                if rep_a.0 <= rep_b.0 { rep_a } else { rep_b }
            }
        };
        parent_class.constant = const_a.or(const_b).unwrap_or(ConstId(NONE));
        with alloc = self.links.1 { self.links.push((ca.rep, cb.rep)) };
        self.update(child, child_class)?;
        self.update(parent, parent_class)?;
        Ok(())
    }

    fn record_relation(&mut self, cond: IntCond, a: EClassId, b: EClassId) {
        with alloc = self.relations.1 { self.relations.push(ColorRelation { cond, a, b }) };
    }

    fn aliases<'b>(
        &'b self,
        rep: EClassId,
        eg: &'b AeGraph<'_>,
    ) -> impl Iterator<Item = EClassId> + 'b {
        core::iter::once(rep).chain(
            // Bound optional GVN probes before filtering. Otherwise unrelated
            // equalities force a full scope scan on every miss.
            self.links.iter().rev().take(8).copied()
                .flat_map(|(a, b)| [a, b])
                .filter(move |&alias| alias != rep && self.rep_of(alias, eg) == rep),
        )
    }

    fn proves_comparison(
        &self,
        eg: &AeGraph<'_>,
        cond: IntCond,
        a: EClassId,
        b: EClassId,
        width: Option<u32>,
    ) -> Option<bool> {
        let a = self.rep_of(a, eg);
        let b = self.rep_of(b, eg);
        let ca = self.const_of(a, eg);
        let cb = self.const_of(b, eg);
        let (cond, a, ca, b, cb) = if ca.is_some() && cb.is_none() {
            (cond.swap(), b, cb, a, ca)
        } else {
            (cond, a, ca, b, cb)
        };
        let same = |x, cx: Option<u128>, y, cy| {
            x == y || (cx.is_some() && cx == cy && eg.ty_of(x) == eg.ty_of(y))
        };
        // A miss only forgoes a fold. Probe a bounded window of nearby facts.
        for fact in self.relations.iter().rev().take(32) {
            let left = self.rep_of(fact.a, eg);
            let right = self.rep_of(fact.b, eg);
            let lc = self.const_of(left, eg);
            let rc = self.const_of(right, eg);
            let (fact_cond, other, other_const) = if same(a, ca, left, lc) {
                (fact.cond, right, rc)
            } else if same(a, ca, right, rc) {
                (fact.cond.swap(), left, lc)
            } else {
                continue;
            };
            if same(b, cb, other, other_const) {
                if let Some(result) = implies(fact_cond, cond) {
                    return Some(result);
                }
            }
            if let (Some(width), Some(fact_constant), Some(query_constant)) = (width, other_const, cb) {
                if let Some(result) = eval_const_range(fact_cond, fact_constant, cond, query_constant, width) {
                    return Some(result);
                }
            }
        }
        None
    }
}

/// If `idom_b` ends in `Op::Br(cond, then_blk, else_blk)` with distinct targets and `b` has
/// exactly one predecessor, returns `Some((cond, branch_truth))`.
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
    if dom.preds(b) != [idom_b] {
        return None;
    }
    Some((cond_raw, branch_truth))
}

/// Enters a dominator-scoped contextual fact (`cond_cls == truth`) from an `Op::Assume` or a
/// dominating `Op::Br` edge into the active color.
fn assert_contextual_fact<'a>(
    view: &View<'_>,
    eg: &AeGraph<'a>,
    inst_class: &[u32],
    cond_cls: EClassId,
    truth: bool,
    ctx_eq: &mut ScopedCtxEq<'a>,
    depth: u8,
) -> Result<(), SimplifyError> {
    if depth >= 4 {
        return Ok(());
    }
    let cond_root = eg.find_const(cond_cls);
    if eg.ty_of(cond_root) != Ty::I1.0 || ctx_eq.const_of(cond_root, eg).is_some() {
        return Ok(());
    }
    let cond_rep = ctx_eq.rep_of(cond_root, eg);
    ctx_eq.set_truth(cond_rep, truth, eg)?;

    // Unwrap structural boolean negations (`Not`, `Xor(_, 1)`, `Select(c, 0, 1)`).
    if let ClassShape::Not(inner) = eg.shape_of(cond_root) {
        assert_contextual_fact(
            view,
            eg,
            inst_class,
            inner,
            !truth,
            ctx_eq,
            depth.saturating_add(1),
        )?;
        return Ok(());
    }

    let owner = eg.class_owner.get(cond_root.idx()).copied().unwrap_or(NONE);
    if owner == NONE {
        return Ok(());
    }
    let ci = u32_ix(owner);
    let op = view.op(ci);
    let flags = Flags(view.flags.get(ci).copied().unwrap_or(0));
    if op.info().flags.meanings_only(flags).0 != 0 {
        return Ok(());
    }

    let resolve_const = |raw: u32| -> Option<EClassId> {
        let cid = inst_class.get(u32_ix(raw)).copied().unwrap_or(NONE);
        (cid != NONE).then(|| eg.find_const(EClassId(cid)))
    };

    match rewrite_and_cost(op).0 {
        Rewrite::Icmp => {
            let Some(at) = view.data.get(ci).copied().map(u32_ix) else { return Ok(()) };
            let Some((cond_word, raw_a, raw_b)) = extra_triple(view, at) else { return Ok(()) };
            let Some(icond) = IntCond::from_word(cond_word) else { return Ok(()) };
            let (Some(a0), Some(b0)) = (resolve_const(raw_a), resolve_const(raw_b)) else {
                return Ok(());
            };
            let op_ty = Ty(eg.ty_of(a0));
            if !op_ty.is_scalar() || !(op_ty.is_int() || op_ty.is_ptr()) || eg.ty_of(b0) != op_ty.0 {
                return Ok(());
            }
            let a = ctx_eq.rep_of(a0, eg);
            let b = ctx_eq.rep_of(b0, eg);
            let ca = ctx_eq.const_of(a, eg);
            let cb = ctx_eq.const_of(b, eg);
            let eff = if truth { icond } else { icond.invert() };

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
                IntCond::Eq | IntCond::Ne => {
                    let compared_bool = |constant: Option<u128>, operand| {
                        let bit = constant.filter(|&k| k <= 1)?;
                        Some((unwrap_i1(operand)?, (bit == 1) == (eff == IntCond::Eq)))
                    };
                    if let Some((inner, value)) = compared_bool(cb, a0).or_else(|| compared_bool(ca, b0)) {
                        assert_contextual_fact(view, eg, inst_class, inner, value, ctx_eq, depth.saturating_add(1))?;
                    }
                    if eff == IntCond::Eq {
                        ctx_eq.union(a, b, eg)?;
                    } else {
                        ctx_eq.record_relation(eff, a, b);
                    }
                }
                IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge
                | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => {
                    if op_ty.is_int() {
                        ctx_eq.record_relation(eff, a, b);
                    }
                }
            }
        }
        Rewrite::Not => {
            if let Some(inner) = view.data.get(ci).copied().and_then(resolve_const) {
                assert_contextual_fact(
                    view,
                    eg,
                    inst_class,
                    inner,
                    !truth,
                    ctx_eq,
                    depth.saturating_add(1),
                )?;
            }
        }
        Rewrite::Binary(BinaryRule::Xor) => {
            let pair = view.data.get(ci).and_then(|&at| extra_pair(view, u32_ix(at)))
                .and_then(|(ra, rb)| resolve_const(ra).zip(resolve_const(rb)));
            if let Some((a0, b0)) = pair {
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
                        depth.saturating_add(1),
                    )?;
                } else if ca == Some(1) {
                    assert_contextual_fact(
                        view,
                        eg,
                        inst_class,
                        b0,
                        !truth,
                        ctx_eq,
                        depth.saturating_add(1),
                    )?;
                }
            }
        }
        Rewrite::Binary(BinaryRule::And | BinaryRule::Or) => {
            if (op == Op::And) == truth {
                if let Some((ra, rb)) = view.data.get(ci).and_then(|&at| extra_pair(view, u32_ix(at))) {
                    for raw in [ra, rb] {
                        if let Some(inner) = resolve_const(raw) {
                            assert_contextual_fact(view, eg, inst_class, inner, truth, ctx_eq, depth.saturating_add(1))?;
                        }
                    }
                }
            }
        }
        Rewrite::Binary(BinaryRule::Add | BinaryRule::Sub | BinaryRule::Mul
            | BinaryRule::Shl | BinaryRule::Lshr | BinaryRule::ShiftRotate
            | BinaryRule::Udiv | BinaryRule::Urem | BinaryRule::Sdiv | BinaryRule::Srem
            | BinaryRule::MinMax | BinaryRule::Saturating)
        | Rewrite::Keep | Rewrite::Unary | Rewrite::Convert | Rewrite::PtrAdd
        | Rewrite::FromExposed | Rewrite::PtrAddr | Rewrite::Select | Rewrite::FloatUnary
        | Rewrite::FloatBinary | Rewrite::Fcmp => {}
    }
    Ok(())
}

/// Canonical scalar bits within one graph. Zero and one are immediate so a
/// branch can record either truth value through a shared graph reference.
/// Higher IDs index the append-only set from two. NONE denotes an unknown.
#[derive(Clone, Copy, PartialEq, Eq)]
struct ConstId(u32);

#[derive(Clone, Copy, PartialEq, Eq)]
struct DivId(u32);

/// Representative expression inside an e-class.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ENode {
    /// Original instruction from `view` (emitted with canonicalized operands and intersected flags).
    Orig(u32),
    /// Folded scalar integer constant `(ty, value masked to width)`.
    IntConst { ty: u16, val: ConstId },
    /// Folded IEEE constants retain their exact storage width.
    F32Const(u32),
    F64Const(u64),
    /// Rewritten unary op (`Neg`, `Not`, `Fneg`, `Fabs`).
    Unary { op: Op, ty: u16, a: EClassId },
    /// Rewritten binary op (`Add`, `Sub`, `Mul`, `And`, `Or`, `Xor`, `Shl`, `Lshr`, `Ashr`).
    Binary { op: Op, ty: u16, a: EClassId, b: EClassId },
    /// Hardware FMA contracted from `fadd[contract](fmul[contract](a, b), c)`.
    Fma { ty: u16, a: EClassId, b: EClassId, c: EClassId },
    /// Granlund–Montgomery magic 64-bit unsigned division / remainder (`is_rem`).
    MagicDiv64 { a: EClassId, plan: DivId, is_rem: bool },
}

/// Compact structural pattern tag on an e-class for O(1) inline reassociation and algebraic matching.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ClassShape {
    None,
    /// `base + c` modulo width (covers both `add(base, c)` and `sub(base, -c)`).
    AddConst { base: EClassId, c: ConstId },
    /// `base * c` modulo width.
    MulConst { base: EClassId, c: ConstId },
    /// `base & c`.
    AndConst { base: EClassId, c: ConstId },
    /// `base | c`.
    OrConst { base: EClassId, c: ConstId },
    /// `base ^ c`.
    XorConst { base: EClassId, c: ConstId },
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
    /// `from_exposed(x)`.
    IntToPtr(EClassId),
}

// Fma fills a four-byte header and three class IDs. Float constants stay inline.
const _: () = {
    assert!(core::mem::size_of::<GvnKey>() == 16);
    assert!(core::mem::size_of::<ConstId>() == 4);
    assert!(core::mem::size_of::<DivId>() == 4);
};

// mblaze lays out tags separately from the variant payload.
#[cfg(not(mblaze))]
const _: () = {
    assert!(core::mem::size_of::<ENode>() == 16);
    assert!(core::mem::size_of::<ClassShape>() == 12);
};

/// Flat acyclic e-graph with union-find e-classes and linked-list e-nodes per e-class.
struct AeGraph<'a> {
    uf_parent: GuardedVec<'a, u32>,
    class_head: GuardedVec<'a, u32>,
    class_ty: GuardedVec<'a, u16>,
    class_owner: GuardedVec<'a, u32>,
    // Byte keys keep the ordered set's hash + payload at 24 bytes without
    // u128 alignment padding. The type remains part of the node, not the key.
    constants: OrderSet<[u8; 16], FixedState, Alloc<'a>>,
    divisions: GuardedVec<'a, (u64, MagicUdiv64)>,
    class_const: GuardedVec<'a, ConstId>,
    class_shape: GuardedVec<'a, ClassShape>,
    best_node: GuardedVec<'a, u32>,
    best_cost: GuardedVec<'a, u32>,
    enodes: GuardedVec<'a, ENode>,
    enode_next: GuardedVec<'a, u32>,
}

impl<'a> AeGraph<'a> {
    fn new(hint_insts: usize, alloc: Alloc<'a>) -> Self {
        let cap = hint_insts.max(32).min((usize::MAX / 2) / 128);
        Self {
            uf_parent: scratch_vec(cap, alloc),
            class_head: scratch_vec(cap, alloc),
            class_ty: scratch_vec(cap, alloc),
            class_owner: scratch_vec(cap, alloc),
            constants: OrderSet::new(OrderSetOpts { hasher: FixedState, alloc, capacity: None }),
            divisions: scratch_vec(0, alloc),
            class_const: scratch_vec(cap, alloc),
            class_shape: scratch_vec(cap, alloc),
            best_node: scratch_vec(cap, alloc),
            best_cost: scratch_vec(cap, alloc),
            enodes: scratch_vec(cap.saturating_mul(2), alloc),
            enode_next: scratch_vec(cap.saturating_mul(2), alloc),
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
    fn make_class(&mut self, ty: u16, owner: u32, node: ENode) -> Result<EClassId, SimplifyError> {
        let id = EClassId(pool_id(self.uf_parent.len(), 0)?);
        with alloc = self.uf_parent.1 { self.uf_parent.push(id.0) };
        with alloc = self.class_head.1 { self.class_head.push(NONE) };
        with alloc = self.class_ty.1 { self.class_ty.push(ty) };
        with alloc = self.class_owner.1 { self.class_owner.push(owner) };
        with alloc = self.class_const.1 { self.class_const.push(ConstId(NONE)) };
        with alloc = self.class_shape.1 { self.class_shape.push(ClassShape::None) };
        with alloc = self.best_cost.1 { self.best_cost.push(u32::MAX) };
        self.add_enode(id, node)?;
        with alloc = self.best_node.1 { self.best_node.push(*self.class_head.get(id.idx()).ok_or(BAD_POOL)?) };
        Ok(id)
    }

    #[inline]
    fn best(&self, class: EClassId) -> ENode {
        self.best_node.get(class.idx())
            .and_then(|&index| self.enodes.get(u32_ix(index)))
            .copied()
            .unwrap_or(ENode::Orig(NONE))
    }

    #[inline]
    fn checked_best(&self, class: EClassId) -> Result<ENode, SimplifyError> {
        let node = self.best(class);
        if matches!(node, ENode::Orig(NONE)) {
            return Err(BAD_POOL);
        }
        Ok(node)
    }

    #[inline]
    fn intern_const(&mut self, value: u128) -> Result<ConstId, SimplifyError> {
        if value <= 1 {
            return Ok(ConstId(low_u32(value)));
        }
        let key = value.to_le_bytes();
        if let Some(index) = self.constants.get_index_of(&key) {
            return Ok(ConstId(usize_u32(index) + 2));
        }
        let id = pool_id(self.constants.len(), 2)?;
        self.constants.insert(key);
        Ok(ConstId(id))
    }

    #[inline]
    fn constant(&self, id: ConstId) -> u128 {
        if id.0 <= 1 {
            return u128::from(id.0);
        }
        // Zero is inline, so it unambiguously marks a missing pooled entry.
        self.constants.get_index(u32_ix(id.0 - 2)).copied().map_or(0, u128::from_le_bytes)
    }

    #[inline]
    fn constant_bits(&self, id: ConstId) -> Option<u128> {
        let bits = self.constant(id);
        (id.0 <= 1 || bits > 1).then_some(bits)
    }

    fn make_int_const(&mut self, ty: u16, owner: u32, value: u128) -> Result<EClassId, SimplifyError> {
        let val = self.intern_const(value)?;
        let c = self.make_class(ty, owner, ENode::IntConst { ty, val })?;
        *self.class_const.get_mut(c.idx()).ok_or(BAD_POOL)? = val;
        Ok(c)
    }

    #[inline]
    fn make_synth_int_const(&mut self, ty: u16, val: u128) -> Result<EClassId, SimplifyError> {
        let c = self.make_int_const(ty, NONE, val)?;
        if let Some(bc) = self.best_cost.get_mut(c.idx()) {
            *bc = 1;
        }
        Ok(c)
    }

    #[inline]
    fn add_enode(&mut self, class: EClassId, node: ENode) -> Result<(), SimplifyError> {
        let root = self.find(class);
        let head = *self.class_head.get(root.idx()).ok_or(BAD_POOL)?;
        let node_id = pool_id(self.enodes.len(), 0)?;
        with alloc = self.enodes.1 { self.enodes.push(node) };
        with alloc = self.enode_next.1 { self.enode_next.push(head) };
        *self.class_head.get_mut(root.idx()).ok_or(BAD_POOL)? = node_id;
        Ok(())
    }

    #[inline]
    fn set_const(&mut self, class: EClassId, val: u128) -> Result<(), SimplifyError> {
        let root = self.find(class);
        let id = self.intern_const(val)?;
        *self.class_const.get_mut(root.idx()).ok_or(BAD_POOL)? = id;
        Ok(())
    }

    fn add_division(&mut self, class: EClassId, a: EClassId, divisor: u64, plan: MagicUdiv64, is_rem: bool) -> Result<(), SimplifyError> {
        let id = pool_id(self.divisions.len(), 0)?;
        with alloc = self.divisions.1 { self.divisions.push((divisor, plan)) };
        self.add_enode(class, ENode::MagicDiv64 { a, plan: DivId(id), is_rem })?;
        Ok(())
    }

    #[inline]
    fn set_const_shape(&mut self, class: EClassId, value: u128, shape: impl FnOnce(ConstId) -> ClassShape) -> Result<(), SimplifyError> {
        let id = self.intern_const(value)?;
        self.set_shape(class, shape(id));
        Ok(())
    }

    #[inline]
    fn set_shape(&mut self, class: EClassId, shape: ClassShape) {
        let root = self.find(class);
        if let Some(slot) = self.class_shape.get_mut(root.idx()) {
            *slot = shape;
        }
    }

    #[inline]
    fn const_id(&self, class: EClassId) -> Option<ConstId> {
        let root = self.find_const(class);
        let id = *self.class_const.get(root.idx())?;
        (id.0 != NONE).then_some(id)
    }

    #[inline]
    fn const_of(&self, class: EClassId) -> Option<u128> {
        self.const_id(class).and_then(|id| self.constant_bits(id))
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
        if let Some(&child_const) = self.class_const.get(r_ch.idx()) {
            if let Some(dest) = self.class_const.get_mut(r_dom.idx()).filter(|id| id.0 == NONE) {
                *dest = child_const;
            }
        }
        r_dom
    }

    /// Single-pass bottom-up cost-based extraction over the strictly acyclic e-graph.
    ///
    /// Returns the number of strength reductions chosen over higher-cost originals.
    fn extract_best(&mut self, view: &View<'_>, inst_class: &[u32]) -> Result<u32, SimplifyError> {
        let num_classes = self.uf_parent.len();
        let mut strength_chosen = 0u32;

        for ci in 0..num_classes {
            let cid = EClassId(usize_u32(ci));
            if self.uf_parent.get(ci).copied().unwrap_or(NONE) != cid.0 {
                continue;
            }
            let mut cur_cost = u32::MAX;
            let mut best_idx = *self.best_node.get(ci).ok_or(BAD_POOL)?;
            let mut cur_best = *self.enodes.get(u32_ix(best_idx)).ok_or(BAD_POOL)?;
            let mut node_idx = *self.class_head.get(ci).ok_or(BAD_POOL)?;

            while node_idx != NONE {
                let node = *self.enodes.get(u32_ix(node_idx)).ok_or(BAD_POOL)?;
                let cost = self.node_cost(view, inst_class, node)?;
                // Prefer strictly lower cost; on tie, prefer constants, then `Orig`.
                let better = cost < cur_cost
                    || (cost == cur_cost
                        && matches!(node, ENode::IntConst { .. } | ENode::F32Const(_) | ENode::F64Const(_))
                        && !matches!(cur_best, ENode::IntConst { .. } | ENode::F32Const(_) | ENode::F64Const(_)));
                if better {
                    cur_cost = cost;
                    cur_best = node;
                    best_idx = node_idx;
                }
                node_idx = *self.enode_next.get(u32_ix(node_idx)).ok_or(BAD_POOL)?;
            }

            *self.best_node.get_mut(ci).ok_or(BAD_POOL)? = best_idx;
            *self.best_cost.get_mut(ci).ok_or(BAD_POOL)? = cur_cost;

            // Count strength reductions actually selected over their original higher-cost op.
            let owner = self.class_owner.get(ci).copied().unwrap_or(NONE);
            if owner != NONE {
                let orig_op = view.op(u32_ix(owner));
                let is_sr = matches!(
                    (orig_op, cur_best),
                    (Op::Mul, ENode::Binary { op: Op::Shl, .. } | ENode::Unary { op: Op::Neg, .. })
                    | (Op::Udiv, ENode::Binary { op: Op::Lshr, .. })
                    | (Op::Urem, ENode::Binary { op: Op::And, .. })
                    | (Op::Udiv | Op::Urem, ENode::MagicDiv64 { .. })
                );
                if is_sr {
                    strength_chosen = strength_chosen.saturating_add(1);
                }
            }
        }
        Ok(strength_chosen)
    }

    #[inline]
    fn class_tree_cost(&self, c: EClassId) -> u32 {
        let r = self.find_const(c);
        let cost = self.best_cost.get(r.idx()).copied().unwrap_or(0);
        if cost == u32::MAX { 0 } else { cost }
    }

    /// Hardware-calibrated node cost for bottom-up extraction (AArch64/x86-64 cycle-weighted).
    fn node_cost(&self, view: &View<'_>, inst_class: &[u32], node: ENode) -> Result<u32, SimplifyError> {
        Ok(match node {
            ENode::IntConst { .. } | ENode::F32Const(_) | ENode::F64Const(_) => 1,
            ENode::Unary { op, a, .. } => {
                let c_a = self.class_tree_cost(a);
                let op_c = rewrite_and_cost(op).1;
                op_c.saturating_add(c_a)
            }
            ENode::Binary { op, a, b, .. } => {
                let c_a = self.class_tree_cost(a);
                let c_b = self.class_tree_cost(b);
                let op_c = rewrite_and_cost(op).1;
                op_c.saturating_add(c_a).saturating_add(c_b)
            }
            ENode::Fma { a, b, c, .. } => {
                5u32.saturating_add(self.class_tree_cost(a))
                    .saturating_add(self.class_tree_cost(b))
                    .saturating_add(self.class_tree_cost(c))
            }
            ENode::MagicDiv64 { a, plan, is_rem } => {
                let base: u32 = match self.divisions.get(u32_ix(plan.0)).ok_or(BAD_POOL)?.1 {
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
                match op.constant_kind() {
                    ConstKind::Null | ConstKind::Uninit | ConstKind::SlotAddr
                    | ConstKind::FuncAddr | ConstKind::DataAddr | ConstKind::TlsAddr => 0,
                    ConstKind::Int | ConstKind::WideInt | ConstKind::Float
                    | ConstKind::WideFloat | ConstKind::Vector => 1,
                    ConstKind::None => {
                        // Include direct operand costs so shallower reassociations win.
                        let child_cost = |word: Option<&u32>| {
                            word.and_then(|&raw| inst_class.get(u32_ix(raw)))
                                .copied()
                                .filter(|&cc| cc != NONE)
                                .map_or(0, |cc| self.class_tree_cost(EClassId(cc)))
                        };
                        let mut cost = rewrite_and_cost(op).1;
                        match op.info().layout {
                            Layout::None => {}
                            Layout::Data(field) => {
                                if field == Field::Value {
                                    cost = cost.saturating_add(child_cost(view.data.get(i)));
                                }
                            }
                            Layout::Extra(fields) => {
                                if let Some(&at_raw) = view.data.get(i) {
                                    let mut at = u32_ix(at_raw);
                                    for &field in fields {
                                        match field {
                                            Field::Value => {
                                                cost = cost.saturating_add(child_cost(view.extra.get(at)));
                                            }
                                            Field::IntCond | Field::FloatCond | Field::Imm | Field::Offset => {}
                                            Field::Rmw | Field::Ref | Field::Sig | Field::Slot
                                            | Field::Intrinsic | Field::Asm | Field::Block | Field::Target
                                            | Field::Values | Field::Blocks | Field::Mask | Field::Const
                                            | Field::Cases => break,
                                        }
                                        at += 1;
                                    }
                                }
                            }
                        }
                        cost
                    }
                }
            }
        })
    }
}

/// Integer binary rewrites share one classification across folding, shape
/// recording, reassociation, and strength reduction.
#[derive(Clone, Copy, PartialEq, Eq)]
enum BinaryRule {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    ShiftRotate,
    Udiv,
    Urem,
    Sdiv,
    Srem,
    MinMax,
    Saturating,
}

enum Rewrite {
    Keep,
    Unary,
    Not,
    Binary(BinaryRule),
    Convert,
    PtrAdd,
    FromExposed,
    PtrAddr,
    Icmp,
    Select,
    FloatUnary,
    FloatBinary,
    Fcmp,
}

/// Classify each opcode once for insertion and extraction. A new opcode
/// needs an explicit rewrite policy and base cost.
#[inline]
const fn rewrite_and_cost(op: Op) -> (Rewrite, u32) {
    match op {
        Op::Param | Op::Null | Op::Uninit => (Rewrite::Keep, 0),
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst => (Rewrite::Keep, 1),
        Op::Neg => (Rewrite::Unary, 2),
        Op::Not => (Rewrite::Not, 2),
        Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => (Rewrite::Unary, 3),
        Op::Add => (Rewrite::Binary(BinaryRule::Add), 2),
        Op::Sub => (Rewrite::Binary(BinaryRule::Sub), 2),
        Op::Mul => (Rewrite::Binary(BinaryRule::Mul), 6),
        Op::And => (Rewrite::Binary(BinaryRule::And), 2),
        Op::Or => (Rewrite::Binary(BinaryRule::Or), 2),
        Op::Xor => (Rewrite::Binary(BinaryRule::Xor), 2),
        Op::Shl => (Rewrite::Binary(BinaryRule::Shl), 2),
        Op::Lshr => (Rewrite::Binary(BinaryRule::Lshr), 2),
        Op::Ashr | Op::Rotl | Op::Rotr => (Rewrite::Binary(BinaryRule::ShiftRotate), 2),
        Op::Udiv => (Rewrite::Binary(BinaryRule::Udiv), 20),
        Op::Urem => (Rewrite::Binary(BinaryRule::Urem), 20),
        Op::Sdiv => (Rewrite::Binary(BinaryRule::Sdiv), 20),
        Op::Srem => (Rewrite::Binary(BinaryRule::Srem), 20),
        Op::Umin | Op::Umax | Op::Smin | Op::Smax => (Rewrite::Binary(BinaryRule::MinMax), 3),
        Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat => (Rewrite::Binary(BinaryRule::Saturating), 4),
        Op::Zext | Op::Sext | Op::Trunc => (Rewrite::Convert, 2),
        Op::Icmp => (Rewrite::Icmp, 2),
        Op::Select => (Rewrite::Select, 2),
        Op::PtrAdd => (Rewrite::PtrAdd, 2),
        Op::FromExposed => (Rewrite::FromExposed, 2),
        Op::PtrAddr => (Rewrite::PtrAddr, 2),
        Op::Fneg | Op::Fabs => (Rewrite::FloatUnary, 2),
        Op::Sqrt => (Rewrite::FloatUnary, 14),
        Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround => (Rewrite::FloatUnary, 4),
        Op::Fadd | Op::Fsub | Op::Fmul | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
        | Op::Fcopysign => (Rewrite::FloatBinary, 4),
        Op::Fdiv => (Rewrite::FloatBinary, 14),
        Op::Fcmp => (Rewrite::Fcmp, 4),
        Op::Expose | Op::PtrWithAddr => (Rewrite::Keep, 2),
        Op::Fma => (Rewrite::Keep, 5),
        Op::Umulhi | Op::Smulhi => (Rewrite::Keep, 6),
        Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp
        | Op::SitoFp | Op::Bitcast | Op::Frem | Op::Fmuladd | Op::Freeze | Op::Assume
        | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead
        | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
        | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence
        | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd
        | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
        | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore
        | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic
        | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
        | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume
        | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr
        | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery
        | Op::DynAlloca | Op::StackSave | Op::StackRestore => (Rewrite::Keep, 4),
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

fn is_pure_call_or_intrinsic(view: &View<'_>, inst: usize) -> bool {
    if view.op(inst) == Op::TargetIntrinsic {
        return view.is_pure_target_intrinsic(inst);
    }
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
    let sig = view.sig(SigId(sig_raw));
    !sig.params
        .iter()
        .any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Sret))
}

/// Intern argument prefixes by exact equality. Only the call result is
/// dominator-scoped, so the ordinary GVN rollback handles sibling blocks.
fn pure_call_key(
    view: &View<'_>,
    eg: &AeGraph<'_>,
    inst_class: &[u32],
    inst: usize,
    ordered_pair: Option<[u32; 2]>,
    prefixes: &mut OrderSet<(u32, u32), FixedState, Alloc<'_>>,
) -> Result<Option<GvnKey>, SimplifyError> {
    let invalid = SimplifyError::Refused { inst, what: "malformed aegraph call operands" };
    // Intrinsic IDs bind both name and signature. Keep the opcode in the key
    // so an intrinsic can never alias a direct call with the same numeric ID.
    let ty = *view.tys.get(inst).ok_or(invalid)?;
    if Ty(ty) == Ty::NONE {
        return Ok(None);
    }
    let op = view.op(inst);
    let at = u32_ix(*view.data.get(inst).ok_or(invalid)?);
    let (callee, sig, count, start) = if op == Op::TargetIntrinsic {
        let (id, count) = extra_pair(view, at).ok_or(invalid)?;
        (id, NONE, count, at + 2)
    } else {
        let (callee, sig, count) = extra_triple(view, at).ok_or(invalid)?;
        (callee, sig, count, at + 3)
    };
    let end = start.checked_add(u32_ix(count)).ok_or(invalid)?;
    let args = match &ordered_pair {
        Some(pair) => pair.as_slice(),
        None => view.extra.get(start..end).ok_or(invalid)?,
    };
    let mut prefix = NONE;
    for &arg in args {
        let arg_ty = Ty(*view.tys.get(u32_ix(arg)).ok_or(invalid)?);
        if op == Op::Call && (!arg_ty.is_scalar() || arg_ty.is_ptr()) {
            return Ok(None);
        }
        let class = *inst_class.get(u32_ix(arg)).ok_or(invalid)?;
        if class == NONE {
            return Ok(None);
        }
        let root = eg.find_const(EClassId(class));
        let key = (prefix, root.0);
        if let Some(id) = prefixes.get_index_of(&key) {
            prefix = usize_u32(id);
        } else {
            prefix = pool_id(prefixes.len(), 0)?;
            prefixes.insert(key);
        }
    }
    Ok(Some(GvnKey {
        op: op.to_byte(),
        cond: 0,
        ty,
        a: callee,
        b: sig,
        c: prefix,
    }))
}

/// Both the local forwarding table and its frontier must see the same writes
/// and synchronization points.
enum MemoryAction {
    Read,
    Write,
    PureCall,
    Barrier,
    Other,
}

fn memory_action(view: &View<'_>, inst: usize) -> MemoryAction {
    let op = view.op(inst);
    if matches!(op, Op::Load | Op::Store) {
        if view.flags(inst).contains(Flags::VOLATILE) {
            MemoryAction::Barrier
        } else if op == Op::Load {
            MemoryAction::Read
        } else {
            MemoryAction::Write
        }
    } else if is_pure_call_or_intrinsic(view, inst) {
        MemoryAction::PureCall
    } else if op.may_clobber_memory() {
        MemoryAction::Barrier
    } else {
        MemoryAction::Other
    }
}

/// Compute the iterated dominance frontier deepest definitions first. Any
/// edge escaping a previously scanned subtree that could reach this root's
/// frontier was already marked by the deeper definition. Each block and
/// outgoing edge therefore needs only one visit.
fn memory_frontier<'a>(
    view: &View<'_>,
    dom: &CfgAnalysis<Alloc<'a>>,
    alloc: Alloc<'a>,
) -> Result<GuardedVec<'a, bool>, SimplifyError> {
    let blocks = view.blocks();
    let mut heads = scratch_filled(blocks, NONE, alloc);
    let mut next = scratch_filled(blocks, NONE, alloc);
    let mut scheduled = scratch_filled(blocks, false, alloc);
    for b in 0..blocks {
        let block = usize_u32(b);
        if dom.is_reachable(block) && view.block(Block(block)).any(|inst| {
            matches!(memory_action(view, inst), MemoryAction::Write | MemoryAction::Barrier)
        }) {
            let level = u32_ix(dom.dom_level(block));
            *next.get_mut(b).ok_or(BAD_BLOCK)? = *heads.get(level).ok_or(BAD_BLOCK)?;
            *heads.get_mut(level).ok_or(BAD_BLOCK)? = block;
            *scheduled.get_mut(b).ok_or(BAD_BLOCK)? = true;
        }
    }

    let mut in_idf = scratch_filled(blocks, false, alloc);
    let mut visited = scratch_filled(blocks, false, alloc);
    let mut stack = scratch_vec(0, alloc);
    for level in (0..blocks).rev() {
        while *heads.get(level).ok_or(BAD_BLOCK)? != NONE {
            let root = *heads.get(level).ok_or(BAD_BLOCK)?;
            *heads.get_mut(level).ok_or(BAD_BLOCK)? = *next.get(u32_ix(root)).ok_or(BAD_BLOCK)?;
            with alloc = alloc { stack.push(root) };
            while let Some(u) = stack.pop() {
                if *visited.get(u32_ix(u)).ok_or(BAD_BLOCK)? {
                    continue;
                }
                *visited.get_mut(u32_ix(u)).ok_or(BAD_BLOCK)? = true;
                for &succ in dom.succs(u) {
                    // The successor's immediate dominator dominates u.
                    // Only strictly dominated successors lie deeper than root.
                    let depth = u32_ix(dom.dom_level(succ));
                    if depth <= level {
                        let si = u32_ix(succ);
                        *in_idf.get_mut(si).ok_or(BAD_BLOCK)? = true;
                        if !*scheduled.get(si).ok_or(BAD_BLOCK)? {
                            *scheduled.get_mut(si).ok_or(BAD_BLOCK)? = true;
                            *next.get_mut(si).ok_or(BAD_BLOCK)? = *heads.get(depth).ok_or(BAD_BLOCK)?;
                            *heads.get_mut(depth).ok_or(BAD_BLOCK)? = succ;
                        }
                    }
                }
                with alloc = alloc { stack.extend_from_slice(dom.dom_children(u)) };
            }
        }
    }
    Ok(in_idf)
}

pub(super) fn unstable_values(view: &View<'_>) -> bool {
    // A resume substitutes new entry arguments. Ordinary dominance alone
    // cannot carry GVN keys or predicate facts across this boundary.
    // Unfrozen bits can differ at every use, so they cannot participate in
    // congruence, branch facts or memory forwarding as a single SSA value.
    // A load used only by Freeze may read unspecified bytes. Merging it
    // with an ordinary read on a conditional path, or pruning its last
    // Freeze, would require initialized bytes even on the other path.
    let has_uninit = view.ops.contains(&Op::Uninit.to_byte());
    let has_freeze = view.ops.contains(&Op::Freeze.to_byte());
    let unstable = (has_uninit || has_freeze) && (0..view.len()).any(|inst| {
        if view.op(inst) == Op::Freeze {
            return super::dce::frozen_load(view, inst).is_some();
        }
        if !has_uninit {
            return false;
        }
        let mut found = false;
        super::dce::for_each_use(view, inst, |raw| {
            found |= view.op(u32_ix(raw)) == Op::Uninit;
        });
        found
    });
    unstable || view.ops.contains(&Op::Suspend.to_byte())
}

/// Runs the single-pass Cranelift-style Acyclic E-Graph optimizer on `view`.
pub fn aegraph_optimize<'a>(
    view: View<'_>,
    opts: AegraphOpts,
    alloc: Alloc<'a>,
) -> Result<AegraphOutput<'a>, SimplifyError> {
    aegraph_optimize_with_laws(view, opts, AlgebraicLawTable::EMPTY, alloc)
}

/// Apply verified call laws in the caller's reference namespace. Fold in
/// original argument order before canonicalizing commutative GVN keys.
pub fn aegraph_optimize_with_laws<'a>(
    view: View<'_>,
    opts: AegraphOpts,
    laws: AlgebraicLawTable<'_>,
    alloc: Alloc<'a>,
) -> Result<AegraphOutput<'a>, SimplifyError> {
    if view.blocks() == 0 {
        return Err(SimplifyError::Refused { inst: 0, what: "a function with no blocks" });
    }
    let blocks = view.blocks();
    let len = view.len();
    let ptr_bits = view.head.ptr_bits;

    verify_in(view, alloc).map_err(SimplifyError::Verify)?;

    if unstable_values(&view) {
        let func = view.to_func_in(alloc);
        let count = usize_u32(len);
        let stats = AegraphStats { insts_before: count, insts_after: count, ..AegraphStats::default() };
        return Ok(AegraphOutput { func, stats });
    }

    // Allow the doubled DFS stack and the widest per-instruction scratch column.
    let limit = u32_ix(NONE).min(usize::MAX / 2 / 64);
    if len > limit || blocks > limit {
        return Err(SimplifyError::Refused { inst: 0, what: "aegraph input index capacity" });
    }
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
    let mut ctx_eq = ScopedCtxEq::new(alloc);
    // Contextually-known constant condition/scrutinee recorded at `Op::Br`/`Op::Switch` sites.
    let mut term_const = scratch_filled(len, ConstId(NONE), alloc);
    let mut contextual_value = scratch_filled(len, false, alloc);
    let mut contextual_term = scratch_filled(len, false, alloc);
    // Maps each original LIR instruction index -> its canonical e-class id (or `NONE` if unreachable).
    let mut inst_class: GuardedVec<'a, u32> = scratch_filled(len, NONE, alloc);
    // Intersected flags for deduplicated original instructions.
    let mut flags_and: GuardedVec<'a, u8> = scratch_filled(len, u8::MAX, alloc);
    // Whether an original instruction is forced-kept (e.g. non-forwarded load or trapping div/rem).
    let mut inst_kept: GuardedVec<'a, bool> = scratch_filled(len, true, alloc);
    // Whether an original `Udiv`/`Sdiv`/`Urem`/`Srem` was proven trap-free.
    let mut trap_free: GuardedVec<'a, bool> = scratch_filled(len, false, alloc);

    // Dominator-scoped memory forwarding state: `(ptr_cls, off, ty, align, range, val_cls)`.
    const MAX_MEM_FACTS: usize = 32;
    // Only ordinary loads consume forwarding facts. Stores without loads
    // still get their original e-class via the general memory barrier arm.
    let has_loads = view.ops.contains(&Op::Load.to_byte());
    let mut mem_known: GuardedVec<'a, (u32, i32, u16, u8, u32, u32)> =
        scratch_vec(if has_loads { MAX_MEM_FACTS } else { 0 }, alloc);
    let mut mem_saved: GuardedVec<'a, (u32, i32, u16, u8, u32, u32)> = scratch_vec(0, alloc);
    let mem_frontier = if has_loads && blocks > 1 {
        memory_frontier(&view, &dom, alloc)?
    } else {
        scratch_vec(0, alloc)
    };

    let mut prefixes = OrderSet::new(OrderSetOpts { hasher: FixedState, alloc, capacity: None });
    let mut reorder_calls = false;

    // Phase 1: Single linear dominator-tree preorder DFS with scoped GVN + contextual eq/diseq + inline rewrites.
    enum DomVisit {
        Enter(u32),
        Exit {
            gvn_mark: usize,
            mem_mark: usize,
        },
    }
    let mut dfs: GuardedVec<'a, DomVisit> = scratch_vec(blocks.saturating_mul(2), alloc);
    if dom.is_reachable(0) {
        with alloc = alloc { dfs.push(DomVisit::Enter(0)) };
    }

    while let Some(frame) = dfs.pop() {
        match frame {
            DomVisit::Exit { gvn_mark, mem_mark } => {
                gvn.rollback(gvn_mark);
                ctx_eq.exit();
                mem_known.clear();
                if let Some(saved) = mem_saved.get(mem_mark..) {
                    with alloc = alloc { mem_known.extend_from_slice(saved) };
                }
                mem_saved.truncate(mem_mark);
            }
            DomVisit::Enter(b) => {
                let gvn_mark = gvn.mark();
                let mem_mark = mem_saved.len();
                with alloc = alloc { mem_saved.extend_from_slice(&mem_known) };
                with alloc = alloc { dfs.push(DomVisit::Exit { gvn_mark, mem_mark }) };
                for &child in dom.dom_children(b).iter().rev() {
                    with alloc = alloc { dfs.push(DomVisit::Enter(child)) };
                }

                let idom_b = dom.idom(b);
                let edge = (b != 0 && idom_b != NONE && idom_b != b)
                    .then(|| dominating_br_edge_fact(&view, &dom, idom_b, b))
                    .flatten();
                let color_depth = ctx_eq.enter(b, edge.is_some());
                if let Some((br_cond, branch_truth)) = edge {
                    stats.colors_entered = stats.colors_entered.saturating_add(1);
                    stats.max_color_depth = stats.max_color_depth.max(color_depth);
                    if let Some(cond_cid) = inst_class.get(u32_ix(br_cond)).copied().filter(|&id| id != NONE) {
                        assert_contextual_fact(
                            &view, &eg, &inst_class, EClassId(cond_cid), branch_truth, &mut ctx_eq, 0,
                        )?;
                    }
                }

                // Entry starts empty. Every other visited block has a reachable idom.
                if mem_frontier.get(u32_ix(b)).copied().unwrap_or(false) {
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
                    match memory_action(&view, inst) {
                        MemoryAction::Read => {
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            let read = extra_pair(&view, u32_ix(*view.data.get(inst).ok_or(BAD_POOL)?)).and_then(|(ptr, off)| {
                                Some((resolve(&mut eg, &inst_class, ptr)?, off))
                            });
                            if let Some((ptr_cls, raw_off)) = read {
                                let off = i32::from_le_bytes(raw_off.to_le_bytes());
                                let mem_attrs = view.mem_attrs(inst);
                                let align = mem_attrs.map_or(0, |m| m.align);
                                let range_id = mem_attrs.map_or(0, |m| m.range);
                                // Preserve the first matching range, including wildcard range zero.
                                let mut hit = None;
                                for i in 0..MAX_MEM_FACTS {
                                    let Some(&(p, o, t, a, r, value)) = mem_known.get(i) else { break };
                                    if p == ptr_cls.0 && o == off && t == ty.0 && (r == 0 || r == range_id) {
                                        hit = Some((a, value));
                                        break;
                                    }
                                }
                                if let Some((prev_align, prev_val_cls)) = hit {
                                    let prev_root = eg.find(EClassId(prev_val_cls));
                                    eg.union_into(prev_root, c);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = prev_root.0;
                                    }
                                    if align <= prev_align {
                                        *inst_kept.get_mut(inst).ok_or(BAD_POOL)? = false;
                                    }
                                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                                } else if mem_known.len() < MAX_MEM_FACTS {
                                    with alloc = alloc { mem_known.push((ptr_cls.0, off, ty.0, align, range_id, c.0)) };
                                }
                            }
                            continue;
                        }
                        MemoryAction::Write if has_loads => {
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            mem_known.clear();
                            let write = extra_triple(&view, u32_ix(*view.data.get(inst).ok_or(BAD_POOL)?))
                                .and_then(|(val, ptr, off)| {
                                    let value = resolve(&mut eg, &inst_class, val)?;
                                    let address = resolve(&mut eg, &inst_class, ptr)?;
                                    Some((value, address, off, *view.tys.get(u32_ix(val))?))
                                });
                            if let Some((val_cls, ptr_cls, raw_off, val_ty)) = write {
                                let off = i32::from_le_bytes(raw_off.to_le_bytes());
                                let align = view.mem_attrs(inst).map_or(0, |m| m.align);
                                with alloc = alloc { mem_known.push((ptr_cls.0, off, val_ty, align, 0, val_cls.0)) };
                            }
                            continue;
                        }
                        MemoryAction::PureCall => {
                            // Register-only intrinsics are also safe to discard when unused.
                            if op == Op::TargetIntrinsic {
                                *inst_kept.get_mut(inst).ok_or(BAD_POOL)? = false;
                            }
                            let mut ordered_pair = None;
                            let verified = laws.binary(&view, inst);
                            if let Some((spec, _, [lhs, rhs])) = verified {
                                let a = resolve(&mut eg, &inst_class, lhs).ok_or(BAD_POOL)?;
                                let b = resolve(&mut eg, &inst_class, rhs).ok_or(BAD_POOL)?;
                                let proof = spec.laws();
                                let commutes = proof.contains(AlgebraicLaws::COMMUTATIVE);
                                let has_left = proof.contains(AlgebraicLaws::LEFT_IDENTITY)
                                    || (commutes && proof.contains(AlgebraicLaws::RIGHT_IDENTITY));
                                let has_right = proof.contains(AlgebraicLaws::RIGHT_IDENTITY)
                                    || (commutes && proof.contains(AlgebraicLaws::LEFT_IDENTITY));
                                let identity = |class| spec.identity_const().is_some_and(|e| {
                                    eg.const_of(class) == Some(u128::from(e))
                                });
                                let replacement = if has_left && identity(a) {
                                    Some(b)
                                } else if (has_right && identity(b))
                                    || (proof.contains(AlgebraicLaws::IDEMPOTENT) && a == b)
                                {
                                    Some(a)
                                } else {
                                    None
                                };
                                if let Some(class) = replacement {
                                    *inst_class.get_mut(inst).ok_or(BAD_POOL)? = class.0;
                                    *inst_kept.get_mut(inst).ok_or(BAD_POOL)? = false;
                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                    continue;
                                }
                                reorder_calls |= commutes || proof.contains(AlgebraicLaws::ASSOCIATIVE);
                                if commutes && a.0 > b.0 {
                                    ordered_pair = Some([rhs, lhs]);
                                }
                            }
                            // A proof for another target must not enable even
                            // exact-call CSE during law-driven simplification.
                            let key = if op == Op::Call && !laws.is_empty() && verified.is_none() {
                                None
                            } else {
                                pure_call_key(&view, &eg, &inst_class, inst, ordered_pair, &mut prefixes)?
                            };
                            if let Some(prev) = key.and_then(|key| gvn.lookup(key)) {
                                let prev_cls = eg.find(prev);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_cls.0;
                                }
                                if let Some(k) = inst_kept.get_mut(inst) {
                                    *k = false;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            if let Some(key) = key {
                                gvn.insert(key, c);
                            }
                            continue;
                        }
                        MemoryAction::Write | MemoryAction::Barrier => {
                            mem_known.clear();
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            continue;
                        }
                        MemoryAction::Other => {}
                    }

                    // Record dominator-scoped contextual assumptions (`Op::Assume`) immediately
                    // for subsequent ops in `b` and `b`'s subtree.
                    if op == Op::Assume {
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        if let Some(cond_cls) = view.data.get(inst).and_then(|&raw| resolve(&mut eg, &inst_class, raw)) {
                            assert_contextual_fact(
                                &view,
                                &eg,
                                &inst_class,
                                cond_cls,
                                true,
                                &mut ctx_eq,
                                0,
                            )?;
                        }
                        continue;
                    }
                    // Record contextually-known constant `Op::Br` / `Op::Switch` conditions so
                    // Phase 3 folds them to `Op::Jump` even when the condition is only constant
                    // inside the active dominator scope (from `Op::Assume` or a dominating branch).
                    if matches!(op, Op::Br | Op::Switch) {
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        let condition = view.data.get(inst)
                            .and_then(|&at| view.extra.get(u32_ix(at)))
                            .and_then(|&raw| {
                                let cls = resolve(&mut eg, &inst_class, raw)?;
                                Some((raw, cls, ctx_eq.const_id(cls, &eg)?))
                            });
                        if let Some((raw, cls, value)) = condition {
                            *term_const.get_mut(inst).ok_or(BAD_POOL)? = value;
                            *contextual_term.get_mut(inst).ok_or(BAD_POOL)? = eg.const_of(cls).is_none() || *contextual_value.get(u32_ix(raw)).ok_or(BAD_POOL)?;
                        }
                        continue;
                    }
                    // Deduplicate `Op::Null` and `Op::SlotAddr` so pointer comparisons see
                    // canonical allocation e-classes.
                    if op == Op::Null && ty == Ty::PTR {
                        let key = GvnKey {
                            op: Op::Null.to_byte(),
                            cond: 0,
                            ty: ty.0,
                            a: 0,
                            b: 0,
                            c: 0,
                        };
                        *inst_class.get_mut(inst).ok_or(BAD_POOL)? = gvn.intern_leaf(
                            key, None, inst_u32, &mut eg, &mut stats,
                        )?.0;
                        continue;
                    }
                    if let (Op::SlotAddr, Ty::PTR, Some(&slot_id)) = (op, ty, view.data.get(inst)) {
                        let key = GvnKey {
                            op: Op::SlotAddr.to_byte(),
                            cond: 0,
                            ty: ty.0,
                            a: slot_id,
                            b: 0,
                            c: 0,
                        };
                        *inst_class.get_mut(inst).ok_or(BAD_POOL)? = gvn.intern_leaf(
                            key, None, inst_u32, &mut eg, &mut stats,
                        )?.0;
                        continue;
                    }

                    // Constants: record exact bit value and deduplicate in scoped GVN.
                    if op == Op::Iconst {
                        if let Some((bits, _)) = scalar_int_bits(ty, ptr_bits) {
                            let val = arith::iconst_value(view.data.get(inst).copied().unwrap_or(0), bits);
                            if val <= u128::from(u64::MAX) {
                                let key = GvnKey {
                                    op: Op::Iconst.to_byte(),
                                    cond: 0,
                                    ty: ty.0,
                                    a: low_u32(val),
                                    b: low_u32(val >> 32),
                                    c: 0,
                                };
                                *inst_class.get_mut(inst).ok_or(BAD_POOL)? = gvn.intern_leaf(
                                    key, Some(val), inst_u32, &mut eg, &mut stats,
                                )?.0;
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            eg.set_const(c, val)?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            continue;
                        }
                    }
                    if op == Op::IconstWide {
                        if let (Some((bits, _)), Some(&at_raw)) = (scalar_int_bits(ty, ptr_bits), view.data.get(inst)) {
                            let at = u32_ix(at_raw);
                            let nw = u32_ix(ty.const_words());
                            if let Some(words) = view.extra.get(at..at + nw) {
                                let val = arith::wide_value(words, bits);
                                if val <= u128::from(u64::MAX) {
                                    let key = GvnKey {
                                        op: Op::Iconst.to_byte(),
                                        cond: 0,
                                        ty: ty.0,
                                        a: low_u32(val),
                                        b: low_u32(val >> 32),
                                        c: 0,
                                    };
                                    *inst_class.get_mut(inst).ok_or(BAD_POOL)? = gvn.intern_leaf(
                                        key, Some(val), inst_u32, &mut eg, &mut stats,
                                    )?.0;
                                    continue;
                                }
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                eg.set_const(c, val)?;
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
                        *inst_class.get_mut(inst).ok_or(BAD_POOL)? = gvn.intern_leaf(
                            key, Some(u128::from(bits)), inst_u32, &mut eg, &mut stats,
                        )?.0;
                        continue;
                    }
                    if op == Op::FconstWide && ty.is_scalar() && ty.is_float() && ty.const_words() == 2 {
                        if let Some((lo, hi)) = view.data.get(inst).and_then(|&at| extra_pair(&view, u32_ix(at))) {
                            let key = GvnKey { op: Op::FconstWide.to_byte(), cond: 0, ty: ty.0, a: lo, b: hi, c: 0 };
                            *inst_class.get_mut(inst).ok_or(BAD_POOL)? = gvn.intern_leaf(
                                key, Some(u128::from(lo) | (u128::from(hi) << 32)), inst_u32, &mut eg, &mut stats,
                            )?.0;
                            continue;
                        }
                    }

                    // Contraction permission belongs to the original operations.
                    // A strict multiply can share a class with a contractible one.
                    if opts.hardware_fma
                        && op == Op::Fadd
                        && ty.is_scalar()
                        && ty.is_float()
                        && flags.contains(Flags::CONTRACT)
                    {
                        let mut contract = |raw: u32, addend: u32| {
                            let mul = u32_ix(raw);
                            if view.op(mul) != Op::Fmul || !view.flags(mul).contains(Flags::CONTRACT) {
                                return None;
                            }
                            let product = resolve(&mut eg, &inst_class, raw)?;
                            let ClassShape::Fmul { a, b } = eg.shape_of(product) else { return None };
                            Some((a, b, resolve(&mut eg, &inst_class, addend)?))
                        };
                        let fma_ops = extra_pair(&view, u32_ix(*view.data.get(inst).ok_or(BAD_POOL)?))
                            .and_then(|(a, b)| contract(a, b).or_else(|| contract(b, a)));
                        if let Some((fa, fb, fc)) = fma_ops {
                            let key = GvnKey { op: 0xFE, cond: flags.0, ty: ty.0, a: fa.0, b: fb.0, c: fc.0 };
                            if let Some(prev) = gvn.lookup(key) {
                                let prev_root = eg.find(prev);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_root.0;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            eg.add_enode(c, ENode::Fma { ty: ty.0, a: fa, b: fb, c: fc })?;
                            gvn.insert(key, c);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                            stats.rewrites = stats.rewrites.saturating_add(1);
                            continue;
                        }
                    }

                    // Never rewrite or GVN instructions with meaning flags (volatile/atomic/fence).
                    if op.info().flags.meanings_only(flags).0 != 0 {
                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                        if let Some(slot) = inst_class.get_mut(inst) {
                            *slot = c.0;
                        }
                        continue;
                    }

                    // Pure SSA expression insertion + inline rewrite rules + scoped hash-consing GVN.
                    match rewrite_and_cost(op).0 {
                        Rewrite::Unary | Rewrite::Not => {
                            let Some((bits, mask)) = scalar_int_bits(ty, ptr_bits) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let Some(a_raw) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let a = ctx_eq.rep_of(a_raw, &eg);

                            // 1. Constant fold unary integer op (including contextually known constants).
                            if let Some(res) = ctx_eq.const_of(a, &eg)
                                .and_then(|ca| arith::unary(op, ca & mask, bits))
                            {
                                let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, res, &mut stats)?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }

                            // 2. Double-neg / double-not involution: `neg(neg(x)) -> x`, `not(not(x)) -> x`.
                            if let (Op::Neg, ClassShape::Neg(x)) | (Op::Not, ClassShape::Not(x)) = (op, eg.shape_of(a)) {
                                let r = eg.find(x);
                                let inner = ctx_eq.rep_of(r, &eg);
                                if let Some(cv) = ctx_eq.const_of(inner, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv, &mut stats)?;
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
                            let base_hit = gvn.lookup(GvnKey { a: a_raw.0, ..key });
                            if let Some(prev) = base_hit.or_else(|| {
                                (a != a_raw).then(|| gvn.lookup(key)).flatten()
                                    .or_else(|| gvn.lookup_color_unary(key, &ctx_eq, &eg))
                            }) {
                                let prev_root = eg.find(prev);
                                if let Some(cv) = ctx_eq.const_of(prev_root, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv, &mut stats)?;
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                if base_hit.is_some() {
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                }
                                note_contextual_rewrite(base_hit.is_none(), contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_root.0;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if op == Op::Neg {
                                eg.set_shape(c, ClassShape::Neg(a));
                            } else if op == Op::Not {
                                eg.set_shape(c, ClassShape::Not(a));
                            }
                            gvn.insert(key, c);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::Binary(rule) => {
                            let Some((bits, mask)) = scalar_int_bits(ty, ptr_bits) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let Some(&at_raw) = view.data.get(inst) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let Some((ra, rb)) = extra_pair(&view, u32_ix(at_raw)) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let (Some(a_raw), Some(b_raw)) =
                                (resolve(&mut eg, &inst_class, ra), resolve(&mut eg, &inst_class, rb))
                            else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let a = ctx_eq.rep_of(a_raw, &eg);
                            let b = ctx_eq.rep_of(b_raw, &eg);
                            let ca = ctx_eq.const_of(a, &eg);
                            let cb = ctx_eq.const_of(b, &eg);
                            let contextual_operands = a != a_raw
                                || b != b_raw
                                || ca != eg.const_of(a_raw)
                                || cb != eg.const_of(b_raw)
                                || *contextual_value.get(u32_ix(ra)).ok_or(BAD_POOL)?
                                || *contextual_value.get(u32_ix(rb)).ok_or(BAD_POOL)?;
                            let safe_div = is_trap_free_div_rem(op, cb.map(|v| v & mask), mask);
                            if safe_div && matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) {
                                if let Some(slot) = trap_free.get_mut(inst) {
                                    *slot = true;
                                }
                            }

                            // 1. Exact constant folding (never drops trapping div/rem).
                            if let (true, Some(va), Some(vb)) = (safe_div, ca, cb) {
                                if let Ok(res) = arith::binary(op, va & mask, vb & mask, bits) {
                                    note_contextual_rewrite(contextual_operands, contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, res, &mut stats)?;
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                            }

                            // 2. Inline algebraic identity & absorbing rules.
                            let mut folded_cls: Option<EClassId> = None;
                            let mut folded_const: Option<u128> = None;
                            match rule {
                                BinaryRule::Add => {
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
                                BinaryRule::Sub => {
                                    if cb == Some(0) {
                                        folded_cls = Some(a);
                                    } else if a == b {
                                        folded_const = Some(0);
                                    } else if let (Some(0), ClassShape::Neg(inner)) = (ca, eg.shape_of(b)) {
                                        let r = eg.find(inner);
                                        folded_cls = Some(ctx_eq.rep_of(r, &eg));
                                    }
                                }
                                BinaryRule::Mul => {
                                    if ca == Some(0) || cb == Some(0) {
                                        folded_const = Some(0);
                                    } else if cb == Some(1) {
                                        folded_cls = Some(a);
                                    } else if ca == Some(1) {
                                        folded_cls = Some(b);
                                    }
                                }
                                BinaryRule::And => {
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
                                BinaryRule::Or => {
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
                                BinaryRule::Xor => {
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
                                BinaryRule::Shl | BinaryRule::Lshr | BinaryRule::ShiftRotate => {
                                    if cb.is_some_and(|sh| sh % u128::from(bits) == 0) {
                                        folded_cls = Some(a);
                                    }
                                }
                                BinaryRule::Udiv => {
                                    if cb == Some(1) {
                                        folded_cls = Some(a);
                                    }
                                }
                                BinaryRule::Urem => {
                                    if cb == Some(1) {
                                        folded_const = Some(0);
                                    }
                                }
                                BinaryRule::Sdiv => {
                                    if cb == Some(1) && mask != 1 {
                                        folded_cls = Some(a);
                                    }
                                }
                                BinaryRule::Srem => {
                                    if cb == Some(1) && mask != 1 {
                                        folded_const = Some(0);
                                    }
                                }
                                BinaryRule::MinMax => {
                                    if a == b {
                                        folded_cls = Some(a);
                                    }
                                }
                                BinaryRule::Saturating => {}
                            }

                            if let Some(target) = folded_cls {
                                note_contextual_rewrite(contextual_operands, contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                if let Some(cv) = ctx_eq.const_of(target, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv, &mut stats)?;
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
                                note_contextual_rewrite(contextual_operands, contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cval, &mut stats)?;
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
                                rule,
                                ty.0,
                                bits,
                                mask,
                                inst_u32,
                                a,
                                b,
                                ca,
                                cb,
                                &mut stats,
                            )? {
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = reassoc_cls.0;
                                }
                                continue;
                            }

                            // Potentially trapping div/rem with non-constant/unsafe divisor: keep pinned, skip GVN.
                            if matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) && !safe_div {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }

                            // 4. Scoped hash-consing GVN lookup (commutative ops canonicalized by e-class id).
                            let key = GvnKey::binary(op, ty, a, b);
                            let base_key = GvnKey::binary(op, ty, a_raw, b_raw);
                            let base_hit = gvn.lookup(base_key);
                            if let Some(prev) = base_hit.or_else(|| {
                                (key != base_key)
                                    .then(|| gvn.lookup(key))
                                    .flatten()
                                    .or_else(|| gvn.lookup_color_binary(op, ty, a, b, &ctx_eq, &eg))
                            }) {
                                if base_hit.is_none() {
                                    stats.contextual_equalities_rewritten =
                                        stats.contextual_equalities_rewritten.saturating_add(1);
                                }
                                let prev_root = eg.find(prev);
                                if let Some(cv) = ctx_eq.const_of(prev_root, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv, &mut stats)?;
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    if safe_div && matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) {
                                        *inst_kept.get_mut(inst).ok_or(BAD_POOL)? = false;
                                    }
                                    continue;
                                }
                                if base_hit.is_some() {
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                }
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
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            gvn.insert(key, c);

                            // Record structural shape for downstream inline reassociation.
                            record_binary_shape(&mut eg, c, rule, bits, mask, a, b, ca, cb)?;

                            // Add lower-cost equivalent e-nodes directly into `c` for bottom-up extraction!
                            match rule {
                                BinaryRule::Mul => {
                                    let pow2_pair = cb
                                        .and_then(is_pow2_gt1)
                                        .map(|k| (a, k))
                                        .or_else(|| ca.and_then(is_pow2_gt1).map(|k| (b, k)));
                                    if let Some((base, k)) = pow2_pair.filter(|&(_, k)| k < bits) {
                                        let k_cls = lookup_or_synth_int_const(&mut eg, &gvn, ty.0, u128::from(k))?;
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
                                        eg.add_enode(c, ENode::Binary { op: Op::Shl, ty: ty.0, a: base, b: k_cls })?;
                                        eg.set_shape(c, ClassShape::ShlConst { base, k });
                                        gvn.insert(shl_key, c);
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
                                        eg.add_enode(c, ENode::Unary { op: Op::Neg, ty: ty.0, a: base })?;
                                        eg.set_shape(c, ClassShape::Neg(base));
                                        gvn.insert(neg_key, c);
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                    }
                                }
                                BinaryRule::Udiv => {
                                    if let Some(d) = cb {
                                        if let Some(k) = is_pow2_gt1(d).filter(|&k| k < bits) {
                                            let k_cls = lookup_or_synth_int_const(&mut eg, &gvn, ty.0, u128::from(k))?;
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
                                            eg.add_enode(c, ENode::Binary { op: Op::Lshr, ty: ty.0, a, b: k_cls })?;
                                            eg.set_shape(c, ClassShape::LshrConst { base: a, k });
                                            gvn.insert(lshr_key, c);
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                        } else if opts.magic_udiv64 && bits == 64 {
                                            if let Ok(d64) = u64::try_from(d) {
                                                if let Some(plan) = compute_magic_udiv64(d64) {
                                                    eg.add_division(c, a, d64, plan, false)?;
                                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                                }
                                            }
                                        }
                                    }
                                }
                                BinaryRule::Urem => {
                                    if let Some(d) = cb {
                                        if let Some(k) = is_pow2_gt1(d).filter(|&k| k < bits) {
                                            let m_val = d - 1;
                                            let m_cls = lookup_or_synth_int_const(&mut eg, &gvn, ty.0, m_val)?;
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
                                            eg.add_enode(c, ENode::Binary { op: Op::And, ty: ty.0, a, b: m_cls })?;
                                            eg.set_const_shape(c, m_val, |c| ClassShape::AndConst { base: a, c })?;
                                            gvn.insert(and_key, c);
                                            stats.rewrites = stats.rewrites.saturating_add(1);
                                        } else if opts.magic_udiv64 && bits == 64 {
                                            if let Ok(d64) = u64::try_from(d) {
                                                if let Some(plan) = compute_magic_udiv64(d64) {
                                                    eg.add_division(c, a, d64, plan, true)?;
                                                    stats.rewrites = stats.rewrites.saturating_add(1);
                                                }
                                            }
                                        }
                                    }
                                }
                                BinaryRule::Xor => {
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
                                        eg.add_enode(c, ENode::Unary { op: Op::Not, ty: ty.0, a: base })?;
                                        eg.set_shape(c, ClassShape::Not(base));
                                        gvn.insert(not_key, c);
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                    }
                                }
                                BinaryRule::Add | BinaryRule::Sub | BinaryRule::And | BinaryRule::Or
                                | BinaryRule::Shl | BinaryRule::Lshr | BinaryRule::ShiftRotate
                                | BinaryRule::Sdiv | BinaryRule::Srem | BinaryRule::MinMax
                                | BinaryRule::Saturating => {}
                            }

                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::Convert => {
                            let Some((bits, mask)) = scalar_int_bits(ty, ptr_bits) else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let Some(a_raw) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            else {
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            };
                            let a = ctx_eq.rep_of(a_raw, &eg);
                            let src_ty = Ty(eg.ty_of(a));
                            if src_ty == ty {
                                if let Some(cv) = ctx_eq.const_of(a, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv & mask, &mut stats)?;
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
                            if let (Op::Trunc, ClassShape::Ext { inner, .. }) = (op, eg.shape_of(a)) {
                                let r = eg.find(inner);
                                let inner_root = ctx_eq.rep_of(r, &eg);
                                if eg.ty_of(inner_root) == ty.0 {
                                    if let Some(cv) = ctx_eq.const_of(inner_root, &eg) {
                                        let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv & mask, &mut stats)?;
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
                            if let Some(res) = ctx_eq.const_of(a, &eg)
                                .zip(scalar_int_bits(src_ty, ptr_bits))
                                .and_then(|(ca, (src_bits, _))| arith::convert(op, ca, src_bits, bits))
                            {
                                let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, res, &mut stats)?;
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let key = GvnKey { op: op.to_byte(), cond: 0, ty: ty.0, a: a.0, b: 0, c: 0 };
                            let base_hit = gvn.lookup(GvnKey { a: a_raw.0, ..key });
                            if let Some(prev) = base_hit.or_else(|| {
                                (a != a_raw).then(|| gvn.lookup(key)).flatten()
                                    .or_else(|| gvn.lookup_color_unary(key, &ctx_eq, &eg))
                            }) {
                                let prev_root = eg.find(prev);
                                if let Some(cv) = ctx_eq.const_of(prev_root, &eg) {
                                    let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, cv & mask, &mut stats)?;
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                if base_hit.is_some() {
                                    intersect_owner_flags(&eg, prev_root, flags.0, &mut flags_and);
                                }
                                note_contextual_rewrite(base_hit.is_none(), contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = prev_root.0;
                                }
                                stats.cse_hits = stats.cse_hits.saturating_add(1);
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if op == Op::Zext {
                                eg.set_shape(c, ClassShape::Ext { inner: a, signed: false });
                            } else if op == Op::Sext {
                                eg.set_shape(c, ClassShape::Ext { inner: a, signed: true });
                            }
                            gvn.insert(key, c);
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::PtrAdd => {
                            let pair = view.data.get(inst)
                                .and_then(|&at| extra_pair(&view, u32_ix(at)))
                                .and_then(|(ra, rb)| {
                                    Some((resolve(&mut eg, &inst_class, ra)?, resolve(&mut eg, &inst_class, rb)?))
                                });
                            if let Some((a, b)) = pair {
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
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                gvn.insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::FromExposed => {
                            if let Some(a) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            {
                                // Equal addresses can carry different provenance, and `from_exposed`
                                // depends on prior `expose` side effects so it must not be CSE'd.
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                eg.set_shape(c, ClassShape::IntToPtr(a));
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        // Only the address read is pure. Expose must keep its provenance effect.
                        Rewrite::PtrAddr => {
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
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                gvn.insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::Icmp => {
                            let operands = view.data.get(inst)
                                .and_then(|&at| extra_triple(&view, u32_ix(at)))
                                .and_then(|(word, ra, rb)| {
                                    let cond = IntCond::from_word(word)?;
                                    let a = resolve(&mut eg, &inst_class, ra)?;
                                    let b = resolve(&mut eg, &inst_class, rb)?;
                                    Some((cond, ra, rb, a, b))
                                });
                            if let Some((cond, ra, rb, a_raw, b_raw)) = operands {
                                let op_ty = Ty(eg.ty_of(a_raw));
                                let a = ctx_eq.rep_of(a_raw, &eg);
                                let b = ctx_eq.rep_of(b_raw, &eg);
                                let ca = ctx_eq.const_of(a, &eg);
                                let cb = ctx_eq.const_of(b, &eg);
                                let int_bits = scalar_int_bits(op_ty, ptr_bits);
                                let contextual_operands = ca != eg.const_of(a_raw)
                                    || cb != eg.const_of(b_raw)
                                    || *contextual_value.get(u32_ix(ra)).ok_or(BAD_POOL)?
                                    || *contextual_value.get(u32_ix(rb)).ok_or(BAD_POOL)?;
                                if ty == Ty::I1 {
                                    // 1. Exact constant comparison fold (including contextually known constants).
                                    if let (Some(va), Some(vb), Some((op_bits, mask))) = (ca, cb, int_bits) {
                                        note_contextual_rewrite(contextual_operands, contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                        let truth = u128::from(arith::compare(cond, va & mask, vb & mask, op_bits));
                                        let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, truth, &mut stats)?;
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
                                        note_contextual_rewrite(a_raw != b_raw, contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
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
                                        let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, truth, &mut stats)?;
                                        if let Some(slot) = inst_class.get_mut(inst) {
                                            *slot = c.0;
                                        }
                                        stats.rewrites = stats.rewrites.saturating_add(1);
                                        continue;
                                    }
                                    // 3. Match exact, swapped or implied comparisons against edge facts.
                                    let width = int_bits.map(|(bits, _)| bits);
                                    let contextual_truth = if width.is_some()
                                        || (op_ty == Ty::PTR && matches!(cond, IntCond::Eq | IntCond::Ne))
                                    {
                                        ctx_eq.proves_comparison(&eg, cond, a, b, width)
                                    } else {
                                        None
                                    };
                                    let distinct_allocations = matches!(cond, IntCond::Eq | IntCond::Ne)
                                        && is_distinct_slot_or_null(&view, &eg, a, b);
                                    if let Some(truth) = contextual_truth
                                        .or_else(|| distinct_allocations.then_some(cond == IntCond::Ne))
                                    {
                                        let context_used = contextual_truth.is_some()
                                            || !is_distinct_slot_or_null(&view, &eg, a_raw, b_raw);
                                        note_contextual_rewrite(context_used, contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                        let truth = u128::from(truth);
                                        let c = register_folded_int(&mut eg, &mut gvn, ty.0, inst_u32, truth, &mut stats)?;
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
                                        IntCond::Eq | IntCond::Ne | IntCond::Ult | IntCond::Ule
                                        | IntCond::Ugt | IntCond::Uge | IntCond::Slt | IntCond::Sle
                                        | IntCond::Sgt | IntCond::Sge => None,
                                    };
                                    if let Some(inner) = bool_folded {
                                        let inner_rep = ctx_eq.rep_of(inner, &eg);
                                        if let Some(cv) = ctx_eq.const_of(inner_rep, &eg) {
                                            let context_used = contextual_operands || eg.const_of(inner) != Some(cv);
                                            note_contextual_rewrite(context_used, contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                            let c = register_folded_int(
                                                &mut eg,
                                                &mut gvn,
                                                ty.0,
                                                inst_u32,
                                                cv & 1,
                                                &mut stats,
                                            )?;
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
                                    let swap = match cond {
                                        IntCond::Eq | IntCond::Ne => a_gvn.0 > b_gvn.0,
                                        IntCond::Ugt | IntCond::Uge | IntCond::Sgt | IntCond::Sge => true,
                                        IntCond::Ult | IntCond::Ule | IntCond::Slt | IntCond::Sle => false,
                                    };
                                    let (ka, kb, kcond) = if swap {
                                        (b_gvn, a_gvn, cond.swap().byte())
                                    } else {
                                        (a_gvn, b_gvn, cond.byte())
                                    };
                                    let key = GvnKey { op: Op::Icmp.to_byte(), cond: kcond, ty: ty.0, a: ka.0, b: kb.0, c: 0 };
                                    if let Some(prev) = gvn.lookup(key) {
                                        let prev_root = eg.find(prev);
                                        if let Some(cv) = ctx_eq.const_of(prev_root, &eg) {
                                            let context_used = contextual_operands
                                                || a != a_raw || b != b_raw
                                                || eg.const_of(prev_root) != Some(cv);
                                            note_contextual_rewrite(context_used, contextual_value.get_mut(inst).ok_or(BAD_POOL)?, &mut stats);
                                            let c = register_folded_int(
                                                &mut eg,
                                                &mut gvn,
                                                ty.0,
                                                inst_u32,
                                                cv & 1,
                                                &mut stats,
                                            )?;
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
                                    let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                    gvn.insert(key, c);
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::Select => {
                            let operands = view.data.get(inst)
                                .and_then(|&at| extra_triple(&view, u32_ix(at)))
                                .and_then(|(rc, rt, rf)| {
                                    Some((
                                        resolve(&mut eg, &inst_class, rc)?,
                                        resolve(&mut eg, &inst_class, rt)?,
                                        resolve(&mut eg, &inst_class, rf)?,
                                    ))
                                });
                            if let Some((cond_raw_cls, t_raw_cls, f_raw_cls)) = operands {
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
                                    if let (true, Some(cv)) = (is_scalar_int, ctx_eq.const_of(t, &eg)) {
                                        let c = register_folded_int(
                                            &mut eg,
                                            &mut gvn,
                                            ty.0,
                                            inst_u32,
                                            cv,
                                            &mut stats,
                                        )?;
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
                                if let (true, Some(cv)) = (eg.ty_of(cond_c) == Ty::I1.0, ctx_eq.const_of(cond_c, &eg)) {
                                    let chosen = if (cv & 1) != 0 { t } else { f };
                                    if let (true, Some(cval)) = (is_scalar_int, ctx_eq.const_of(chosen, &eg)) {
                                        let c = register_folded_int(
                                            &mut eg,
                                            &mut gvn,
                                            ty.0,
                                            inst_u32,
                                            cval,
                                            &mut stats,
                                        )?;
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
                                        let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                        eg.add_enode(c, ENode::Unary { op: Op::Not, ty: ty.0, a: cond_c })?;
                                        eg.set_shape(c, ClassShape::Not(cond_c));
                                        gvn.insert(not_key, c);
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
                                    if let (true, Some(cv)) = (is_scalar_int, ctx_eq.const_of(prev_root, &eg)) {
                                        let c = register_folded_int(
                                            &mut eg,
                                            &mut gvn,
                                            ty.0,
                                            inst_u32,
                                            cv,
                                            &mut stats,
                                        )?;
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
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                gvn.insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::FloatUnary if ty.is_scalar() && ty.is_float() => {
                            if let Some(a) = view.data.get(inst).copied().and_then(|r| resolve(&mut eg, &inst_class, r))
                            {
                                // Exact IEEE-754 bit-exact unary float constant folding (`fneg`, `fabs`).
                                let folded = float_const_bits(&eg, a, ty)
                                    .and_then(|ca| arith::fold_float_unary(op, ty, ca));
                                if let Some(res) = folded {
                                    let c = register_folded_float(&mut eg, &mut gvn, ty, inst_u32, res, &mut stats)?;
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                // `fneg(fneg(x)) == x`.
                                if let (Op::Fneg, ClassShape::Fneg(inner)) = (op, eg.shape_of(a)) {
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
                                let canon_a = if let (Op::Fabs, ClassShape::Fneg(inner)) = (op, eg.shape_of(a)) {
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
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if op == Op::Fneg {
                                    eg.set_shape(c, ClassShape::Fneg(a));
                                } else if op == Op::Fabs {
                                    eg.set_shape(c, ClassShape::Fabs(canon_a));
                                }
                                gvn.insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::FloatBinary if ty.is_scalar() && ty.is_float() => {
                            let pair = extra_pair(&view, u32_ix(*view.data.get(inst).ok_or(BAD_POOL)?)).and_then(|(ra, rb)| {
                                Some((resolve(&mut eg, &inst_class, ra)?, resolve(&mut eg, &inst_class, rb)?))
                            });
                            if let Some((a, b)) = pair {
                                let folded = float_const_bits(&eg, a, ty)
                                    .zip(float_const_bits(&eg, b, ty))
                                    .filter(|_| matches!(op, Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv))
                                    .and_then(|(ca, cb)| arith::fold_float_binary(op, ty, ca, cb));
                                if let Some(res) = folded {
                                    let c = register_folded_float(&mut eg, &mut gvn, ty, inst_u32, res, &mut stats)?;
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
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                if op == Op::Fmul && flags.contains(Flags::CONTRACT) {
                                    eg.set_shape(c, ClassShape::Fmul { a, b });
                                }
                                gvn.insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::Fcmp => {
                            let operands = view.data.get(inst)
                                .and_then(|&at| extra_triple(&view, u32_ix(at)))
                                .and_then(|(word, ra, rb)| {
                                    let cond = FloatCond::from_word(word)?;
                                    let a = resolve(&mut eg, &inst_class, ra)?;
                                    let b = resolve(&mut eg, &inst_class, rb)?;
                                    Some((word, cond, a, b))
                                });
                            if let Some((cond_raw, cond, a, b)) = operands {
                                let op_ty = Ty(eg.ty_of(a));
                                let folded = if ty == Ty::I1 {
                                    float_const_bits(&eg, a, op_ty)
                                        .zip(float_const_bits(&eg, b, op_ty))
                                        .and_then(|(ca, cb)| arith::fold_float_cmp(cond, op_ty, ca, cb))
                                } else {
                                    None
                                };
                                if let Some(truth) = folded {
                                    let c = register_folded_int(
                                        &mut eg,
                                        &mut gvn,
                                        ty.0,
                                        inst_u32,
                                        u128::from(truth),
                                        &mut stats,
                                    )?;
                                    if let Some(slot) = inst_class.get_mut(inst) {
                                        *slot = c.0;
                                    }
                                    continue;
                                }
                                let [cond_u8, _, _, _] = cond_raw.to_le_bytes();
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
                                let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                                gvn.insert(key, c);
                                if let Some(slot) = inst_class.get_mut(inst) {
                                    *slot = c.0;
                                }
                                continue;
                            }
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
                            if let Some(slot) = inst_class.get_mut(inst) {
                                *slot = c.0;
                            }
                        }

                        Rewrite::Keep | Rewrite::FloatUnary | Rewrite::FloatBinary => {
                            let c = eg.make_class(ty.0, inst_u32, ENode::Orig(inst_u32))?;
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
    stats.strength_reductions = eg.extract_best(&view, &inst_class)?;

    // Phase 3: Constant-branch folding + liveness-guided single-pass SSA elaboration.
    let func = elaborate(
        &view,
        &eg,
        &inst_class,
        &term_const,
        &contextual_term,
        &flags_and,
        &inst_kept,
        &trap_free,
        &mut stats,
        alloc,
    )?;

    // GVN changes SSA order and use counts. Normalize the resulting single-use
    // trees here so identities and duplicate leaves fold before balancing.
    if let Some(scope) = laws.scope.filter(|_| reorder_calls) {
        // Extraction copied the reference column unchanged. Only a successful
        // lookup against the original view can set reorder_calls.
        let laws = laws.for_body(func.view(), scope.root, scope.bodies);
        if let Some((balanced, count)) = super::reassoc::try_reassociate_with_laws(func.view(), laws, alloc)? {
            stats.rewrites = stats.rewrites.saturating_add(count);
            stats.insts_after = usize_u32(balanced.ops.len());
            return Ok(AegraphOutput { func: balanced, stats });
        }
    }
    Ok(AegraphOutput { func, stats })
}

#[inline]
fn intersect_owner_flags(eg: &AeGraph<'_>, root: EClassId, flags: u8, flags_and: &mut [u8]) {
    let owner = eg.class_owner.get(root.idx()).copied().unwrap_or(NONE);
    if owner != NONE {
        if let Some(slot) = flags_and.get_mut(u32_ix(owner)) {
            *slot &= flags;
        }
    }
}

fn note_contextual_rewrite(used_color: bool, value: &mut bool, stats: &mut AegraphStats) {
    if used_color {
        *value = true;
        stats.contextual_equalities_rewritten =
            stats.contextual_equalities_rewritten.saturating_add(1);
    }
}

fn register_folded_int<'a>(
    eg: &mut AeGraph<'a>,
    gvn: &mut ScopedGvn<'a>,
    ty: u16,
    inst_u32: u32,
    val: u128,
    stats: &mut AegraphStats,
) -> Result<EClassId, SimplifyError> {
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
        let (class, hit) = gvn.intern(key, || eg.make_int_const(ty, inst_u32, val))?;
        if hit {
            stats.cse_hits = stats.cse_hits.saturating_add(1);
            return Ok(eg.find(class));
        }
        return Ok(class);
    }
    eg.make_int_const(ty, inst_u32, val)
}

fn register_folded_float<'a>(
    eg: &mut AeGraph<'a>,
    gvn: &mut ScopedGvn<'a>,
    ty: Ty,
    inst_u32: u32,
    bits: u128,
    stats: &mut AegraphStats,
) -> Result<EClassId, SimplifyError> {
    let Ok(bits) = u64::try_from(bits) else {
        return Err(SimplifyError::Refused {
            inst: u32_ix(inst_u32),
            what: "aegraph float constant exceeds 64 bits",
        });
    };
    let (op, node) = match ty.elem() {
        Scalar::F32 => {
            let Ok(narrow) = u32::try_from(bits) else {
                return Err(SimplifyError::Refused {
                    inst: u32_ix(inst_u32),
                    what: "aegraph f32 constant exceeds 32 bits",
                });
            };
            (Op::Fconst, ENode::F32Const(narrow))
        }
        Scalar::F64 => (Op::FconstWide, ENode::F64Const(bits)),
        Scalar::None | Scalar::I1 | Scalar::I8 | Scalar::I16 | Scalar::I32
        | Scalar::I64 | Scalar::I128 | Scalar::F16 | Scalar::F128 | Scalar::Ptr
        | Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => {
            return Err(SimplifyError::Refused {
                inst: u32_ix(inst_u32),
                what: "unsupported aegraph folded float width",
            });
        }
    };
    stats.constants_folded = stats.constants_folded.saturating_add(1);
    let key = GvnKey {
        op: op.to_byte(),
        cond: 0,
        ty: ty.0,
        a: low_u32(u128::from(bits)),
        b: low_u32(u128::from(bits >> 32)),
        c: 0,
    };
    let (class, hit) = gvn.intern(key, || {
        let c = eg.make_class(ty.0, inst_u32, node)?;
        eg.set_const(c, u128::from(bits))?;
        Ok(c)
    })?;
    if hit {
        stats.cse_hits = stats.cse_hits.saturating_add(1);
        return Ok(eg.find(class));
    }
    Ok(class)
}

#[expect(
    clippy::too_many_arguments,
    reason = "hot-path e-class algebraic shape recorder taking split scalar operand components"
)]
fn record_binary_shape(
    eg: &mut AeGraph<'_>,
    class: EClassId,
    rule: BinaryRule,
    bits: u32,
    mask: u128,
    a: EClassId,
    b: EClassId,
    ca: Option<u128>,
    cb: Option<u128>,
) -> Result<(), SimplifyError> {
    match rule {
        BinaryRule::Add => {
            if let Some(c) = cb {
                eg.set_const_shape(class, c & mask, |c| ClassShape::AddConst { base: a, c })?;
            } else if let Some(c) = ca {
                eg.set_const_shape(class, c & mask, |c| ClassShape::AddConst { base: b, c })?;
            }
        }
        BinaryRule::Sub => {
            if let Some(c) = cb {
                eg.set_const_shape(class, c.wrapping_neg() & mask, |c| ClassShape::AddConst { base: a, c })?;
            }
        }
        BinaryRule::Mul => {
            if let Some(c) = cb {
                eg.set_const_shape(class, c & mask, |c| ClassShape::MulConst { base: a, c })?;
            } else if let Some(c) = ca {
                eg.set_const_shape(class, c & mask, |c| ClassShape::MulConst { base: b, c })?;
            }
        }
        BinaryRule::And => {
            if let Some(c) = cb {
                eg.set_const_shape(class, c & mask, |c| ClassShape::AndConst { base: a, c })?;
            } else if let Some(c) = ca {
                eg.set_const_shape(class, c & mask, |c| ClassShape::AndConst { base: b, c })?;
            }
        }
        BinaryRule::Or => {
            if let Some(c) = cb {
                eg.set_const_shape(class, c & mask, |c| ClassShape::OrConst { base: a, c })?;
            } else if let Some(c) = ca {
                eg.set_const_shape(class, c & mask, |c| ClassShape::OrConst { base: b, c })?;
            }
        }
        BinaryRule::Xor => {
            if let Some(c) = cb {
                eg.set_const_shape(class, c & mask, |c| ClassShape::XorConst { base: a, c })?;
            } else if let Some(c) = ca {
                eg.set_const_shape(class, c & mask, |c| ClassShape::XorConst { base: b, c })?;
            }
        }
        BinaryRule::Shl => {
            if let Some(sh) = cb {
                let k = low_u32(sh % u128::from(bits));
                if k > 0 && k < bits {
                    eg.set_shape(class, ClassShape::ShlConst { base: a, k });
                }
            }
        }
        BinaryRule::Lshr => {
            if let Some(sh) = cb {
                let k = low_u32(sh % u128::from(bits));
                if k > 0 && k < bits {
                    eg.set_shape(class, ClassShape::LshrConst { base: a, k });
                }
            }
        }
        BinaryRule::ShiftRotate | BinaryRule::Udiv | BinaryRule::Urem
        | BinaryRule::Sdiv | BinaryRule::Srem | BinaryRule::MinMax
        | BinaryRule::Saturating => {}
    }
    Ok(())
}

/// Fires inline associative constant reassociation & shift-chaining rules:
/// - `(x + c1) + c2 -> x + (c1 + c2)` (and `sub` variants, collapsing to `x` if combined == 0)
/// - `(x * c1) * c2 -> x * (c1 * c2)` (chaining into `0`, `x`, `neg(x)`, or `shl(x, k)`)
/// - `(x & c1) & c2 -> x & (c1 & c2)`, `(x | c1) | c2`, `(x ^ c1) ^ c2`
/// - `shl(shl(x, k1), k2) -> shl(x, k1 + k2)` and `lshr(lshr(x, k1), k2) -> lshr(x, k1 + k2)`
#[expect(
    clippy::too_many_arguments,
    reason = "hot-path inline reassociation taking split e-graph, GVN, scalar type, operand classes, and constants"
)]
fn try_inline_reassoc<'a>(
    eg: &mut AeGraph<'a>,
    gvn: &mut ScopedGvn<'a>,
    rule: BinaryRule,
    ty: u16,
    bits: u32,
    mask: u128,
    inst_u32: u32,
    a: EClassId,
    b: EClassId,
    ca: Option<u128>,
    cb: Option<u128>,
    stats: &mut AegraphStats,
) -> Result<Option<EClassId>, SimplifyError> {
    Ok(match rule {
        BinaryRule::Add | BinaryRule::Sub => {
            let (base, c1, c2) = if rule == BinaryRule::Add {
                if let (Some(k2), ClassShape::AddConst { base, c: k1 }) = (cb, eg.shape_of(a)) {
                    (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
                } else if let (Some(k2), ClassShape::AddConst { base, c: k1 }) = (ca, eg.shape_of(b)) {
                    (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
                } else {
                    return Ok(None);
                }
            } else if let (Some(k2), ClassShape::AddConst { base, c: k1 }) = (cb, eg.shape_of(a)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2.wrapping_neg() & mask)
            } else {
                return Ok(None);
            };
            let combined = c1.wrapping_add(c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == 0 {
                return Ok(Some(base));
            }
            let c_cls = lookup_or_synth_int_const(eg, gvn, ty, combined)?;
            let (ka, kb) = if base.0 > c_cls.0 { (c_cls, base) } else { (base, c_cls) };
            let key = GvnKey { op: Op::Add.to_byte(), cond: 0, ty, a: ka.0, b: kb.0, c: 0 };
            if let Some(prev) = gvn.lookup(key) {
                stats.cse_hits = stats.cse_hits.saturating_add(1);
                return Ok(Some(eg.find(prev)));
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32))?;
            eg.add_enode(c, ENode::Binary { op: Op::Add, ty, a: base, b: c_cls })?;
            eg.set_const_shape(c, combined, |c| ClassShape::AddConst { base, c })?;
            gvn.insert(key, c);
            Some(c)
        }

        BinaryRule::Mul => {
            let (base, c1, c2) = if let (Some(k2), ClassShape::MulConst { base, c: k1 }) = (cb, eg.shape_of(a)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
            } else if let (Some(k2), ClassShape::MulConst { base, c: k1 }) = (ca, eg.shape_of(b)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
            } else {
                return Ok(None);
            };
            let combined = c1.wrapping_mul(c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == 0 {
                return Ok(Some(register_folded_int(eg, gvn, ty, inst_u32, 0, stats)?));
            }
            if combined == 1 {
                return Ok(Some(base));
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32))?;
            if let Some(k) = is_pow2_gt1(combined).filter(|&k| k < bits) {
                let k_cls = eg.make_synth_int_const(ty, u128::from(k))?;
                eg.add_enode(c, ENode::Binary { op: Op::Shl, ty, a: base, b: k_cls })?;
                eg.set_shape(c, ClassShape::ShlConst { base, k });
            } else if combined == mask {
                eg.add_enode(c, ENode::Unary { op: Op::Neg, ty, a: base })?;
                eg.set_shape(c, ClassShape::Neg(base));
            } else {
                let k_cls = lookup_or_synth_int_const(eg, gvn, ty, combined)?;
                eg.add_enode(c, ENode::Binary { op: Op::Mul, ty, a: base, b: k_cls })?;
                eg.set_const_shape(c, combined, |c| ClassShape::MulConst { base, c })?;
            }
            Some(c)
        }

        BinaryRule::And => {
            let (base, c1, c2) = if let (Some(k2), ClassShape::AndConst { base, c: k1 }) = (cb, eg.shape_of(a)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
            } else if let (Some(k2), ClassShape::AndConst { base, c: k1 }) = (ca, eg.shape_of(b)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
            } else {
                return Ok(None);
            };
            let combined = (c1 & c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == 0 {
                return Ok(Some(register_folded_int(eg, gvn, ty, inst_u32, 0, stats)?));
            }
            if combined == mask {
                return Ok(Some(base));
            }
            let k_cls = lookup_or_synth_int_const(eg, gvn, ty, combined)?;
            let (ka, kb) = if base.0 > k_cls.0 { (k_cls, base) } else { (base, k_cls) };
            let key = GvnKey { op: Op::And.to_byte(), cond: 0, ty, a: ka.0, b: kb.0, c: 0 };
            if let Some(prev) = gvn.lookup(key) {
                stats.cse_hits = stats.cse_hits.saturating_add(1);
                return Ok(Some(eg.find(prev)));
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32))?;
            eg.add_enode(c, ENode::Binary { op: Op::And, ty, a: base, b: k_cls })?;
            eg.set_const_shape(c, combined, |c| ClassShape::AndConst { base, c })?;
            gvn.insert(key, c);
            Some(c)
        }

        BinaryRule::Or => {
            let (base, c1, c2) = if let (Some(k2), ClassShape::OrConst { base, c: k1 }) = (cb, eg.shape_of(a)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
            } else if let (Some(k2), ClassShape::OrConst { base, c: k1 }) = (ca, eg.shape_of(b)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
            } else {
                return Ok(None);
            };
            let combined = (c1 | c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == mask {
                return Ok(Some(register_folded_int(eg, gvn, ty, inst_u32, mask, stats)?));
            }
            if combined == 0 {
                return Ok(Some(base));
            }
            let k_cls = lookup_or_synth_int_const(eg, gvn, ty, combined)?;
            let (ka, kb) = if base.0 > k_cls.0 { (k_cls, base) } else { (base, k_cls) };
            let key = GvnKey { op: Op::Or.to_byte(), cond: 0, ty, a: ka.0, b: kb.0, c: 0 };
            if let Some(prev) = gvn.lookup(key) {
                stats.cse_hits = stats.cse_hits.saturating_add(1);
                return Ok(Some(eg.find(prev)));
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32))?;
            eg.add_enode(c, ENode::Binary { op: Op::Or, ty, a: base, b: k_cls })?;
            eg.set_const_shape(c, combined, |c| ClassShape::OrConst { base, c })?;
            gvn.insert(key, c);
            Some(c)
        }

        BinaryRule::Xor => {
            let (base, c1, c2) = if let (Some(k2), ClassShape::XorConst { base, c: k1 }) = (cb, eg.shape_of(a)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
            } else if let (Some(k2), ClassShape::XorConst { base, c: k1 }) = (ca, eg.shape_of(b)) {
                (eg.find(base), eg.constant_bits(k1).ok_or(BAD_POOL)?, k2)
            } else {
                return Ok(None);
            };
            let combined = (c1 ^ c2) & mask;
            stats.rewrites = stats.rewrites.saturating_add(1);
            if combined == 0 {
                return Ok(Some(base));
            }
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32))?;
            if combined == mask {
                eg.add_enode(c, ENode::Unary { op: Op::Not, ty, a: base })?;
                eg.set_shape(c, ClassShape::Not(base));
            } else {
                let k_cls = lookup_or_synth_int_const(eg, gvn, ty, combined)?;
                let (ka, kb) = if base.0 > k_cls.0 { (k_cls, base) } else { (base, k_cls) };
                let key = GvnKey { op: Op::Xor.to_byte(), cond: 0, ty, a: ka.0, b: kb.0, c: 0 };
                if let Some(prev) = gvn.lookup(key) {
                    stats.cse_hits = stats.cse_hits.saturating_add(1);
                    return Ok(Some(eg.find(prev)));
                }
                eg.add_enode(c, ENode::Binary { op: Op::Xor, ty, a: base, b: k_cls })?;
                eg.set_const_shape(c, combined, |c| ClassShape::XorConst { base, c })?;
                gvn.insert(key, c);
            }
            Some(c)
        }

        BinaryRule::Shl => {
            let Some(cb) = cb else { return Ok(None) };
            let k2 = low_u32(cb % u128::from(bits));
            let ClassShape::ShlConst { base, k: k1 } = eg.shape_of(a) else {
                return Ok(None);
            };
            let base = eg.find(base);
            let sum = k1.saturating_add(k2);
            if sum >= bits {
                stats.rewrites = stats.rewrites.saturating_add(1);
                return Ok(Some(register_folded_int(eg, gvn, ty, inst_u32, 0, stats)?));
            }
            stats.rewrites = stats.rewrites.saturating_add(1);
            let k_cls = eg.make_synth_int_const(ty, u128::from(sum))?;
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32))?;
            eg.add_enode(c, ENode::Binary { op: Op::Shl, ty, a: base, b: k_cls })?;
            eg.set_shape(c, ClassShape::ShlConst { base, k: sum });
            Some(c)
        }

        BinaryRule::Lshr => {
            let Some(cb) = cb else { return Ok(None) };
            let k2 = low_u32(cb % u128::from(bits));
            let ClassShape::LshrConst { base, k: k1 } = eg.shape_of(a) else {
                return Ok(None);
            };
            let base = eg.find(base);
            let sum = k1.saturating_add(k2);
            if sum >= bits {
                stats.rewrites = stats.rewrites.saturating_add(1);
                return Ok(Some(register_folded_int(eg, gvn, ty, inst_u32, 0, stats)?));
            }
            stats.rewrites = stats.rewrites.saturating_add(1);
            let k_cls = eg.make_synth_int_const(ty, u128::from(sum))?;
            let c = eg.make_class(ty, inst_u32, ENode::Orig(inst_u32))?;
            eg.add_enode(c, ENode::Binary { op: Op::Lshr, ty, a: base, b: k_cls })?;
            eg.set_shape(c, ClassShape::LshrConst { base, k: sum });
            Some(c)
        }

        BinaryRule::ShiftRotate | BinaryRule::Udiv | BinaryRule::Urem
        | BinaryRule::Sdiv | BinaryRule::Srem | BinaryRule::MinMax
        | BinaryRule::Saturating => None,
    })
}

/// Reuses an existing dominating constant e-class when available in `gvn`, else allocates a
/// synthetic constant e-class (materialized inline right before use during elaboration).
#[inline]
fn lookup_or_synth_int_const<'a>(
    eg: &mut AeGraph<'a>,
    gvn: &ScopedGvn<'a>,
    ty: u16,
    val: u128,
) -> Result<EClassId, SimplifyError> {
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
            return Ok(eg.find(prev));
        }
    }
    eg.make_synth_int_const(ty, val)
}

/// Forward operand reference fixup for non-RPO dominating blocks.
#[derive(Clone, Copy)]
struct ClassFixup {
    in_extra: bool,
    pos: usize,
    target_class: EClassId,
}

/// Offset of the selected `[block, argument count, arguments...]` in `View::extra`.
/// Br and Switch both store the condition first, so zero cannot name a target.
#[derive(Clone, Copy)]
struct JumpChoice(usize);

const _: () = assert!(core::mem::size_of::<JumpChoice>() == core::mem::size_of::<usize>());

impl JumpChoice {
    fn target(self, extra: &[u32]) -> Option<(u32, usize, usize)> {
        if self.0 == 0 {
            return None;
        }
        let [target, count, ..] = extra.get(self.0..)? else { return None };
        Some((*target, self.0 + 2, u32_ix(*count)))
    }
}

/// Phase 3: Constant-branch folding + integrated liveness/DCE + single-pass SSA emission.
#[expect(
    clippy::too_many_arguments,
    reason = "elaboration phase takes disjoint read-only analysis slices alongside mutable stats and allocator"
)]
fn elaborate<'a>(
    view: &View<'_>,
    eg: &AeGraph<'a>,
    inst_class: &[u32],
    term_const: &[ConstId],
    contextual_term: &[bool],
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
    let mut jump_choice = scratch_filled(len, JumpChoice(0), alloc);
    for b in 0..blocks {
        let range = view.block(Block(usize_u32(b)));
        if range.is_empty() {
            continue;
        }
        let term = range.end - 1;
        if inst_class.get(term).copied().unwrap_or(NONE) == NONE {
            continue;
        }
        let op = view.op(term);
        if op == Op::Br {
            if let Some(&at_raw) = view.data.get(term) {
                let at = u32_ix(at_raw);
                if let Some((cond_raw, then_blk, then_n_raw)) = extra_triple(view, at) {
                    let then_n = u32_ix(then_n_raw);
                    let else_at = at + 3 + then_n;
                    if let Some((else_blk, else_n_raw)) = extra_pair(view, else_at) {
                        let else_n = u32_ix(else_n_raw);
                        let cond_const = term_const
                            .get(term)
                            .copied()
                            .filter(|id| id.0 != NONE)
                            .and_then(|id| eg.constant_bits(id))
                            .or_else(|| class_of_inst(cond_raw).and_then(|c| eg.const_of(c)));
                        if let Some(cv) = cond_const {
                            *jump_choice.get_mut(term).ok_or(BAD_POOL)? = JumpChoice(if (cv & 1) != 0 { at + 1 } else { else_at });
                            stats.branches_folded = stats.branches_folded.saturating_add(1);
                        } else if then_blk == else_blk && then_n == else_n {
                            let same_args = (0..then_n).all(|k| {
                                let a1 = view.extra.get(at + 3 + k).copied().unwrap_or(NONE);
                                let a2 = view.extra.get(else_at + 2 + k).copied().unwrap_or(NONE);
                                matches!((class_of_inst(a1), class_of_inst(a2)), (Some(x), Some(y)) if x == y)
                            });
                            if same_args {
                                *jump_choice.get_mut(term).ok_or(BAD_POOL)? = JumpChoice(at + 1);
                                stats.branches_folded = stats.branches_folded.saturating_add(1);
                            }
                        }
                    }
                }
            }
        } else if op == Op::Switch {
            if let Some(&at_raw) = view.data.get(term) {
                let at = u32_ix(at_raw);
                let scrutinee = view.extra.get(at).copied().and_then(class_of_inst).and_then(|s_cls| {
                    let sv = term_const.get(term).copied()
                        .filter(|id| id.0 != NONE)
                        .and_then(|id| eg.constant_bits(id))
                        .or_else(|| eg.const_of(s_cls))?;
                    Some((s_cls, sv))
                });
                if let (Some((s_cls, sv)), Some(&def_n_raw)) = (scrutinee, view.extra.get(at + 2)) {
                    let def_n = u32_ix(def_n_raw);
                    let scrut_ty = Ty(eg.ty_of(s_cls));
                    let cwords = u32_ix(scrut_ty.const_words());
                    let bits = scrut_ty.bits(ptr_bits);
                    let cases_at = at + 3 + def_n;
                    if let Some(&ncases_raw) = view.extra.get(cases_at) {
                        let ncases = u32_ix(ncases_raw);
                        let mut cur = cases_at + 1;
                        let mut chosen = JumpChoice(at + 1);
                        for _ in 0..ncases {
                            let Some(val_words) = view.extra.get(cur..cur + cwords) else {
                                break;
                            };
                            let case_val = arith::wide_value(val_words, bits);
                            cur += cwords;
                            let Some(&c_n_raw) = view.extra.get(cur + 1) else {
                                break;
                            };
                            let c_n = u32_ix(c_n_raw);
                            if case_val == sv {
                                chosen = JumpChoice(cur);
                                break;
                            }
                            cur += 2 + c_n;
                        }
                        *jump_choice.get_mut(term).ok_or(BAD_POOL)? = chosen;
                        stats.branches_folded = stats.branches_folded.saturating_add(1);
                    }
                }
            }
        }
    }

    // 2. Compute post-folding reachable blocks & compact `block_map`.
    let mut reached = scratch_filled(blocks, false, alloc);
    let mut blk_work: GuardedVec<'a, u32> = scratch_vec(blocks, alloc);
    if let Some(first) = reached.get_mut(0) {
        *first = true;
        with alloc = alloc { blk_work.push(0) };
    }
    while let Some(b) = blk_work.pop() {
        let range = view.block(Block(b));
        if range.is_empty() {
            continue;
        }
        let term = range.end - 1;
        if let Some((target_blk, _, _)) = jump_choice.get(term).ok_or(BAD_POOL)?.target(view.extra) {
            let ti = u32_ix(target_blk);
            if let Some(slot) = reached.get_mut(ti).filter(|slot| !**slot) {
                *slot = true;
                with alloc = alloc { blk_work.push(target_blk) };
            }
        } else {
            crate::cfg::for_each_succ(view, b, |succ| {
                let si = u32_ix(succ);
                if let Some(slot) = reached.get_mut(si).filter(|slot| !**slot) {
                    *slot = true;
                    with alloc = alloc { blk_work.push(succ) };
                }
            });
        }
    }
    for (b, &reachable) in reached.iter().enumerate() {
        let term = view.terminator(Block(usize_u32(b)));
        if !reachable || !*contextual_term.get(term).ok_or(BAD_POOL)? {
            continue;
        }
        let Some((taken, _, _)) = jump_choice.get(term).ok_or(BAD_POOL)?.target(view.extra) else { continue };
        stats.contextual_branches_folded = stats.contextual_branches_folded.saturating_add(1);
        if view.op(term) == Op::Br {
            let is_trap = |block| {
                matches!(view.op(view.terminator(Block(block))), Op::Trap | Op::Unreachable)
            };
            if !is_trap(taken) {
                crate::cfg::for_each_succ(view, usize_u32(b), |succ| {
                    if succ != taken && is_trap(succ) {
                        stats.contextual_checks_eliminated =
                            stats.contextual_checks_eliminated.saturating_add(1);
                    }
                });
            }
        }
    }
    let mut block_map = scratch_filled(blocks, NONE, alloc);
    let mut next_blk = 0u32;
    for b in 0..blocks {
        if reached.get(b).copied().unwrap_or(false) {
            *block_map.get_mut(b).ok_or(BAD_BLOCK)? = next_blk;
            next_blk = next_blk.saturating_add(1);
        }
    }

    // 3. Reverse-worklist liveness over chosen `best_node`s (integrated DCE).
    let num_classes = eg.uf_parent.len();
    let mut class_live = scratch_filled(num_classes, false, alloc);
    let mut pinned = scratch_filled(len, false, alloc);
    let mut work: GuardedVec<'a, EClassId> = scratch_vec(len, alloc);

    let mark_class = |c: EClassId, class_live: &mut [bool], work: &mut GuardedVec<'a, EClassId>| {
        let r = eg.find_const(c);
        if !class_live.get(r.idx()).copied().unwrap_or(true) {
            if let Some(slot) = class_live.get_mut(r.idx()) {
                *slot = true;
            }
            with alloc = alloc { work.push(r) };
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
                || if matches!(op, Op::Load | Op::Call | Op::TargetIntrinsic) {
                    *inst_kept.get(inst).ok_or(BAD_POOL)?
                } else if matches!(op, Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem) {
                    !*trap_free.get(inst).ok_or(BAD_POOL)?
                } else if matches!(op, Op::FptoUi | Op::FptoSi) {
                    flags != Flags::NONE
                } else {
                    !super::dce::removable(op)
                };
            if is_root {
                if let Some(slot) = pinned.get_mut(inst) {
                    *slot = true;
                }
                // Mark operands of this root instruction live.
                if let Some((_, arg_start, arg_len)) = jump_choice.get(inst).ok_or(BAD_POOL)?.target(view.extra) {
                    if let Some(args) = view.extra.get(arg_start..arg_start + arg_len) {
                        for &raw in args {
                            if let Some(cc) = class_of_inst(raw) {
                                mark_class(cc, &mut class_live, &mut work);
                            }
                        }
                    }
                } else {
                    super::dce::for_each_use(view, inst, |raw| {
                        if let Some(cc) = class_of_inst(raw) {
                            mark_class(cc, &mut class_live, &mut work);
                        }
                    });
                }
            }
        }
    }

    while let Some(c) = work.pop() {
        match eg.checked_best(c)? {
            ENode::IntConst { .. } | ENode::F32Const(_) | ENode::F64Const(_) => {}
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
                super::dce::for_each_use(view, u32_ix(orig_inst), |raw| {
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

    let mut class_emitted: GuardedVec<'a, u32> = scratch_filled(num_classes, NONE, alloc);
    let mut fixups: GuardedVec<'a, ClassFixup> = scratch_vec(0, alloc);

    for b in 0..blocks {
        if !reached.get(b).copied().unwrap_or(false) {
            continue;
        }
        func.block_starts.push(output_index(func.ops.len(), 1)?);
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
            if let Some((target_blk, arg_start, arg_len)) = jump_choice.get(inst).ok_or(BAD_POOL)?.target(view.extra) {
                let extra_at = output_index(func.extra.len(), 1)?;
                let mapped_blk = mapped_index(&block_map, target_blk).ok_or(BAD_BLOCK)?;
                push_extra(&mut func, mapped_blk)?;
                push_extra(&mut func, usize_u32(arg_len))?;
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
                        )?;
                        push_extra(&mut func, val_word)?;
                    }
                }
                push_raw_inst(&mut func, Op::Jump, Flags::NONE, Ty::NONE, extra_at, 0, view_loc(view, inst))?;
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
                )?;
                if let Some(slot) = cls_opt
                    .filter(|c| eg.class_owner.get(c.idx()).copied().unwrap_or(NONE) == inst_u32)
                    .and_then(|c| class_emitted.get_mut(c.idx()))
                {
                    *slot = new_v;
                }
                continue;
            }

            // Emit the bottom-up selected lowest-cost `best_node` for `c`!
            if let Some(c) = cls_opt {
                let loc = view_loc(view, inst);
                let emitted_v = emit_enode(
                    view,
                    eg.checked_best(c)?,
                    flags_and,
                    eg,
                    inst_class,
                    &block_map,
                    &class_emitted,
                    &mut fixups,
                    loc,
                    &mut func,
                )?;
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
        let column = if fx.in_extra { &mut func.extra } else { &mut func.data };
        *column.get_mut(fx.pos).ok_or(BAD_POOL)? = mapped;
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
fn output_index(len: usize, count: usize) -> Result<u32, SimplifyError> {
    if len >= u32_ix(NONE) || count > u32_ix(NONE) - len {
        return Err(SimplifyError::Refused { inst: 0, what: "aegraph output index capacity" });
    }
    Ok(usize_u32(len))
}

#[inline]
fn reserve_extra(func: &mut Func<Alloc<'_>>, count: usize) -> Result<u32, SimplifyError> {
    let at = output_index(func.extra.len(), count)?;
    func.extra.try_reserve(count).map_err(|_| SimplifyError::Refused {
        inst: func.ops.len(), what: "aegraph operand allocation",
    })?;
    Ok(at)
}

#[inline]
fn push_extra(func: &mut Func<Alloc<'_>>, word: u32) -> Result<(), SimplifyError> {
    reserve_extra(func, 1)?;
    func.extra.push(word);
    Ok(())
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
) -> Result<u32, SimplifyError> {
    let id = output_index(func.ops.len(), 1)?;
    // Reserve every column before publishing any part of the instruction.
    let refused = SimplifyError::Refused {
        inst: func.ops.len(), what: "aegraph instruction column allocation",
    };
    func.ops.try_reserve(1).map_err(|_| refused)?;
    func.flags.try_reserve(1).map_err(|_| refused)?;
    func.tys.try_reserve(1).map_err(|_| refused)?;
    func.data.try_reserve(1).map_err(|_| refused)?;
    func.attrs.try_reserve(1).map_err(|_| refused)?;
    func.locs.try_reserve(1).map_err(|_| refused)?;
    func.ops.push(op.to_byte());
    func.flags.push(flags.0);
    func.tys.push(ty.0);
    func.data.push(data);
    func.attrs.push(attr);
    func.locs.push(loc);
    Ok(id)
}

pub(super) fn try_emit_int_const(func: &mut Func<Alloc<'_>>, ty: Ty, val: u128, loc: u32) -> Result<u32, SimplifyError> {
    let (bits, mask) = scalar_int_bits(ty, func.head.ptr_bits).ok_or(SimplifyError::Refused {
        inst: func.ops.len(), what: "aegraph constant needs a scalar integer",
    })?;
    let masked = val & mask;
    if bits <= 32 {
        return push_raw_inst(func, Op::Iconst, Flags::NONE, ty, low_u32(masked), 0, loc);
    }
    let signed = arith::sext(masked, bits);
    let Ok(small) = i32::try_from(signed) else {
        let nw = ty.const_words();
        let at = reserve_extra(func, u32_ix(nw))?;
        let id = push_raw_inst(func, Op::IconstWide, Flags::NONE, ty, at, 0, loc)?;
        for i in 0..nw {
            func.extra.push(low_u32(masked >> (i * 32)));
        }
        return Ok(id);
    };
    push_raw_inst(func, Op::Iconst, Flags::NONE, ty, u32::from_le_bytes(small.to_le_bytes()), 0, loc)
}

#[inline]
fn mapped_index(map: &[u32], raw: u32) -> Option<u32> {
    map.get(u32_ix(raw)).copied().filter(|&value| value != NONE)
}

#[inline]
fn resolve_emitted_operand(
    raw_inst: u32,
    eg: &AeGraph<'_>,
    inst_class: &[u32],
    class_emitted: &[u32],
    fixups: &mut GuardedVec<'_, ClassFixup>,
    in_extra: bool,
    pos: usize,
) -> Result<u32, SimplifyError> {
    // Zero names a real SSA value. Only a recorded forward reference can
    // temporarily use it before fixup.
    let cid = mapped_index(inst_class, raw_inst).ok_or(BAD_POOL)?;
    let root = eg.find_const(EClassId(cid));
    let mapped = *class_emitted.get(root.idx()).ok_or(BAD_POOL)?;
    if mapped != NONE {
        Ok(mapped)
    } else {
        fixups.try_push(ClassFixup { in_extra, pos, target_class: root })
            .map_err(|_| SimplifyError::Refused { inst: u32_ix(raw_inst), what: "aegraph forward fixup allocation" })?;
        Ok(0)
    }
}

#[inline]
fn resolve_class_operand(
    c: EClassId,
    eg: &AeGraph<'_>,
    class_emitted: &[u32],
    fixups: &mut GuardedVec<'_, ClassFixup>,
    in_extra: bool,
    pos: usize,
    loc: u32,
    func: &mut Func<Alloc<'_>>,
) -> Result<u32, SimplifyError> {
    let root = eg.find_const(c);
    let mapped = *class_emitted.get(root.idx()).ok_or(BAD_POOL)?;
    if mapped != NONE {
        return Ok(mapped);
    }
    // Synthetic constant e-class (`owner == NONE`): materialize right before use!
    if eg.class_owner.get(root.idx()).copied().unwrap_or(NONE) == NONE {
        if let ENode::IntConst { ty, val } = eg.checked_best(root)? {
            return try_emit_int_const(func, Ty(ty), eg.constant_bits(val).ok_or(BAD_POOL)?, loc);
        }
    }
    fixups.try_push(ClassFixup { in_extra, pos, target_class: root })
        .map_err(|_| SimplifyError::Refused { inst: func.ops.len(), what: "aegraph forward fixup allocation" })?;
    Ok(0)
}

#[expect(
    clippy::too_many_arguments,
    reason = "elaboration emitter taking disjoint read-only e-graph/remapping slices and output function builder"
)]
fn emit_enode(
    view: &View<'_>,
    node: ENode,
    flags_and: &[u8],
    eg: &AeGraph<'_>,
    inst_class: &[u32],
    block_map: &[u32],
    class_emitted: &[u32],
    fixups: &mut GuardedVec<'_, ClassFixup>,
    loc: u32,
    func: &mut Func<Alloc<'_>>,
) -> Result<u32, SimplifyError> {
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
        ENode::IntConst { ty, val } => try_emit_int_const(func, Ty(ty), eg.constant_bits(val).ok_or(BAD_POOL)?, loc),
        ENode::F32Const(bits) => push_raw_inst(func, Op::Fconst, Flags::NONE, Ty::F32, bits, 0, loc),
        ENode::F64Const(bits) => {
            let at = output_index(func.extra.len(), 1)?;
            push_extra(func, low_u32(u128::from(bits)))?;
            push_extra(func, low_u32(u128::from(bits >> 32)))?;
            push_raw_inst(func, Op::FconstWide, Flags::NONE, Ty::F64, at, 0, loc)
        }
        ENode::Unary { op, ty, a } => {
            let data_pos = func.ops.len();
            let a_v = resolve_class_operand(a, eg, class_emitted, fixups, false, data_pos, loc, func)?;
            // Re-check `data_pos` in case `a` materialized a synthetic const before us.
            let final_pos = func.ops.len();
            if final_pos != data_pos {
                if let Some(last) = fixups.last_mut().filter(|last| !last.in_extra && last.pos == data_pos) {
                    last.pos = final_pos;
                }
            }
            push_raw_inst(func, op, Flags::NONE, Ty(ty), a_v, 0, loc)
        }
        ENode::Binary { op, ty, a, b } => {
            // Materialize any synthetic constants BEFORE allocating `extra` words.
            let a_root = eg.find_const(a);
            let b_root = eg.find_const(b);
            let a_pre = if eg.class_owner.get(a_root.idx()).copied().unwrap_or(NONE) == NONE {
                if let ENode::IntConst { ty: cty, val } = eg.checked_best(a_root)? {
                    Some(try_emit_int_const(func, Ty(cty), eg.constant_bits(val).ok_or(BAD_POOL)?, loc)?)
                } else {
                    None
                }
            } else {
                None
            };
            let b_pre = if eg.class_owner.get(b_root.idx()).copied().unwrap_or(NONE) == NONE {
                if let ENode::IntConst { ty: cty, val } = eg.checked_best(b_root)? {
                    Some(try_emit_int_const(func, Ty(cty), eg.constant_bits(val).ok_or(BAD_POOL)?, loc)?)
                } else {
                    None
                }
            } else {
                None
            };
            let at = output_index(func.extra.len(), 1)?;
            let pos_a = func.extra.len();
            let va = match a_pre {
                Some(v) => v,
                None => resolve_class_operand(a_root, eg, class_emitted, fixups, true, pos_a, loc, func)?,
            };
            push_extra(func, va)?;
            let pos_b = func.extra.len();
            let vb = match b_pre {
                Some(v) => v,
                None => resolve_class_operand(b_root, eg, class_emitted, fixups, true, pos_b, loc, func)?,
            };
            push_extra(func, vb)?;
            push_raw_inst(func, op, Flags::NONE, Ty(ty), at, 0, loc)
        }
        ENode::Fma { ty, a, b, c: fc } => {
            let at = output_index(func.extra.len(), 1)?;
            let pa = func.extra.len();
            let va = resolve_class_operand(a, eg, class_emitted, fixups, true, pa, loc, func)?;
            push_extra(func, va)?;
            let pb = func.extra.len();
            let vb = resolve_class_operand(b, eg, class_emitted, fixups, true, pb, loc, func)?;
            push_extra(func, vb)?;
            let pc = func.extra.len();
            let vc = resolve_class_operand(fc, eg, class_emitted, fixups, true, pc, loc, func)?;
            push_extra(func, vc)?;
            // Contraction consumes CONTRACT. Add-only promises do not cover the
            // multiply inputs or the result after single rounding.
            push_raw_inst(func, Op::Fma, Flags::NONE, Ty(ty), at, 0, loc)
        }
        ENode::MagicDiv64 { a, plan, is_rem } => {
            let (divisor, plan) = *eg.divisions.get(u32_ix(plan.0)).ok_or(BAD_POOL)?;
            let a_root = eg.find_const(a);
            let push_bin = |func: &mut Func<Alloc<'_>>, op: Op, lhs: u32, rhs: u32| -> Result<u32, SimplifyError> {
                let at = output_index(func.extra.len(), 1)?;
                push_extra(func, lhs)?;
                push_extra(func, rhs)?;
                push_raw_inst(func, op, Flags::NONE, Ty::I64, at, 0, loc)
            };
            let push_bin_fix = |func: &mut Func<Alloc<'_>>,
                                fixups: &mut GuardedVec<'_, ClassFixup>,
                                op: Op,
                                lhs_cls: EClassId,
                                rhs: u32|
             -> Result<u32, SimplifyError> {
                let at = output_index(func.extra.len(), 1)?;
                let pl = func.extra.len();
                let vl = resolve_class_operand(lhs_cls, eg, class_emitted, fixups, true, pl, loc, func)?;
                push_extra(func, vl)?;
                push_extra(func, rhs)?;
                push_raw_inst(func, op, Flags::NONE, Ty::I64, at, 0, loc)
            };

            let quot = match plan {
                MagicUdiv64::CompareGe(d) => {
                    let c_d = try_emit_int_const(func, Ty::I64, u128::from(d), loc)?;
                    let at = output_index(func.extra.len(), 1)?;
                    push_extra(func, IntCond::Uge.word())?;
                    let pa = func.extra.len();
                    let va = resolve_class_operand(a_root, eg, class_emitted, fixups, true, pa, loc, func)?;
                    push_extra(func, va)?;
                    push_extra(func, c_d)?;
                    let cmp = push_raw_inst(func, Op::Icmp, Flags::NONE, Ty::I1, at, 0, loc)?;
                    push_raw_inst(func, Op::Zext, Flags::NONE, Ty::I64, cmp, 0, loc)?
                }
                MagicUdiv64::MulShift { magic, shift } => {
                    let c_m = try_emit_int_const(func, Ty::I64, u128::from(magic), loc)?;
                    let hi = push_bin_fix(func, fixups, Op::Umulhi, a_root, c_m)?;
                    if shift == 0 {
                        hi
                    } else {
                        let c_s = try_emit_int_const(func, Ty::I64, u128::from(shift), loc)?;
                        push_bin(func, Op::Lshr, hi, c_s)?
                    }
                }
                MagicUdiv64::MulAddShift { magic, post_shift } => {
                    let c_m = try_emit_int_const(func, Ty::I64, u128::from(magic), loc)?;
                    let q = push_bin_fix(func, fixups, Op::Umulhi, a_root, c_m)?;
                    let diff = push_bin_fix(func, fixups, Op::Sub, a_root, q)?;
                    let c_one = try_emit_int_const(func, Ty::I64, 1, loc)?;
                    let half = push_bin(func, Op::Lshr, diff, c_one)?;
                    let sum = push_bin(func, Op::Add, half, q)?;
                    if post_shift == 0 {
                        sum
                    } else {
                        let c_s = try_emit_int_const(func, Ty::I64, u128::from(post_shift), loc)?;
                        push_bin(func, Op::Lshr, sum, c_s)?
                    }
                }
            };
            if !is_rem {
                Ok(quot)
            } else {
                // For 2-bit divisors (`divisor == 2^hi + 2^lo`, e.g. 3, 5, 6, 9, 10, 12, ...),
                // synthesize `quot * divisor` via shift-add so scalar code avoids the multiply
                // pipe and `<2 x i64>` NEON vectorizers (which lack `mul.2d`) vectorize `i % D`!
                let prod = if divisor.count_ones() == 2 {
                    let lo = divisor.trailing_zeros();
                    let hi = (divisor ^ (1u64 << lo)).trailing_zeros();
                    let c_hi = try_emit_int_const(func, Ty::I64, u128::from(hi), loc)?;
                    let t_hi = push_bin(func, Op::Shl, quot, c_hi)?;
                    let t_lo = if lo == 0 {
                        quot
                    } else {
                        let c_lo = try_emit_int_const(func, Ty::I64, u128::from(lo), loc)?;
                        push_bin(func, Op::Shl, quot, c_lo)?
                    };
                    push_bin(func, Op::Add, t_hi, t_lo)?
                } else {
                    let c_d = try_emit_int_const(func, Ty::I64, u128::from(divisor), loc)?;
                    push_bin(func, Op::Mul, quot, c_d)?
                };
                push_bin_fix(func, fixups, Op::Sub, a_root, prod)
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "original-instruction emitter taking disjoint read-only e-graph/remapping slices and output function builder"
)]
fn emit_orig_inst(
    view: &View<'_>,
    inst: usize,
    flags_mask: u8,
    eg: &AeGraph<'_>,
    inst_class: &[u32],
    block_map: &[u32],
    class_emitted: &[u32],
    fixups: &mut GuardedVec<'_, ClassFixup>,
    func: &mut Func<Alloc<'_>>,
) -> Result<u32, SimplifyError> {
    let op = view.op(inst);
    let flags = Flags(view.flags.get(inst).copied().unwrap_or(0) & flags_mask);
    let ty = Ty(view.tys.get(inst).copied().unwrap_or(0));
    let attr = view.attrs.get(inst).copied().unwrap_or(0);
    let loc = view_loc(view, inst);

    let data = match op.info().layout {
        Layout::None => 0,
        Layout::Data(Field::Value) => {
            let raw = *view.data.get(inst).ok_or(BAD_POOL)?;
            resolve_emitted_operand(raw, eg, inst_class, class_emitted, fixups, false, func.ops.len())?
        }
        Layout::Data(Field::Block) => {
            let raw = *view.data.get(inst).ok_or(BAD_BLOCK)?;
            mapped_index(block_map, raw).ok_or(BAD_BLOCK)?
        }
        Layout::Data(
            Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
            | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
            | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
        ) => view.data.get(inst).copied().unwrap_or(0),
        Layout::Extra(fields) => {
            let start = output_index(func.extra.len(), 1)?;
            let mut at = u32_ix(*view.data.get(inst).ok_or(BAD_POOL)?);
            let mut scrutinee: Option<u32> = None;
            let words = view.extra;

            let emit_target = |at: &mut usize,
                               func: &mut Func<Alloc<'_>>,
                               fixups: &mut GuardedVec<'_, ClassFixup>| -> Result<(), SimplifyError> {
                let raw_blk = *words.get(*at).ok_or(BAD_BLOCK)?;
                let n = u32_ix(*words.get(*at + 1).ok_or(BAD_POOL)?);
                push_extra(func, mapped_index(block_map, raw_blk).ok_or(BAD_BLOCK)?)?;
                push_extra(func, usize_u32(n))?;
                for k in 0..n {
                    let raw_v = *words.get(*at + 2 + k).ok_or(BAD_POOL)?;
                    let pos = func.extra.len();
                    let w = resolve_emitted_operand(raw_v, eg, inst_class, class_emitted, fixups, true, pos)?;
                    push_extra(func, w)?;
                }
                *at += 2 + n;
                Ok(())
            };

            for &field in fields {
                match field {
                    Field::Value => {
                        let raw_v = *words.get(at).ok_or(BAD_POOL)?;
                        scrutinee = Some(raw_v);
                        let pos = func.extra.len();
                        let w = resolve_emitted_operand(raw_v, eg, inst_class, class_emitted, fixups, true, pos)?;
                        push_extra(func, w)?;
                        at += 1;
                    }
                    Field::Block => {
                        let raw_blk = *words.get(at).ok_or(BAD_BLOCK)?;
                        push_extra(func, mapped_index(block_map, raw_blk).ok_or(BAD_BLOCK)?)?;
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
                        push_extra(func, words.get(at).copied().unwrap_or(0))?;
                        at += 1;
                    }
                    Field::Target => emit_target(&mut at, func, fixups)?,
                    Field::Values => {
                        let n = u32_ix(words.get(at).copied().unwrap_or(0));
                        push_extra(func, usize_u32(n))?;
                        for k in 0..n {
                            let raw_v = *words.get(at + 1 + k).ok_or(BAD_POOL)?;
                            let pos = func.extra.len();
                            let w =
                                resolve_emitted_operand(raw_v, eg, inst_class, class_emitted, fixups, true, pos)?;
                            push_extra(func, w)?;
                        }
                        at += 1 + n;
                    }
                    Field::Blocks => {
                        let n = u32_ix(words.get(at).copied().unwrap_or(0));
                        push_extra(func, usize_u32(n))?;
                        for k in 0..n {
                            let raw_b = *words.get(at + 1 + k).ok_or(BAD_BLOCK)?;
                            push_extra(func, mapped_index(block_map, raw_b).ok_or(BAD_BLOCK)?)?;
                        }
                        at += 1 + n;
                    }
                    Field::Mask => {
                        let n = u32_ix(words.get(at).copied().unwrap_or(0));
                        push_extra(func, usize_u32(n))?;
                        if let Some(slice) = words.get(at + 1..at + 1 + n).filter(|s| !s.is_empty()) {
                            reserve_extra(func, slice.len())?;
                            func.extra.extend_from_slice(slice);
                        }
                        at += 1 + n;
                    }
                    Field::Const => {
                        let nw = u32_ix(ty.const_words());
                        if let Some(slice) = words.get(at..at + nw) {
                            reserve_extra(func, slice.len())?;
                            func.extra.extend_from_slice(slice);
                        }
                        at += nw;
                    }
                    Field::Cases => {
                        let width = scrutinee
                            .and_then(|s| view.tys.get(u32_ix(s)).copied())
                            .map_or(0, |t| u32_ix(Ty(t).const_words()));
                        let n = u32_ix(words.get(at).copied().unwrap_or(0));
                        push_extra(func, usize_u32(n))?;
                        at += 1;
                        for _ in 0..n {
                            if let Some(slice) = words.get(at..at + width) {
                                reserve_extra(func, slice.len())?;
                                func.extra.extend_from_slice(slice);
                            }
                            at += width;
                            emit_target(&mut at, func, fixups)?;
                        }
                    }
                }
            }
            start
        }
    };

    push_raw_inst(func, op, flags, ty, data, attr, loc)
}

#[cfg(test)]
mod context_tests;

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use super::{AegraphOpts, aegraph_optimize};
    use crate::tests::{must_ok, must_ok_msg, must_some, must_some_msg};
    use crate::{
        Block, Flags, IntCond, Op, Ty, VerifiedFunc,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Val},
        func::{BlockKind, Conv, SlotKind},
        verify::{verify, verify_in},
    };

    #[test]
    fn from_exposed_preserves_provenance_but_ptr_addr_recovers_the_address() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for op in [Op::PtrAddr, Op::Expose] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let ptr = Param::of(Ty::PTR);
            let int = Param::of(Ty::I64);
            let sig = b.sig(Conv::C, Variadic::No, &[ptr], &[ptr, int, int]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let q = b.param(Ty::PTR);
            let addr = b.convert(op, Flags::NONE, Ty::I64, q);
            let r = b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, addr);
            let bits = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, r);
            let exposed = b.convert(Op::Expose, Flags::NONE, Ty::I64, r);
            b.ret(&[r, bits, exposed]);
            let f = must_ok(b.finish_verified());
            let out = must_ok(aegraph_optimize(f.view(), AegraphOpts::new(true), alloc));
            let v = out.func.view();
            must_ok(verify_in(v, alloc));
            let ret = v.operands(v.len() - 1).values().0;
            let recovered = super::u32_ix(ret[0]);
            assert_eq!(v.op(recovered), Op::FromExposed);
            assert_eq!(v.data[recovered], ret[1]);
            assert_eq!(v.op(super::u32_ix(ret[1])), op);
            assert_eq!(v.op(super::u32_ix(ret[2])), Op::Expose);
            assert_ne!(ret[1], ret[2]);
        }
    }

    #[test]
    fn intrinsic_cse_preserves_identity_and_ordered_vector_operands() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let ty = must_some(Ty::vector(crate::Scalar::I32, 4));
        let p = Param::of(ty);
        let sig = b.sig(Conv::C, Variadic::No, &[p, p, p], &[p]);
        let h = b.intrinsic("llvm.aarch64.crypto.sha256h", sig);
        let h2 = b.intrinsic("llvm.aarch64.crypto.sha256h2", sig);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(ty);
        let y = b.param(ty);
        let z = b.param(ty);
        let a = b.target_intrinsic(h, &[x, y, z]);
        let duplicate = b.target_intrinsic(h, &[x, y, z]);
        let other_arg = b.target_intrinsic(h, &[x, y, x]);
        let other_id = b.target_intrinsic(h2, &[x, y, z]);
        let pair = b.target_intrinsic(h2, &[a, duplicate, other_arg]);
        let result = b.target_intrinsic(h, &[pair, other_id, z]);
        b.ret(&[result]);
        let func = must_ok(b.finish_verified());
        let out = must_ok(aegraph_optimize(func.view(), AegraphOpts::new(true), alloc));
        let v = out.func.view();
        must_ok(verify_in(v, alloc));
        let mut calls = (0..v.len()).filter(|&i| v.op(i) == Op::TargetIntrinsic);
        for (id, args) in [
            (h, [0, 1, 2]),
            (h, [0, 1, 0]),
            (h2, [0, 1, 2]),
            (h2, [3, 3, 4]),
            (h, [6, 5, 2]),
        ] {
            let i = must_some(calls.next());
            assert_eq!(v.tys[i], ty.0);
            let mut operands = v.operands(i);
            assert_eq!(operands.intrinsic(), id);
            assert_eq!(operands.values().0, &args);
        }
        assert_eq!(calls.next(), None);
    }

    #[test]
    fn intrinsic_cse_keeps_both_clock_reads() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        let clock = b.intrinsic("llvm.readcyclecounter", sig);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let start = b.target_intrinsic(clock, &[]);
        let end = b.target_intrinsic(clock, &[]);
        let elapsed = b.binary(Op::Sub, Flags::NONE, end, start);
        b.ret(&[elapsed]);
        let func = must_ok(b.finish_verified());
        let out = must_ok(aegraph_optimize(func.view(), AegraphOpts::new(true), alloc));
        let v = out.func.view();
        must_ok(verify_in(v, alloc));
        assert_eq!((0..v.len()).filter(|&i| v.op(i) == Op::TargetIntrinsic).count(), 2);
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

        must_ok_msg(b.finish_verified(), "torture LIR verifies")
    }

    /// Builds a loop-bearing benchmark workload with redundant arithmetic, CSE, strength reduction,
    /// and constant reassociation for single-pass `aegraph_optimize` testing and timing.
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
        for step in (0u128..).take(chain_len) {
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
            let step_c = b.iconst(Ty::I64, step & 15);
            let s4 = b.binary(Op::Add, Flags::NONE, s3, step_c);
            v = b.binary(Op::Add, Flags::NONE, v, s4);
        }
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[next_i, v]));

        b.begin(exit);
        b.ret(&[acc]);
        must_ok_msg(b.finish_verified(), "bench LIR verifies")
    }

    #[test]
    fn gvn_rollback_preserves_dominating_collisions() {
        use super::{EClassId, GvnKey, ScopedGvn};

        let heap = blaze_own::testing::heap();
        let mut gvn = ScopedGvn::new(0, heap.alloc());
        // Force both keys into the same two-slot probe chain.
        gvn.mask = 1;
        let a = GvnKey::binary(Op::Add, Ty::I32, EClassId(1), EClassId(2));
        let b = must_some_msg(
            (3..100)
                .map(|id| GvnKey { b: id, ..a })
                .find(|key| key.hash() & 1 == a.hash() & 1),
            "second key in the same bucket",
        );
        gvn.insert(a, EClassId(7));
        let mark = gvn.mark();
        gvn.insert(b, EClassId(8));
        let inner = gvn.mark();
        let (class, hit) = must_ok_msg(gvn.intern(a, || panic!("hit must not construct another class")), "intern");
        assert!(hit);
        assert_eq!(class, EClassId(7));
        gvn.insert(b, EClassId(10));
        let third = GvnKey { c: 1, ..a };
        let (class, hit) = must_ok_msg(gvn.intern(third, || Ok(EClassId(11))), "intern");
        assert!(!hit);
        assert_eq!(class, EClassId(11));
        assert_eq!(gvn.lookup(third), None);
        assert_eq!(gvn.mark(), inner);
        gvn.rollback(inner);
        assert_eq!(gvn.lookup(a), Some(EClassId(7)));
        assert_eq!(gvn.lookup(b), Some(EClassId(8)));
        gvn.rollback(mark);
        assert_eq!(gvn.lookup(a), Some(EClassId(7)));
        assert_eq!(gvn.lookup(b), None);
        gvn.insert(b, EClassId(0));
        assert_eq!(gvn.lookup(b), Some(EClassId(0)));
        gvn.rollback(0);
        assert_eq!(gvn.lookup(a), None);
        assert_eq!(gvn.lookup(b), None);
    }

    #[test]
    fn wide_constant_allocation_failure_keeps_all_columns_empty() {
        use blaze_own::testing::{FailAt, TestHeap};
        use crate::func::{Func, Head};

        let head = Head { ptr_bits: 64, sig: 0, attrs: 0 };
        let mut invalid = Func::new_in(head, blaze_own::testing::heap().alloc());
        let vector = must_some_msg(Ty::vector(crate::Scalar::I64, 4), "four 64-bit lanes");
        assert!(super::try_emit_int_const(&mut invalid, vector, 1u128 << 100, 0).is_err());
        assert!(invalid.ops.is_empty() && invalid.extra.is_empty());

        // One operand allocation followed by six instruction columns.
        for index in 0..7 {
            let fail = FailAt::at(TestHeap, index);
            let provider = blaze_own::Erased::new(&fail);
            let mut func = Func::new_in(head, provider.handle());
            assert!(super::try_emit_int_const(&mut func, Ty::I128, 1u128 << 100, 0).is_err());
            assert!(func.extra.is_empty() && func.ops.is_empty() && func.flags.is_empty());
            assert!(func.tys.is_empty() && func.data.is_empty());
            assert!(func.attrs.is_empty() && func.locs.is_empty());
            assert_eq!(super::try_emit_int_const(&mut func, Ty::I128, 1u128 << 100, 0), Ok(0));
            assert_eq!(func.extra.as_slice(), &[0, 0, 0, 16]);
        }
    }

    #[test]
    fn absent_operand_maps_do_not_silently_select_zero() {
        use super::{AeGraph, NONE, mapped_index, resolve_emitted_operand, scratch_vec};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let eg = AeGraph::new(1, alloc);
        let mut fixups = scratch_vec(0, alloc);
        assert_eq!(mapped_index(&[0, NONE], 0), Some(0));
        for raw in [1, 2] {
            assert_eq!(mapped_index(&[0, NONE], raw), None);
            assert!(resolve_emitted_operand(raw, &eg, &[0, NONE], &[0], &mut fixups, true, 0).is_err());
        }
        assert!(fixups.is_empty());
    }

    #[test]
    fn pooled_constants_survive_growth_and_scoped_unions() {
        use super::{AeGraph, ENode, ScopedCtxEq};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut eg = AeGraph::new(1, alloc);
        let value = (1u128 << 127) | 17;
        let a = must_ok_msg(eg.make_synth_int_const(Ty::I128.0, value), "graph capacity");
        let b = must_ok_msg(eg.make_synth_int_const(Ty::I128.0, value), "graph capacity");
        let x = must_ok_msg(eg.make_class(Ty::I128.0, 0, ENode::Orig(0)), "graph capacity");
        let cond = must_ok_msg(eg.make_class(Ty::I1.0, 1, ENode::Orig(1)), "graph capacity");
        let mut ctx = ScopedCtxEq::new(alloc);
        ctx.enter(0, false);
        ctx.enter(1, true);
        must_ok_msg(ctx.union(x, a, &eg), "graph capacity");
        must_ok_msg(ctx.union(x, b, &eg), "graph capacity");
        must_ok_msg(ctx.set_truth(cond, true, &eg), "graph capacity");
        for i in 2u128..130 {
            must_ok_msg(eg.make_synth_int_const(Ty::I128.0, i), "graph capacity");
        }
        let again = must_ok_msg(eg.make_synth_int_const(Ty::I128.0, value), "graph capacity");
        assert!(eg.best(a) == eg.best(b) && eg.best(a) == eg.best(again));
        let narrow = must_ok_msg(eg.make_synth_int_const(Ty::I32.0, 17), "graph capacity");
        let wide = must_ok_msg(eg.make_synth_int_const(Ty::I64.0, 17), "graph capacity");
        assert!(eg.const_id(narrow) == eg.const_id(wide));
        assert!(eg.best(narrow) != eg.best(wide));
        assert!(eg.const_id(wide) != eg.const_id(a));
        assert_eq!(ctx.const_of(x, &eg), Some(value));
        assert_eq!(ctx.rep_of(a, &eg), ctx.rep_of(b, &eg));
        assert_eq!(ctx.const_of(cond, &eg), Some(1));
        assert!(matches!(eg.best(a), ENode::IntConst { val, .. } if eg.constant(val) == value));
        ctx.exit();
        assert_eq!(ctx.const_of(x, &eg), None);
        assert_eq!(ctx.const_of(cond, &eg), None);
        ctx.enter(2, true);
        must_ok_msg(ctx.set_truth(cond, false, &eg), "graph capacity");
        assert_eq!(ctx.const_of(cond, &eg), Some(0));
    }

    #[test]
    fn folds_both_rotates_at_every_scalar_integer_width() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for ty in [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128] {
            let width = ty.bits(64);
            let high = 1u128 << (width - 1);
            let input = high | 1;
            // Use explicit bit patterns as the oracle. Folding and eval share arith::binary.
            let left = if width == 1 { 1 } else { 3 };
            let right = high | (high >> 1);
            for (count, l, r) in [
                (0, input, input),
                (width, input, input),
                (width + 1, left, right),
                (width - 1, right, left),
            ] {
                let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(ty), Param::of(ty)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.iconst(ty, input);
                let n = b.iconst(ty, u128::from(count));
                let a = b.binary(Op::Rotl, Flags::NONE, x, n);
                let c = b.binary(Op::Rotr, Flags::NONE, x, n);
                b.ret(&[a, c]);
                let func = must_ok_msg(b.finish_verified(), "rotate inputs");
                let out = must_ok_msg(aegraph_optimize(func.view(), AegraphOpts::new(true), alloc), "fold rotates");
                let rules = crate::simplify::rules::apply_rules(
                    func.view(), crate::simplify::rules::RuleFuel::default(), alloc,
                );
                let rules = must_some_msg(
                    must_ok_msg(rules, "apply verified rules"),
                    "rotate constants must fold",
                );
                assert_eq!(out.stats.constants_folded, 2);
                for view in [out.func.view(), rules.view()] {
                    assert!((0..view.len()).all(|i| !matches!(view.op(i), Op::Rotl | Op::Rotr)));
                    let Outcome::Returned(vals) = must_ok_msg(eval::run_in(view, &[], 100, alloc), "folded values") else {
                        panic!("rotate did not return at width {width} count {count}");
                    };
                    assert_eq!(vals.as_slice(), &[Val::Int(l), Val::Int(r)], "width {width} count {count}");
                }
            }
        }
    }

    #[test]
    fn aegraph_single_pass_causal_proof_and_eval_equivalence() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let func = build_torture_fn(alloc);

        // 1. Run single-pass `aegraph_optimize` directly and verify Rule 23 causal counters!
        let out = must_ok_msg(
            aegraph_optimize(func.view(), AegraphOpts::new(true), alloc),
            "single-pass aegraph must succeed and verify",
        );
        assert!(out.stats.cse_hits > 0, "expected CSE hits > 0, got {}", out.stats.cse_hits);
        assert!(out.stats.rewrites > 0, "expected rewrites > 0, got {}", out.stats.rewrites);
        assert!(
            out.stats.constants_folded > 0,
            "expected constant folds > 0, got {}",
            out.stats.constants_folded
        );
        assert!(
            out.stats.strength_reductions >= 3,
            "expected >= 3 strength reductions (mul/udiv/urem), got {}",
            out.stats.strength_reductions
        );
        assert!(out.stats.dead_elided > 0, "expected integrated DCE dead_elided > 0, got {}", out.stats.dead_elided);
        assert!(out.stats.branches_folded > 0, "expected constant branch folded, got {}", out.stats.branches_folded);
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
            let args = [x, y].map(|n| Val::Int(u128::from(u64::from_ne_bytes(n.to_ne_bytes()))));
            let ref_res = must_ok_msg(eval::run_in(
                func.view(),
                &args,
                10_000,
                alloc,
            ), "reference eval");
            let opt_res = must_ok_msg(eval::run_in(
                opt_view,
                &args,
                10_000,
                alloc,
            ), "aegraph eval");
            assert_eq!(ref_res, opt_res, "eval mismatch on ({x}, {y})");
        }
    }

    #[test]
    fn aegraph_memory_facts_at_conditional_store_join() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for (loads, store) in [(false, true), (true, false), (true, true)] {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            let int = Param::of(Ty::I64);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), int], &[int]);
            b.set_signature(sig);
            let [entry, arm, join] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            let first = if loads {
                b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3))
            } else {
                x
            };
            let zero = b.iconst(Ty::I64, 0);
            let cond = b.icmp(IntCond::Eq, x, zero);
            b.br(Flags::NONE, cond, (arm, &[]), (join, &[]));
            b.begin(arm);
            if store {
                b.store(Flags::NONE, x, p, 0, MemAttrs::aligned(3));
            }
            b.jump((join, &[]));
            b.begin(join);
            let duplicate = b.iconst(Ty::I64, 0);
            let last = if loads {
                b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3))
            } else {
                duplicate
            };
            let result = b.binary(Op::Add, Flags::NONE, first, last);
            b.ret(&[result]);
            let func = must_ok(b.finish_verified());
            let out = must_ok(aegraph_optimize(func.view(), AegraphOpts::new(true), alloc));
            let v = out.func.view();
            must_ok(verify_in(v, alloc));
            let count = |op| (0..v.len()).filter(|&i| v.op(i) == op).count();
            assert_eq!(count(Op::Store), usize::from(store));
            assert_eq!(count(Op::Load), usize::from(loads) + usize::from(loads && store));
            assert!(out.stats.cse_hits >= 1, "duplicate zero should hit scoped GVN");
        }
    }

    #[test]
    fn aegraph_magic_udiv_urem_and_store_load_forwarding() {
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
            must_ok_msg(b.finish_verified(), "magic div LIR verifies")
        };

        let out = must_ok_msg(
            aegraph_optimize(func.view(), AegraphOpts::new(true), alloc),
            "aegraph magic udiv/urem succeeds",
        );
        assert!(
            out.stats.cse_hits >= 1,
            "store-to-load forward must register CSE hit: {}",
            out.stats.cse_hits
        );
        assert!(
            out.stats.strength_reductions >= 2,
            "udiv/urem 10 must strength reduce: {}",
            out.stats.strength_reductions
        );
        let ov = out.func.view();
        must_ok(verify_in(ov, alloc));
        assert_eq!(
            (0..ov.len()).filter(|&i| matches!(ov.op(i), Op::Udiv | Op::Urem)).count(),
            0,
            "udiv/urem by 10 must be lowered to magic multiply"
        );

        let inputs: &[u64] = &[0, 1, 9, 10, 11, 99, 123_456_789, u64::MAX / 2, u64::MAX - 1, u64::MAX];
        for &x in inputs {
            let ref_res = must_ok(eval::run_in(func.view(), &[Val::Int(u128::from(x))], 10_000, alloc));
            let opt_res = must_ok(eval::run_in(ov, &[Val::Int(u128::from(x))], 10_000, alloc));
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
            must_ok_msg(b.finish_verified(), "non-RPO LIR verifies")
        };

        let out = must_ok_msg(
            aegraph_optimize(func.view(), AegraphOpts::new(true), alloc),
            "non-RPO aegraph must verify cleanly",
        );
        assert!(out.stats.cse_hits >= 1, "cross-block non-RPO CSE must fire");
        assert!(out.stats.strength_reductions >= 1, "mul 8 must strength reduce");
        let ov = out.func.view();
        must_ok_msg(verify(ov), "re-verify output");

        for &(x, y) in &[(3i64, 4i64), (-11, 29), (1000, -500)] {
            let args = [x, y].map(|n| Val::Int(u128::from(u64::from_ne_bytes(n.to_ne_bytes()))));
            let r1 = must_ok(eval::run_in(
                func.view(),
                &args,
                10_000,
                alloc,
            ));
            let r2 = must_ok(eval::run_in(
                ov,
                &args,
                10_000,
                alloc,
            ));
            assert_eq!(r1, r2);
        }
    }

    #[test]
    fn aegraph_single_pass_loop_workload_equivalence() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let func = build_bench_fn(alloc, 12);

        let single_out = must_ok(aegraph_optimize(func.view(), AegraphOpts::new(true), alloc));
        must_ok(verify_in(single_out.func.view(), alloc));
        assert!(single_out.stats.cse_hits > 0);
        assert!(single_out.stats.strength_reductions > 0);
        assert_eq!(single_out.stats.natural_loops, 1);

        for &(n, a, k) in &[(0i64, 5i64, 9i64), (1, 10, 20), (17, -3, 42)] {
            let args = [
                Val::Int(u128::from(u64::from_ne_bytes(n.to_ne_bytes()))),
                Val::Int(u128::from(u64::from_ne_bytes(a.to_ne_bytes()))),
                Val::Int(u128::from(u64::from_ne_bytes(k.to_ne_bytes()))),
            ];
            let r_ref = must_ok(eval::run_in(func.view(), &args, 100_000, alloc));
            let r_new = must_ok(eval::run_in(single_out.func.view(), &args, 100_000, alloc));
            assert_eq!(r_ref, r_new);
        }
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

            must_ok_msg(b.finish_verified(), "diamond contextual eq/diseq LIR verifies")
        };

        let out = must_ok_msg(
            aegraph_optimize(func.view(), AegraphOpts::new(true), alloc),
            "aegraph_optimize succeeds",
        );
        let ov = out.func.view();
        must_ok_msg(verify_in(ov, alloc), "optimized diamond IR verifies");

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
            let before = must_ok_msg(eval::run_in(func.view(), &args, 10_000, alloc), "eval before");
            let after = must_ok_msg(eval::run_in(ov, &args, 10_000, alloc), "eval after");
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

            must_ok_msg(b.finish_verified(), "transitive eq+diseq LIR verifies")
        };

        let trans_out = must_ok_msg(
            aegraph_optimize(trans_fn.view(), AegraphOpts::new(true), alloc),
            "transitive aegraph_optimize succeeds",
        );
        let tv = trans_out.func.view();
        must_ok_msg(verify_in(tv, alloc), "optimized transitive IR verifies");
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
            let before = must_ok_msg(eval::run_in(trans_fn.view(), &args, 10_000, alloc), "eval before");
            let after = must_ok_msg(eval::run_in(tv, &args, 10_000, alloc), "eval after");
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

            must_ok_msg(b.finish_verified(), "assume(x != 0) LIR verifies")
        };

        let out = must_ok_msg(
            aegraph_optimize(func.view(), AegraphOpts::new(true), alloc),
            "aegraph_optimize succeeds",
        );
        let ov = out.func.view();
        must_ok_msg(verify_in(ov, alloc), "optimized assume IR verifies");

        // Causal proof: dead trap block, branch, and redundant zero checks are all eliminated.
        assert!(
            out.stats.branches_folded >= 1,
            "expected redundant zero-check branch folded: branches_folded={}, insts={}->{}",
            out.stats.branches_folded,
            out.stats.insts_before,
            out.stats.insts_after,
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
            let before = must_ok_msg(eval::run_in(func.view(), &args, 10_000, alloc), "eval before");
            let after = must_ok_msg(eval::run_in(ov, &args, 10_000, alloc), "eval after");
            assert_eq!(after, before, "eval mismatch at x={xv}");
            let expected = u128::from(xv.wrapping_add(1));
            match &after {
                Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(expected)]),
                other => panic!("expected Returned, got {other:?}"),
            }
        }
        let ub_before = must_ok_msg(eval::run_in(func.view(), &[Val::Int(0)], 10_000, alloc), "eval ub before");
        let ub_after = must_ok_msg(eval::run_in(ov, &[Val::Int(0)], 10_000, alloc), "eval ub after");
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
            must_ok_msg(b.finish_verified(), "slot diseq LIR verifies")
        };

        let before = must_ok_msg(eval::run_in(func.view(), &[], 10_000, alloc), "eval before");
        let out = must_ok_msg(
            aegraph_optimize(func.view(), AegraphOpts::new(true), alloc),
            "aegraph_optimize slot diseq succeeds",
        );
        let ov = out.func.view();
        must_ok_msg(verify_in(ov, alloc), "optimized slot diseq IR verifies");
        let after = must_ok_msg(eval::run_in(ov, &[], 10_000, alloc), "eval after");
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
            must_ok_msg(b.finish_verified(), "ZST negative control LIR verifies")
        };

        // The LIR evaluator intentionally refuses comparing indeterminate ZST slot addresses:
        // both pre-opt and post-opt IR must preserve both `Op::Icmp`s (never folding to a const).
        assert!(
            eval::run_in(zst_fn.view(), &[], 10_000, alloc).is_err(),
            "ZST slot address comparison must remain indeterminate in eval before opt"
        );
        let zst_out = must_ok_msg(
            aegraph_optimize(zst_fn.view(), AegraphOpts::new(true), alloc),
            "aegraph_optimize ZST negative control succeeds",
        );
        let zv = zst_out.func.view();
        must_ok_msg(verify_in(zv, alloc), "optimized ZST negative control IR verifies");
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
