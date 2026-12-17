//! Verified integer rewrites with edge-scoped facts and bounded shared-DAG extraction.
//! General value numbering and reassociation belong to the canonical aegraph.
#![blaze::sans_io]

use core::fmt;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard};

use super::{
    aegraph::{is_commutative, try_emit_int_const},
    dce::{EdgeEdit, NONE as NONE_U32, copy_remapped_impl, push_inst_at},
    decode::const_int,
    value_info::{ValueInfo, eval_icmp_facts},
};
use crate::{
    Block, BlockKind, Flags, Func, IntCond, Op, Scalar, Ty, Value, VerifyError, View, guard_vec, verify_in,
    arith::{self, binary, compare as eval_icmp, mask as width_mask, sext as sign_extend},
    cfg::CfgAnalysis,
    func::{Conv, DataRec, DataRelocRec, RefKind, RefRec, SigId, SlotKind},
    op::{Target, Values},
};
use self::rule_data::RuleMatchEnv;

mod rule_data;
mod verified_rules;
#[cfg(test)]
mod tests;

/// Typed error returned if a rewrite pass produces unverifiable IR or exceeds a structural bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleError {
    Verify { pass: &'static str, error: VerifyError },
    Malformed { pass: &'static str, detail: &'static str },
}

impl fmt::Display for RuleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Verify { pass, error } => {
                write!(f, "Rewrite pass `{pass}` broke LIR verification: {error}")
            }
            Self::Malformed { pass, detail } => {
                write!(f, "Rewrite pass `{pass}` encountered malformed IR: {detail}")
            }
        }
    }
}

impl core::error::Error for RuleError {}

const RULE_BOUNDS: RuleError = RuleError::Malformed {
    pass: "rules", detail: "rewrite index or length outside its column or encoding",
};

// Bound speculative reservations. Scratch vectors grow only as rows are emitted.
const MAX_INITIAL_ROWS: usize = 4096;

/// Shared low-level columnar writer for LIR rewrite `Func<Alloc<'a>>` passes.
///
/// Supports deferred block-target patching and exact `Iconst`/`IconstWide` encoding so every
/// pass produces canonical, `verify_in`-valid LIR without duplicating column logic.
struct FuncWriter<'a> {
    func: Func<Alloc<'a>>,
}

impl<'a> FuncWriter<'a> {
    fn from_tables(view: View<'_>, alloc: Alloc<'a>) -> Self {
        let func = view.tables()
            .with_ops(&[], &[], &[], &[], &[], &[], &[], &[], &[])
            .to_func_in(alloc);
        Self { func }
    }

    #[inline]
    fn ptr_bits(&self) -> u32 {
        self.func.head.ptr_bits
    }

    /// Starts a new basic block in layout order and returns its `Block` index.
    #[inline]
    fn begin_block(&mut self, kind: BlockKind) -> Block {
        let idx = u32::try_from(self.func.block_starts.len()).unwrap_or(NONE_U32);
        self.func.block_starts.push(u32::try_from(self.func.ops.len()).unwrap_or(NONE_U32));
        self.func.block_kinds.push(kind.to_byte());
        Block(idx)
    }

    #[inline]
    fn push_raw(
        &mut self,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        attrs: u32,
        loc: u32,
    ) -> Value {
        Value(push_inst_at(&mut self.func, op, flags, ty, data, attrs, loc))
    }

    #[inline]
    fn param(&mut self, ty: Ty, loc: u32) -> Value {
        self.push_raw(Op::Param, Flags::NONE, ty, 0, 0, loc)
    }

    /// Emits a canonical `Op::Iconst` or `Op::IconstWide` obeying `verify.rs` width rules.
    fn iconst(&mut self, ty: Ty, value: u128, loc: u32) -> Result<Value, RuleError> {
        try_emit_int_const(&mut self.func, ty, value, loc)
            .map(Value)
            .map_err(|error| match error {
                super::SimplifyError::Refused { what, .. } => RuleError::Malformed { pass: "rules", detail: what },
                super::SimplifyError::Verify(error) => RuleError::Verify { pass: "rules", error },
                super::SimplifyError::Build(_) => RuleError::Malformed { pass: "rules", detail: "constant emission failed" },
            })
    }

    #[inline]
    fn unary(&mut self, op: Op, flags: Flags, ty: Ty, a: Value, loc: u32) -> Value {
        self.push_raw(op, flags, ty, a.0, 0, loc)
    }

    #[inline]
    fn binary(
        &mut self,
        op: Op,
        flags: Flags,
        ty: Ty,
        a: Value,
        b: Value,
        loc: u32,
    ) -> Value {
        let start = u32::try_from(self.func.extra.len()).unwrap_or(NONE_U32);
        self.func.extra.push(a.0);
        self.func.extra.push(b.0);
        self.push_raw(op, flags, ty, start, 0, loc)
    }

    #[inline]
    fn icmp(&mut self, cond: IntCond, a: Value, b: Value, loc: u32) -> Result<Value, RuleError> {
        let a_ty = Ty(*self.func.tys.get(a.index()).ok_or(RULE_BOUNDS)?);
        let res_ty = a_ty.with_elem(Scalar::I1);
        let start = u32::try_from(self.func.extra.len()).unwrap_or(NONE_U32);
        self.func.extra.push(cond.word());
        self.func.extra.push(a.0);
        self.func.extra.push(b.0);
        Ok(self.push_raw(Op::Icmp, Flags::NONE, res_ty, start, 0, loc))
    }

    #[inline]
    fn ptr_add(&mut self, flags: Flags, ptr: Value, offset: Value, loc: u32) -> Result<Value, RuleError> {
        let ty = Ty(*self.func.tys.get(ptr.index()).ok_or(RULE_BOUNDS)?);
        Ok(self.binary(Op::PtrAdd, flags, ty, ptr, offset, loc))
    }

    #[inline]
    fn load(
        &mut self,
        ty: Ty,
        flags: Flags,
        ptr: Value,
        offset: i32,
        attrs: u32,
        loc: u32,
    ) -> Value {
        let start = u32::try_from(self.func.extra.len()).unwrap_or(NONE_U32);
        self.func.extra.push(ptr.0);
        self.func.extra.push(u32::from_ne_bytes(offset.to_ne_bytes()));
        self.push_raw(Op::Load, flags, ty, start, attrs, loc)
    }

    #[inline]
    fn store(
        &mut self,
        flags: Flags,
        val: Value,
        ptr: Value,
        offset: i32,
        attrs: u32,
        loc: u32,
    ) -> Value {
        let start = u32::try_from(self.func.extra.len()).unwrap_or(NONE_U32);
        self.func.extra.push(val.0);
        self.func.extra.push(ptr.0);
        self.func.extra.push(u32::from_ne_bytes(offset.to_ne_bytes()));
        self.push_raw(Op::Store, flags, Ty::NONE, start, attrs, loc)
    }

    /// Emits `Op::Jump` and returns the index in `func.extra` of the target block word.
    fn jump(&mut self, target: Block, args: &[Value], loc: u32) -> usize {
        let start = self.func.extra.len();
        self.func.extra.push(target.0);
        self.func.extra.push(u32::try_from(args.len()).unwrap_or(NONE_U32));
        for &arg in args {
            self.func.extra.push(arg.0);
        }
        self.push_raw(Op::Jump, Flags::NONE, Ty::NONE, u32::try_from(start).unwrap_or(NONE_U32), 0, loc);
        start
    }

    /// Emits `Op::Br` and returns `(then_block_extra_idx, else_block_extra_idx)`.
    fn br(
        &mut self,
        flags: Flags,
        cond: Value,
        then_target: Block,
        then_args: &[Value],
        else_target: Block,
        else_args: &[Value],
        loc: u32,
    ) -> (usize, usize) {
        let start = self.func.extra.len();
        self.func.extra.push(cond.0);
        let then_at = self.func.extra.len();
        self.func.extra.push(then_target.0);
        self.func.extra.push(u32::try_from(then_args.len()).unwrap_or(NONE_U32));
        for &arg in then_args {
            self.func.extra.push(arg.0);
        }
        let else_at = self.func.extra.len();
        self.func.extra.push(else_target.0);
        self.func.extra.push(u32::try_from(else_args.len()).unwrap_or(NONE_U32));
        for &arg in else_args {
            self.func.extra.push(arg.0);
        }
        self.push_raw(Op::Br, flags, Ty::NONE, u32::try_from(start).unwrap_or(NONE_U32), 0, loc);
        (then_at, else_at)
    }

    fn ret(&mut self, vals: &[Value], loc: u32) {
        let start = u32::try_from(self.func.extra.len()).unwrap_or(NONE_U32);
        self.func.extra.push(u32::try_from(vals.len()).unwrap_or(NONE_U32));
        for &v in vals {
            self.func.extra.push(v.0);
        }
        self.push_raw(Op::Return, Flags::NONE, Ty::NONE, start, 0, loc);
    }

    fn copy_inst_remapped(
        &mut self,
        src: View<'_>,
        inst: usize,
        mut map_val: impl FnMut(u32) -> u32,
        mut map_block: impl FnMut(u32) -> u32,
        mut on_val_fixup: impl FnMut(FixupSite, u32),
        mut on_block_fixup: impl FnMut(FixupSite, u32),
    ) -> Value {
        let site = |extra, pos| if extra { FixupSite::Extra(pos) } else { FixupSite::Data(pos) };
        match copy_remapped_impl::<_, core::convert::Infallible>(
            &src,
            inst,
            &mut self.func,
            |old, extra, pos| {
                let mapped = map_val(old);
                if mapped == NONE_U32 {
                    on_val_fixup(site(extra, pos), old);
                }
                Ok(mapped)
            },
            |old, extra, pos| {
                let mapped = map_block(old);
                if mapped == NONE_U32 {
                    on_block_fixup(site(extra, pos), old);
                }
                Ok(mapped)
            },
            EdgeEdit::Keep,
        ) {
            Ok(value) => Value(value),
            Err(never) => match never {},
        }
    }

    #[inline]
    fn patch(&mut self, site: FixupSite, value: u32) -> Result<(), RuleError> {
        let word = match site {
            FixupSite::Data(idx) => self.func.data.get_mut(idx),
            FixupSite::Extra(idx) => self.func.extra.get_mut(idx),
        };
        *word.ok_or(RULE_BOUNDS)? = value;
        Ok(())
    }

    fn finish_verified(
        self,
        pass: &'static str,
    ) -> Result<Func<Alloc<'a>>, RuleError> {
        // A writer may defer an unencodable position as NONE_U32. Never publish it.
        for len in [self.func.ops.len(), self.func.block_starts.len(), self.func.extra.len()] {
            u32::try_from(len).map_err(|_| RULE_BOUNDS)?;
        }
        verify_in(self.func.view(), *self.func.allocator())
            .map_err(|error| RuleError::Verify { pass, error })?;
        Ok(self.func)
    }
}

/// Patch location for forward-referenced SSA values or blocks during layout-order rewriting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FixupSite {
    Data(usize),
    Extra(usize),
}

// Operations outside the transfer, folding and control-flow cases of this pass.
// Name each one so a new opcode requires a decision here.
macro_rules! other_egraph_ops {
    () => {
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
         | Op::Uninit | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat
         | Op::UsubSat | Op::SsubSat | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
         | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt
         | Op::Bswap | Op::Bitrev | Op::Fcmp | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi
         | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem
         | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs
         | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd
         | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed
         | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::Memcpy
         | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw
         | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
         | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
         | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul
         | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather
         | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Project
         | Op::ReturnAddress | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect
         | Op::TailCall | Op::TailCallIndirect | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast
         | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample
         | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore
    };
}

/// Deterministic O(N) fuel bounds for [`apply_rules`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RuleFuel {
    /// Hard ceiling on relational facts retained for one function.
    max_facts: u32,
    /// Hard ceiling on total rewrites applied in one pass.
    max_rewrites: u32,
}

impl Default for RuleFuel {
    fn default() -> Self {
        Self {
            max_facts: 2_048,
            max_rewrites: 8_192,
        }
    }
}

impl RuleFuel {
    pub const fn aggressive() -> Self {
        Self {
            max_facts: 4_096,
            max_rewrites: 16_384,
        }
    }
}

/// Maximum treewidth solved by exact bottom-up Statewalk DP before falling back to
/// bounded DAG-aware greedy extraction (bag size `<= 7`, `<= 128` bitmask states per bag).
const MAX_EXTRACTION_TREEWIDTH: usize = 6;

/// Rewrite counters used by the equivalence tests.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct RuleStats {
    pub egraph_rewrites_applied: u32,
    /// Number of rewrites applied directly by the Lean-4-verified rule table (`verified_rules.rs`).
    pub verified_rules_applied: u32,
    pub bce_checks_eliminated: u32,
    /// Number of folds, rewrites, or bounds-check eliminations enabled by dominator-scoped
    /// colored branch/switch facts (`x == c`, `x == y`, bitmasks, `i < len`).
    pub colored_branch_facts_used: u32,
    /// Number of non-trivial multi-choice E-Graph components extracted by exact Treewidth DP.
    pub treewidth_dp_extractions: u32,
    /// Total exact DAG cost units saved by Treewidth DP relative to local tree-greedy extraction.
    pub treewidth_dp_cost_saved: u32,
    /// Components exceeding [`MAX_EXTRACTION_TREEWIDTH`] (or component class cap) that fell back
    /// to bounded DAG-aware greedy extraction.
    pub treewidth_dp_fallbacks: u32,
    pub tagphi_promoted: u32,
    pub bump_rewrites: u32,
    pub slicecmp_inlined: u32,
    /// Dense switches lowered, including tables replaced by affine arithmetic.
    pub switch_lut_emitted: u32,
}

/// Output of [`apply_rules`].
#[cfg(test)]
struct RuleOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub stats: RuleStats,
    pub changed: bool,
}

/// Zero-cost strategy trait for DST planted-bug controls (Rule 78).
trait RulePlantPolicy {
    /// When `true` (test-only control), intentionally mis-proves `a <= b` as `a < b`.
    #[cfg(test)]
    const PLANT_UNSOUND_BCE: bool;
    /// When `true` (test-only control), intentionally leaks colored branch facts to sibling
    /// branches sharing the same immediate dominator.
    #[cfg(test)]
    const PLANT_LEAK_COLOR_ACROSS_BRANCHES: bool;
}

/// Production policy: zero planted bugs.
#[derive(Clone, Copy, Debug, Default)]
struct NoBcePlant;

impl RulePlantPolicy for NoBcePlant {
    #[cfg(test)]
    const PLANT_UNSOUND_BCE: bool = false;
    #[cfg(test)]
    const PLANT_LEAK_COLOR_ACROSS_BRANCHES: bool = false;
}

/// Test-only planted-bug control: mis-proves `i <= len` as `i < len`.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
struct UnsoundBcePlant;

#[cfg(test)]
impl RulePlantPolicy for UnsoundBcePlant {
    const PLANT_UNSOUND_BCE: bool = true;
    const PLANT_LEAK_COLOR_ACROSS_BRANCHES: bool = false;
}

/// Test-only planted-bug control: leaks colored branch facts across sibling branches (`then` -> `else`).
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
struct LeakColorAcrossBranches;

#[cfg(test)]
impl RulePlantPolicy for LeakColorAcrossBranches {
    const PLANT_UNSOUND_BCE: bool = false;
    const PLANT_LEAK_COLOR_ACROSS_BRANCHES: bool = true;
}

// ---------------------------------------------------------------------------
// Relational & SCEV Loop-Trip Bounds Facts
// ---------------------------------------------------------------------------

/// A relational comparison fact `lhs <cond> rhs` guaranteed to hold in every block
/// dominated by `dom_block` (and, when `after_inst` is `Some(i)`, strictly after instruction `i`
/// within `dom_block`).
#[derive(Clone, Copy, Debug)]
struct RelFact {
    dom_block: u32,
    after_inst: Option<usize>,
    cond: IntCond,
    lhs: u32,
    rhs: u32,
    /// `true` if derived transitively from a colored branch guard.
    from_colored_branch: bool,
}

// ---------------------------------------------------------------------------
// Colored / Versioned Branch-Fact Layer (Dominator-Tree Scoped, Zero Duplication)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Default)]
struct SlotTagHistory {
    escapes: bool,
    last_write: Option<(u32, usize)>,
}

fn direct_slot(view: View<'_>, ptr: Value) -> Option<u32> {
    (view.op(ptr.index()) == Op::SlotAddr).then(|| view.operands(ptr.index()).slot().0)
}

/// Include lifetime markers among the writes. Any use beyond a direct memory address
/// disqualifies the whole slot, including uses of another SlotAddr naming the same slot.
fn slot_tag_history(view: View<'_>, alloc: Alloc<'_>) -> Vec<SlotTagHistory> {
    let mut slots = with alloc = alloc {
        Vec::from_elem(SlotTagHistory::default(), view.slots.len())
    };
    if slots.is_empty() {
        return slots;
    }
    let mut stack_observable = false;
    for (slot, rec) in slots.as_mut_slice().iter_mut().zip(view.slots) {
        slot.escapes = SlotKind::from_byte(rec.kind) == Some(SlotKind::WorkgroupShared);
    }
    let Ok(blocks) = u32::try_from(view.blocks()) else {
        for slot in slots.as_mut_slice() { slot.escapes = true; }
        return slots;
    };
    for b in 0..blocks {
        for inst in view.block(Block(b)) {
            let mut o = view.operands(inst);
            let mut written = None;
            let address = match view.op(inst) {
                Op::Load => Some(o.value()),
                Op::Store => {
                    let val = o.value();
                    if let Some(slot) = direct_slot(view, val) {
                        if let Some(row) = slots.get_mut(slot as usize) { row.escapes = true; }
                        else { stack_observable = true; }
                    }
                    let ptr = o.value();
                    written = direct_slot(view, ptr);
                    Some(ptr)
                }
                Op::SlotLive | Op::SlotDead => {
                    written = Some(o.slot().0);
                    None
                }
                Op::Asm | Op::AsmBr | Op::StackPointer | Op::FrameAddress => {
                    stack_observable = true;
                    None
                }
                other_egraph_ops!() | Op::Rotl | Op::Rotr | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                 | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                 | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select | Op::Zext
                 | Op::Sext | Op::Trunc | Op::Jump | Op::Br | Op::Switch | Op::Return => None,
            };
            if let Some(slot) = written {
                let Some(history) = slots.get_mut(slot as usize) else {
                    stack_observable = true;
                    break;
                };
                let block = match history.last_write {
                    Some((previous, _)) if previous != b => NONE_U32,
                    Some(_) | None => b,
                };
                history.last_write = Some((block, inst));
            }
            view.each_value(inst, |v| {
                if address != Some(Value(v)) {
                    if let Some(slot) = direct_slot(view, Value(v)) {
                        if let Some(row) = slots.get_mut(slot as usize) { row.escapes = true; }
                        else { stack_observable = true; }
                    }
                }
            });
        }
    }
    if stack_observable {
        for slot in slots.as_mut_slice() {
            slot.escapes = true;
        }
    }
    slots
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct SlotTag {
    slot: u32,
    offset: i32,
    ty: Ty,
}

fn slot_tag_load(view: View<'_>, inst: usize, slots: &[SlotTagHistory]) -> Option<SlotTag> {
    if view.op(inst) != Op::Load || view.flags(inst) != Flags::NONE {
        return None;
    }
    let ty = view.ty(Value(u32::try_from(inst).ok()?));
    if !ty.is_scalar() || !ty.is_int() {
        return None;
    }
    let mut o = view.operands(inst);
    let slot = direct_slot(view, o.value())?;
    let offset = o.offset();
    let bytes = crate::arith::ceil_div_u32(ty.bits(view.head.ptr_bits), 8);
    let record = view.slots.get(slot as usize)?;
    let byte_offset = u64::try_from(offset).ok()?;
    if slots.get(slot as usize)?.escapes
        || byte_offset + u64::from(bytes) > u64::from(record.size)
    {
        return None;
    }
    if view.mem_attrs(inst).is_some_and(|attrs| {
        attrs.range != 0
            || attrs.bits != 0
            || attrs.pointee_align != 0
            || attrs.src_align != 0
            || attrs.align > record.align
            || u32::from(attrs.align) > byte_offset.trailing_zeros()
    }) {
        return None;
    }
    Some(SlotTag { slot, offset, ty })
}

fn branch_slot_fact(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    slots: &[SlotTagHistory],
    source: u32,
    value: Value,
    const_val: u128,
) -> Option<ColoredFact> {
    let SlotTag { slot, offset, ty } = slot_tag_load(view, value.index(), slots)?;
    // The only writing block dominates the branch. Any path from that block to
    // a colored use must traverse the colored edge, refreshing the fact.
    let (writer, last) = slots.get(slot as usize)?.last_write?;
    if writer == NONE_U32
        || !cfg.dominates(writer, source)
        || !view.block(Block(source)).contains(&value.index())
        || (writer == source && last >= value.index())
    {
        return None;
    }
    Some(ColoredFact::SlotTagConst { slot, offset, const_val, width: ty.bits(view.head.ptr_bits) })
}

/// An overlapping write either supplies the whole tag or kills it.
fn slot_tag_write(view: View<'_>, inst: usize, tag: SlotTag) -> Option<Option<Value>> {
    let mut o = view.operands(inst);
    match view.op(inst) {
        Op::SlotLive | Op::SlotDead => (o.slot().0 == tag.slot).then_some(None),
        Op::Store => {
            let value = o.value();
            if direct_slot(view, o.value()) != Some(tag.slot) {
                return None;
            }
            let offset = o.offset();
            let ty = view.ty(value);
            if offset == tag.offset && ty == tag.ty {
                return Some(Some(value));
            }
            let bits = ty.bits(view.head.ptr_bits);
            if !ty.is_scalar() || bits == 0 {
                return Some(None);
            }
            let start = i64::from(offset);
            let end = start + i64::from(crate::arith::ceil_div_u32(bits, 8));
            let tag_start = i64::from(tag.offset);
            let tag_end = tag_start + i64::from(crate::arith::ceil_div_u32(tag.ty.bits(view.head.ptr_bits), 8));
            (start < tag_end && tag_start < end).then_some(None)
        }
        other_egraph_ops!() | Op::Rotl | Op::Rotr | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem
         | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Umin
         | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc
         | Op::Load | Op::Asm | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
         | Op::Return | Op::AsmBr => None,
    }
}

const MAX_TAG_PHIS: usize = 8;

/// One full CFG scan per candidate, capped independently of function size.
fn promote_enum_slot_tags<'a>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    limit: u32,
    alloc: Alloc<'a>,
) -> Result<Option<(Func<Alloc<'a>>, u32)>, RuleError> {
    if limit == 0 || view.slots.is_empty() || !view.ops.contains(&Op::Load.to_byte()) {
        return Ok(None);
    }
    let slots = guard_vec(slot_tag_history(view, alloc), alloc);
    let n = view.blocks();
    let mut nearest_merge = guard_vec(with alloc = alloc { Vec::from_elem(0u32, n) }, alloc);
    let mut phis = [(0u32, 0usize); MAX_TAG_PHIS];
    let mut phi_count = 0;
    let mut inputs = guard_vec(
        with alloc = alloc { Vec::from_elem([NONE_U32; MAX_TAG_PHIS], n) },
        alloc,
    );
    let mut replacements = guard_vec(
        with alloc = alloc { Vec::from_elem(u8::MAX, view.len()) },
        alloc,
    );
    let mut writes = guard_vec(
        with alloc = alloc { Vec::from_elem((usize::MAX, None::<Value>), n) },
        alloc,
    );
    let mut dirty = guard_vec(with alloc = alloc { Vec::from_elem(false, n) }, alloc);
    let mut work = guard_vec(with alloc = alloc { Vec::with_capacity(n.min(MAX_INITIAL_ROWS)) }, alloc);
    for &b in &cfg.rpo {
        if b != 0 {
            *nearest_merge.get_mut(b as usize).ok_or(RULE_BOUNDS)? = if cfg.preds(b).len() >= 2
                && cfg.preds(b).iter().all(|&p| {
                    matches!(view.op(view.terminator(Block(p))), Op::Jump | Op::Br)
                })
            {
                b
            } else {
                *nearest_merge.get(cfg.idom(b) as usize).ok_or(RULE_BOUNDS)?
            };
        }
    }

    let mut attempts = limit.min(u32::try_from(MAX_TAG_PHIS).map_err(|_| RULE_BOUNDS)?);
    let mut promoted = 0;
    'candidates: for &b in &cfg.rpo {
        let merge = *nearest_merge.get(b as usize).ok_or(RULE_BOUNDS)?;
        if merge == 0 {
            continue;
        }
        for inst in view.block(Block(b)) {
            if attempts == 0 || promoted == limit {
                break 'candidates;
            }
            if *replacements.get(inst).ok_or(RULE_BOUNDS)? != u8::MAX {
                continue;
            }
            let Some(tag) = slot_tag_load(view, inst, slots.as_slice()) else { continue };
            attempts -= 1;
            for &block in &cfg.rpo {
                let mut first = usize::MAX;
                let mut last_value = None;
                for at in view.block(Block(block)) {
                    if let Some(value) = slot_tag_write(view, at, tag) {
                        first = first.min(at);
                        last_value = value;
                    }
                }
                *writes.get_mut(block as usize).ok_or(RULE_BOUNDS)? = (first, last_value);
            }
            let tag_input = |p: u32| writes.as_slice().get(p as usize).and_then(|row| row.1);
            if cfg.preds(merge).iter().any(|&p| tag_input(p).is_none()) {
                continue;
            }

            // A write can poison successors until the next visit to the merge,
            // where the incoming edge supplies a fresh value.
            dirty.as_mut_slice().fill(false);
            for &block in &cfg.rpo {
                if writes.get(block as usize).ok_or(RULE_BOUNDS)?.0 != usize::MAX && cfg.dominates(merge, block) {
                    with alloc = alloc { work.push(block); }
                }
            }
            while let Some(block) = work.pop() {
                for &succ in cfg.succs(block) {
                    if succ != merge && cfg.dominates(merge, succ) && !*dirty.get(succ as usize).ok_or(RULE_BOUNDS)? {
                        *dirty.get_mut(succ as usize).ok_or(RULE_BOUNDS)? = true;
                        with alloc = alloc { work.push(succ); }
                    }
                }
            }
            if *dirty.get(b as usize).ok_or(RULE_BOUNDS)? || inst >= writes.get(b as usize).ok_or(RULE_BOUNDS)?.0 {
                continue;
            }
            let phi = phi_count;
            *phis.get_mut(phi).ok_or(RULE_BOUNDS)? = (merge, inst);
            phi_count += 1;
            for &pred in cfg.preds(merge) {
                let value = tag_input(pred).ok_or(RuleError::Malformed {
                    pass: "rules_tagphi",
                    detail: "missing predecessor tag input",
                })?;
                *inputs.get_mut(pred as usize).ok_or(RULE_BOUNDS)?.get_mut(phi).ok_or(RULE_BOUNDS)? = value.0;
            }
            for &block in &cfg.rpo {
                if *dirty.get(block as usize).ok_or(RULE_BOUNDS)? || !cfg.dominates(merge, block) {
                    continue;
                }
                let stop = writes.get(block as usize).ok_or(RULE_BOUNDS)?.0;
                for at in view.block(Block(block)).take_while(|&at| at < stop) {
                    if *replacements.get(at).ok_or(RULE_BOUNDS)? == u8::MAX
                        && slot_tag_load(view, at, slots.as_slice()) == Some(tag)
                    {
                        *replacements.get_mut(at).ok_or(RULE_BOUNDS)? = u8::try_from(phi).map_err(|_| RULE_BOUNDS)?;
                        promoted += 1;
                        if promoted == limit {
                            break 'candidates;
                        }
                    }
                }
            }
        }
    }
    if promoted == 0 {
        return Ok(None);
    }

    let mut writer = FuncWriter::from_tables(view, alloc);
    let mut blocks = guard_vec(with alloc = alloc { Vec::from_elem(NONE_U32, n) }, alloc);
    let mut values = guard_vec(with alloc = alloc { Vec::from_elem(NONE_U32, view.len()) }, alloc);
    let mut params = [NONE_U32; MAX_TAG_PHIS];
    let phis = phis.get(..phi_count).ok_or(RULE_BOUNDS)?;
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity((view.len() / 4 + 8).min(MAX_INITIAL_ROWS)) }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n.saturating_add(8).min(MAX_INITIAL_ROWS)) }, alloc);
    for &b in &cfg.rpo {
        let block = Block(b);
        *blocks.get_mut(b as usize).ok_or(RULE_BOUNDS)? = writer.begin_block(view.block_kind(block)).0;
        let params_end = view.params(block).end;
        for inst in view.block(block) {
            if inst == params_end {
                for (phi, &(merge, load)) in phis.iter().enumerate() {
                    if merge == b {
                        *params.get_mut(phi).ok_or(RULE_BOUNDS)? = writer.param(view.ty(Value(u32::try_from(load).map_err(|_| RULE_BOUNDS)?)), *view.locs.get(load).ok_or(RULE_BOUNDS)?).0;
                    }
                }
            }
            let phi = *replacements.get(inst).ok_or(RULE_BOUNDS)?;
            if phi != u8::MAX {
                *values.get_mut(inst).ok_or(RULE_BOUNDS)? = *params.get(phi as usize).ok_or(RULE_BOUNDS)?;
                continue;
            }
            let op = view.op(inst);
            if inst == view.terminator(block)
                && inputs.get(b as usize).ok_or(RULE_BOUNDS)?.iter().take(phi_count).any(|&v| v != NONE_U32)
            {
                let mut o = view.operands(inst);
                let start = writer.func.extra.len();
                if op == Op::Br {
                    let cond = o.value();
                    writer.func.extra.push(*values.get(cond.index()).ok_or(RULE_BOUNDS)?);
                    if *values.get(cond.index()).ok_or(RULE_BOUNDS)? == NONE_U32 {
                        with alloc = alloc { val_fixups.push((FixupSite::Extra(start), cond.0)); }
                    }
                }
                let edge_count = if op == Op::Br { 2 } else { 1 };
                for _ in 0..edge_count {
                    let target = o.target();
                    let tags = phis.iter().zip(*inputs.get(b as usize).ok_or(RULE_BOUNDS)?).filter_map(|(&(merge, _), v)| {
                        (target.block.0 == merge).then_some(Value(v))
                    });
                    let at = writer.func.extra.len();
                    let dest = *blocks.get(target.block.index()).ok_or(RULE_BOUNDS)?;
                    writer.func.extra.push(dest);
                    let count = target.args.len().checked_add(tags.clone().count()).ok_or(RULE_BOUNDS)?;
                    writer.func.extra.push(u32::try_from(count).map_err(|_| RULE_BOUNDS)?);
                    if dest == NONE_U32 {
                        with alloc = alloc { blk_fixups.push((FixupSite::Extra(at), target.block.0)); }
                    }
                    for (i, arg) in target.args.iter().chain(tags).enumerate() {
                        let mapped = *values.get(arg.index()).ok_or(RULE_BOUNDS)?;
                        writer.func.extra.push(mapped);
                        if mapped == NONE_U32 {
                            with alloc = alloc { val_fixups.push((FixupSite::Extra(at + 2 + i), arg.0)); }
                        }
                    }
                }
                writer.push_raw(op, view.flags(inst), Ty::NONE, u32::try_from(start).map_err(|_| RULE_BOUNDS)?, 0, *view.locs.get(inst).ok_or(RULE_BOUNDS)?);
                continue;
            }
            let value = writer.copy_inst_remapped(
                view, inst,
                |v| values.get(v as usize).copied().unwrap_or(NONE_U32),
                |b| blocks.get(b as usize).copied().unwrap_or(NONE_U32),
                |site, v| with alloc = alloc { val_fixups.push((site, v)); },
                |site, b| with alloc = alloc { blk_fixups.push((site, b)); },
            );
            *values.get_mut(inst).ok_or(RULE_BOUNDS)? = value.0;
        }
    }
    for &(site, v) in val_fixups.as_slice() {
        writer.patch(site, *values.get(v as usize).ok_or(RULE_BOUNDS)?)?;
    }
    for &(site, b) in blk_fixups.as_slice() {
        writer.patch(site, *blocks.get(b as usize).ok_or(RULE_BOUNDS)?)?;
    }
    Ok(Some((writer.finish_verified("rules_tagphi")?, promoted)))
}

/// A path-scoped fact attached to one block color (strictly valid in `color` and all blocks
/// dominated by `color`, never mutating the uncolored base E-Graph or leaking to siblings/merges).
#[derive(Clone, Copy, Debug)]
enum ColoredFact {
    /// Path-local equality `val == const_val` (e.g. `if x == 0`, `match opt_tag { Some => ... }`).
    EqConst { val: u32, const_val: u128, width: u32 },
    SlotTagConst { slot: u32, offset: i32, const_val: u128, width: u32 },
    /// Path-local variable equality `a == b` (color-scoped e-class union).
    EqVar { a: u32, b: u32 },
    /// Path-local relational guard `cond(lhs, rhs)` (e.g. `i < len`).
    Rel { cond: IntCond, lhs: u32, rhs: u32 },
}

/// Lightweight dominator-tree branch-color scope table stored in flat CSR `cap::Vec`s.
///
/// Each reachable block `b` owns color `b` whose parent is `cfg.idom(b)`. Querying at `at_block`
/// walks strictly along `at_block`'s dominator chain (`O(dom_depth)`), so sibling branches and
/// post-diamond merge blocks are isolated by construction.
struct ColoredBranchLayer {
    facts: Vec<ColoredFact>,
    /// CSR offsets of length `n_blocks + 1`: facts for block `b` live at `block_start[b]..block_start[b+1]`.
    block_start: Vec<u32>,
    /// Immediate dominator (`color_parent[0] = NONE_U32`).
    color_parent: Vec<u32>,
}

impl ColoredBranchLayer {
    #[blaze::consumes]
    fn drop_with_alloc(self, alloc: Alloc<'_>) {
        self.facts.drop_with(alloc);
        self.block_start.drop_with(alloc);
        self.color_parent.drop_with(alloc);
    }

    #[inline]
    fn facts_for_color(&self, block: u32) -> &[ColoredFact] {
        let b = block as usize;
        let Some(&start) = self.block_start.get(b) else { return &[] };
        let Some(&end) = self.block_start.get(b.saturating_add(1)) else { return &[] };
        self.facts.get(start as usize..end as usize).unwrap_or(&[])
    }

    /// Visits every color scope active at `at_block` (walking up the dominator tree).
    /// Returns early as soon as `f` returns `true`.
    #[inline]
    fn for_each_active_color<P: RulePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        mut f: impl FnMut(u32) -> bool,
    ) {
        // Bound each query even in a chain of single-successor blocks. Older
        // facts outside the window are unavailable for this proof.
        let max_steps = self.color_parent.len().min(64);
        let mut cur = at_block;
        for _ in 0..max_steps {
            if (cur as usize) >= self.color_parent.len() {
                break;
            }
            if f(cur) {
                return;
            }
            let Some(&parent) = self.color_parent.get(cur as usize) else { break };
            #[cfg(test)]
            if P::PLANT_LEAK_COLOR_ACROSS_BRANCHES && parent != NONE_U32 {
                // Planted-bug control: erroneously visit sibling branch colors sharing `parent`!
                for &sib in cfg.dom_children(parent).iter().take(64) {
                    if sib != cur && (sib as usize) < self.color_parent.len() && f(sib) {
                        return;
                    }
                }
            }
            #[cfg(not(test))]
            let _ = cfg;
            if parent == NONE_U32 || parent == cur {
                break;
            }
            cur = parent;
        }
    }

    /// Harvests dominator-scoped colored facts from single-predecessor `Op::Br` edges and
    /// unique single-predecessor `Op::Switch` arms (`match` / enum tag guards).
    fn build(
        view: View<'_>,
        cfg: &CfgAnalysis<Alloc<'_>>,
        slots: &[SlotTagHistory],
        fact_cap: usize,
        alloc: Alloc<'_>,
    ) -> Result<Self, RuleError> {
        let n_blocks = view.blocks();
        let mut color_parent = guard_vec(with alloc = alloc { Vec::from_elem(NONE_U32, n_blocks) }, alloc);
        for &b_u32 in &cfg.rpo {
            if b_u32 != 0 && (b_u32 as usize) < n_blocks {
                *color_parent.get_mut(b_u32 as usize).ok_or(RULE_BOUNDS)? = cfg.idom(b_u32);
            }
        }

        let mut raw = guard_vec(Vec::<(u32, ColoredFact)>::new(), alloc);
        let mut target_hits = guard_vec(Vec::<u8>::new(), alloc);
        let push_raw = |raw: &mut Vec<(u32, ColoredFact)>, blk: u32, fact: ColoredFact| {
            if raw.len() < fact_cap && (blk as usize) < n_blocks {
                with alloc = alloc {
                    raw.push((blk, fact));
                }
            }
        };
        let push_slot = |raw: &mut Vec<(u32, ColoredFact)>, source, target, value, constant| {
            if let Some(fact) = branch_slot_fact(view, cfg, slots, source, value, constant) {
                push_raw(raw, target, fact);
            }
        };

        for &b_u32 in &cfg.rpo {
            if raw.len() >= fact_cap {
                break;
            }
            let range = view.block(Block(b_u32));
            if range.is_empty() {
                continue;
            }
            let term = range.end - 1;
            match view.op(term) {
                Op::Br => {
                    let mut o = view.operands(term);
                    let cond_v = o.value();
                    let then_b = o.target().block.0;
                    let else_b = o.target().block.0;
                    if then_b == else_b {
                        continue;
                    }
                    if view.op(cond_v.index()) != Op::Icmp {
                        for (target, constant) in [(then_b, 1), (else_b, 0)] {
                            if cfg.preds(target).len() == 1 {
                                push_slot(&mut raw, b_u32, target, cond_v, constant);
                            }
                        }
                        continue;
                    }
                    let mut co = view.operands(cond_v.index());
                    let c = co.int_cond();
                    let lhs = co.value().0;
                    let rhs = co.value().0;
                    let lhs_ty = view.ty(Value(lhs));
                    if !lhs_ty.is_scalar() || !lhs_ty.is_int() {
                        continue;
                    }
                    let width = lhs_ty.bits(view.head.ptr_bits);
                    let wmask = width_mask(width);
                    let cl = const_int(&view, lhs as usize).map(|(v, _)| v & wmask);
                    let cr = const_int(&view, rhs as usize).map(|(v, _)| v & wmask);

                    for (target, eff_cond) in [(then_b, c), (else_b, IntCond::invert(c))] {
                        if (target as usize) >= n_blocks || cfg.preds(target).len() != 1 {
                            continue;
                        }
                        push_raw(
                            &mut raw,
                            target,
                            ColoredFact::Rel { cond: eff_cond, lhs, rhs },
                        );

                        // Extract equality, constant and slot facts.
                        if eff_cond == IntCond::Eq {
                            if let Some(cv) = cr {
                                push_slot(&mut raw, b_u32, target, Value(lhs), cv);
                            }
                            if let Some(cv) = cl {
                                push_slot(&mut raw, b_u32, target, Value(rhs), cv);
                            }
                            if let Some(cv) = cr {
                                if cl.is_none() {
                                    push_raw(
                                        &mut raw,
                                        target,
                                        ColoredFact::EqConst { val: lhs, const_val: cv, width },
                                    );
                                }
                            } else if let Some(cv) = cl {
                                push_raw(
                                    &mut raw,
                                    target,
                                    ColoredFact::EqConst { val: rhs, const_val: cv, width },
                                );
                            } else if lhs != rhs {
                                push_raw(&mut raw, target, ColoredFact::EqVar { a: lhs, b: rhs });
                            }
                        }
                    }
                }
                Op::Switch => {
                    let mut o = view.operands(term);
                    let scrutinee = o.value();
                    let s_ty = view.ty(scrutinee);
                    if !s_ty.is_scalar() || !s_ty.is_int() {
                        continue;
                    }
                    let width = s_ty.bits(view.head.ptr_bits);
                    let wmask = width_mask(width);
                    let default_blk = o.target().block.0;

                    // A sole-predecessor target belongs to only one reachable
                    // switch, so retain counts across switches without clearing.
                    if target_hits.is_empty() {
                        with alloc = alloc { target_hits.resize(n_blocks, 0); }
                    }
                    let cases = o.cases(scrutinee);
                    for (_, to) in cases {
                        let hits = target_hits.get_mut(to.block.index()).ok_or(RULE_BOUNDS)?;
                        *hits = hits.saturating_add(1);
                    }

                    for (words, to) in cases {
                        let tb = to.block.0;
                        if tb == default_blk
                            || cfg.preds(tb).len() != 1
                            || target_hits.get(to.block.index()) != Some(&1)
                        {
                            continue;
                        }
                        let case_val = words
                            .iter()
                            .rev()
                            .fold(0u128, |acc, &word| (acc << 32) | u128::from(word))
                            & wmask;
                        push_slot(&mut raw, b_u32, tb, scrutinee, case_val);
                        push_raw(
                            &mut raw,
                            tb,
                            ColoredFact::EqConst { val: scrutinee.0, const_val: case_val, width },
                        );
                    }
                }
                other_egraph_ops!() | Op::Rotl | Op::Rotr | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                 | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                 | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select | Op::Zext
                 | Op::Sext | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm
                 | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Return | Op::AsmBr => {}
            }
        }

        // Pack into flat CSR layout indexed by block color.
        let mut counts = guard_vec(with alloc = alloc { Vec::from_elem(0u32, n_blocks) }, alloc);
        for &(blk, _) in raw.as_slice() {
            *counts.get_mut(blk as usize).ok_or(RULE_BOUNDS)? += 1;
        }
        let offsets = n_blocks.checked_add(1).ok_or(RULE_BOUNDS)?;
        let mut block_start = guard_vec(with alloc = alloc { Vec::from_elem(0u32, offsets) }, alloc);
        let mut running = 0u32;
        for (start, &count) in block_start.iter_mut().zip(counts.iter()) {
            *start = running;
            running += count;
        }
        *block_start.last_mut().ok_or(RULE_BOUNDS)? = running;

        let mut write_pos = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks.min(MAX_INITIAL_ROWS)) }, alloc);
        for &start in block_start.iter().take(n_blocks) {
            with alloc = alloc {
                write_pos.push(start);
            }
        }
        let dummy = ColoredFact::EqVar { a: 0, b: 0 };
        let mut facts = guard_vec(with alloc = alloc { Vec::from_elem(dummy, running as usize) }, alloc);
        for &(blk, fact) in raw.as_slice() {
            let pos = write_pos.get_mut(blk as usize).ok_or(RULE_BOUNDS)?;
            *facts.get_mut(*pos as usize).ok_or(RULE_BOUNDS)? = fact;
            *pos += 1;
        }

        Ok(Self {
            facts: facts.into_inner(),
            block_start: block_start.into_inner(),
            color_parent: color_parent.into_inner(),
        })
    }

    fn slot_const_in_color<P: RulePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        block: u32,
        tag: SlotTag,
        width: u32,
        fuel: &mut usize,
    ) -> Option<u128> {
        let mut result = None;
        self.for_each_active_color::<P>(cfg, block, |color| {
            let facts = self.facts_for_color(color);
            let cost = facts.len() + 1;
            if *fuel < cost {
                *fuel = 0;
                return true;
            }
            *fuel -= cost;
            for &fact in facts {
                if let ColoredFact::SlotTagConst { slot, offset, const_val, width: fact_width } = fact {
                    if slot == tag.slot && offset == tag.offset && fact_width == width {
                        result = Some(const_val);
                        return true;
                    }
                }
            }
            false
        });
        result
    }

    /// Checks whether `a` and `b` are provably equal inside `at_block`'s color scope
    /// (zero-alloc bounded BFS over active `ColoredFact::EqVar` equalities).
    fn vars_equal_in_color<P: RulePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        a: u32,
        b: u32,
    ) -> bool {
        if a == b {
            return true;
        }
        let mut visited = [NONE_U32; 8];
        if let Some(first) = visited.first_mut() { *first = a; }
        let mut count = 1usize;
        let mut head = 0usize;
        while head < count && head < 4 {
            let Some(&cur) = visited.get(head) else { return false };
            head += 1;
            let mut found = false;
            self.for_each_active_color::<P>(cfg, at_block, |col| {
                for &fact in self.facts_for_color(col) {
                    if let ColoredFact::EqVar { a: ea, b: eb } = fact {
                        let next = if ea == cur {
                            Some(eb)
                        } else if eb == cur {
                            Some(ea)
                        } else {
                            None
                        };
                        if let Some(nv) = next {
                            if nv == b {
                                found = true;
                                return true;
                            }
                            let mut seen = false;
                            for &v in visited.iter().take(count) {
                                if v == nv {
                                    seen = true;
                                    break;
                                }
                            }
                            if !seen && count < visited.len() {
                                let Some(slot) = visited.get_mut(count) else { return false };
                                *slot = nv;
                                count += 1;
                            }
                        }
                    }
                }
                false
            });
            if found {
                return true;
            }
        }
        false
    }

    /// Returns a constant value for `v` provable strictly inside `at_block`'s color scope
    /// (direct `EqConst` or via 1-hop `EqVar` equality).
    fn const_in_color<P: RulePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        v: u32,
    ) -> Option<(u128, u32)> {
        let mut direct: Option<(u128, u32)> = None;
        self.for_each_active_color::<P>(cfg, at_block, |col| {
            for &fact in self.facts_for_color(col) {
                if let ColoredFact::EqConst { val, const_val, width } = fact {
                    if val == v {
                        direct = Some((const_val, width));
                        return true;
                    }
                }
            }
            false
        });
        if direct.is_some() {
            return direct;
        }
        // Check 1-hop `EqVar` companions.
        let mut via_eq: Option<(u128, u32)> = None;
        self.for_each_active_color::<P>(cfg, at_block, |col| {
            for &fact in self.facts_for_color(col) {
                if let ColoredFact::EqConst { val, const_val, width } = fact {
                    if val != v && self.vars_equal_in_color::<P>(cfg, at_block, v, val) {
                        via_eq = Some((const_val, width));
                        return true;
                    }
                }
            }
            false
        });
        via_eq
    }

    /// Attempts to prove `cond(lhs, rhs)` strictly inside `at_block`'s color scope using
    /// color-scoped equalities and branch-guard relations.
    fn prove_icmp_in_color<P: RulePlantPolicy>(
        &self,
        cfg: &CfgAnalysis<Alloc<'_>>,
        at_block: u32,
        cond: IntCond,
        lhs: u32,
        rhs: u32,
        rel_fuel: &mut usize,
    ) -> Option<bool> {
        // 1. Colored variable equivalence: `a == b` in this color scope.
        if lhs != rhs && self.vars_equal_in_color::<P>(cfg, at_block, lhs, rhs) {
            return Some(matches!(
                cond,
                IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
            ));
        }

        // 3. Dominator-scoped relational branch guards (with colored `EqVar` transfer).
        let mut proven: Option<bool> = None;
        self.for_each_active_color::<P>(cfg, at_block, |col| {
            for &fact in self.facts_for_color(col) {
                if *rel_fuel == 0 {
                    return true;
                }
                if let ColoredFact::Rel { cond: fc, lhs: fl, rhs: fr } = fact {
                    *rel_fuel -= 1;
                    if let Some(res) = rel_implies::<P>(fc, fl, fr, cond, lhs, rhs) {
                        proven = Some(res);
                        return true;
                    }
                    // Colored e-class transfer: if `fl == lhs` (or `fr == rhs`) in this color.
                    let norm_l = if fl != lhs && self.vars_equal_in_color::<P>(cfg, at_block, fl, lhs)
                    {
                        lhs
                    } else if fl != rhs && self.vars_equal_in_color::<P>(cfg, at_block, fl, rhs) {
                        rhs
                    } else {
                        fl
                    };
                    let norm_r = if fr != rhs && self.vars_equal_in_color::<P>(cfg, at_block, fr, rhs)
                    {
                        rhs
                    } else if fr != lhs && self.vars_equal_in_color::<P>(cfg, at_block, fr, lhs) {
                        lhs
                    } else {
                        fr
                    };
                    if norm_l != fl || norm_r != fr {
                        if let Some(res) = rel_implies::<P>(fc, norm_l, norm_r, cond, lhs, rhs) {
                            proven = Some(res);
                            return true;
                        }
                    }
                }
            }
            false
        });
        proven
    }
}

/// Checks whether a relational fact `(f_lhs f_cond f_rhs)` directly implies `query_cond(q_lhs, q_rhs)`.
fn rel_implies<P: RulePlantPolicy>(
    f_cond: IntCond,
    f_lhs: u32,
    f_rhs: u32,
    q_cond: IntCond,
    q_lhs: u32,
    q_rhs: u32,
) -> Option<bool> {
    // Normalize swapped direction.
    let (fc, fl, fr) = if f_lhs == q_lhs && f_rhs == q_rhs {
        (f_cond, f_lhs, f_rhs)
    } else if f_lhs == q_rhs && f_rhs == q_lhs {
        (IntCond::swap(f_cond), f_rhs, f_lhs)
    } else {
        return None;
    };
    let _ = (fl, fr);
    if fc == q_cond {
        return Some(true);
    }
    if IntCond::invert(fc) == q_cond {
        return Some(false);
    }
    #[cfg(test)]
    if P::PLANT_UNSOUND_BCE {
        if matches!((fc, q_cond), (IntCond::Ule, IntCond::Ult) | (IntCond::Sle, IntCond::Slt)) {
            return Some(true);
        }
        if matches!((fc, q_cond), (IntCond::Ule, IntCond::Uge) | (IntCond::Sle, IntCond::Sge)) {
            return Some(false);
        }
    }
    match (fc, q_cond) {
        // Strict inequality implies non-strict and inequality.
        (IntCond::Ult, IntCond::Ule | IntCond::Ne) => Some(true),
        (IntCond::Ult, IntCond::Ugt | IntCond::Eq) => Some(false),
        (IntCond::Ugt, IntCond::Uge | IntCond::Ne) => Some(true),
        (IntCond::Ugt, IntCond::Ult | IntCond::Eq) => Some(false),
        (IntCond::Slt, IntCond::Sle | IntCond::Ne) => Some(true),
        (IntCond::Slt, IntCond::Sgt | IntCond::Eq) => Some(false),
        (IntCond::Sgt, IntCond::Sge | IntCond::Ne) => Some(true),
        (IntCond::Sgt, IntCond::Slt | IntCond::Eq) => Some(false),
        (IntCond::Eq, IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge) => Some(true),
        (IntCond::Eq, IntCond::Ult | IntCond::Ugt | IntCond::Slt | IntCond::Sgt) => Some(false),
        (IntCond::Ne | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge, _)
        | (IntCond::Eq, IntCond::Eq | IntCond::Ne)
        | (IntCond::Ult, IntCond::Ult | IntCond::Uge)
        | (IntCond::Ugt, IntCond::Ugt | IntCond::Ule)
        | (IntCond::Slt, IntCond::Slt | IntCond::Sge)
        | (IntCond::Sgt, IntCond::Sgt | IntCond::Sle)
        | (IntCond::Ult | IntCond::Ugt, IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge)
        | (IntCond::Slt | IntCond::Sgt, IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge) => None,
    }
}

#[inline]
fn push_rel_fact(out: &mut Vec<RelFact>, fact: RelFact, fact_cap: usize, alloc: Alloc<'_>) {
    if out.len() < fact_cap {
        with alloc = alloc {
            out.push(fact);
        }
    }
}

/// Collects dominating relational facts from `Op::Assume` and countable SCEV induction-variable
/// loops (`iv = 0..limit`, `iv += step`), consulting `colored` for transitive `bce_hoist`
/// (`limit <= len => iv < len`), bounded by `fact_cap`.
fn collect_relational_facts<P: RulePlantPolicy>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    facts_table: &ValueInfo<'_>,
    colored: &ColoredBranchLayer,
    fact_cap: usize,
    alloc: Alloc<'_>,
) -> Vec<RelFact> {
    let mut out = Vec::new();

    for &b_u32 in &cfg.rpo {
        if out.len() >= fact_cap {
            break;
        }
        let range = view.block(Block(b_u32));
        if range.is_empty() {
            continue;
        }
        // 1. Harvest `Op::Assume(icmp(cond, a, b))` scoped strictly AFTER `inst`.
        for inst in range.start..range.end {
            if view.op(inst) == Op::Assume {
                let mut o = view.operands(inst);
                let cond_v = o.value();
                if view.op(cond_v.index()) == Op::Icmp {
                    let mut co = view.operands(cond_v.index());
                    let c = co.int_cond();
                    let lhs = co.value().0;
                    let rhs = co.value().0;
                    push_rel_fact(
                        &mut out,
                        RelFact {
                            dom_block: b_u32,
                            after_inst: Some(inst),
                            cond: c,
                            lhs,
                            rhs,
                            from_colored_branch: false,
                        },
                        fact_cap,
                        alloc,
                    );
                }
            }
        }
    }

    // 2. Harvest SCEV loop-trip induction variable bounds (`iv in 0..limit`) and transitive
    //    `limit <= len => iv < len` (`bce_hoist`) over both `Op::Assume` and dominating branch colors.
    let mut scan_budget = fact_cap.saturating_mul(4);
    for &h in &cfg.rpo {
        if out.len() >= fact_cap || scan_budget == 0 {
            break;
        }
        if !cfg.preds(h).iter().any(|&p| cfg.dominates(h, p)) {
            continue;
        }
        let h_term = view.terminator(Block(h));
        if view.op(h_term) != Op::Br {
            continue;
        }
        let mut o = view.operands(h_term);
        let cond_v = o.value();
        let then_b = o.target().block.0;
        let else_b = o.target().block.0;
        if then_b == else_b || view.op(cond_v.index()) != Op::Icmp {
            continue;
        }
        let mut co = view.operands(cond_v.index());
        let cond = co.int_cond();
        let lhs = co.value().0;
        let rhs = co.value().0;

        // Check if `lhs` is a header block parameter.
        let h_params = view.params(Block(h));
        if !(lhs as usize >= h_params.start && (lhs as usize) < h_params.end) {
            continue;
        }
        let (body_b, eff_cond) = if matches!(cond, IntCond::Ult | IntCond::Slt)
            && cfg.preds(then_b).len() == 1
        {
            (then_b, cond)
        } else if matches!(cond, IntCond::Uge | IntCond::Sge) && cfg.preds(else_b).len() == 1 {
            (else_b, IntCond::invert(cond))
        } else {
            continue;
        };

        let iv_nonneg = facts_table.base_fact(lhs as usize).srange.lo >= 0;
        let lim_nonneg = facts_table.base_fact(rhs as usize).srange.lo >= 0;
        if eff_cond == IntCond::Slt && iv_nonneg && lim_nonneg {
            push_rel_fact(
                &mut out,
                RelFact {
                    dom_block: body_b,
                    after_inst: None,
                    cond: IntCond::Ult,
                    lhs,
                    rhs,
                    from_colored_branch: false,
                },
                fact_cap,
                alloc,
            );
        }
        if eff_cond == IntCond::Ult && iv_nonneg && lim_nonneg {
            push_rel_fact(
                &mut out,
                RelFact {
                    dom_block: body_b,
                    after_inst: None,
                    cond: IntCond::Slt,
                    lhs,
                    rhs,
                    from_colored_branch: false,
                },
                fact_cap,
                alloc,
            );
        }

        let match_transitive = |fc: IntCond, fl: u32, fr: u32| -> Option<(IntCond, u32)> {
            if fl == rhs
                && matches!(fc, IntCond::Ule | IntCond::Ult | IntCond::Eq)
                && eff_cond == IntCond::Ult
            {
                Some((IntCond::Ult, fr))
            } else if fr == rhs
                && matches!(fc, IntCond::Uge | IntCond::Ugt | IntCond::Eq)
                && eff_cond == IntCond::Ult
            {
                Some((IntCond::Ult, fl))
            } else if fl == rhs
                && matches!(fc, IntCond::Sle | IntCond::Slt | IntCond::Eq)
                && eff_cond == IntCond::Slt
            {
                Some((IntCond::Slt, fr))
            } else {
                None
            }
        };

        // Transitive BCE hoist from `Op::Assume` facts dominating `h`.
        let existing_len = out.len();
        for idx in 0..existing_len {
            if out.len() >= fact_cap || scan_budget == 0 {
                break;
            }
            scan_budget -= 1;
            let Some(&f) = out.get(idx) else { break };
            let doms_term = if f.dom_block == h {
                f.after_inst.map_or(true, |ai| ai < h_term)
            } else {
                cfg.strictly_dominates(f.dom_block, h)
            };
            if !doms_term {
                continue;
            }
            if let Some((tc, len_v)) = match_transitive(f.cond, f.lhs, f.rhs) {
                push_rel_fact(
                    &mut out,
                    RelFact {
                        dom_block: body_b,
                        after_inst: None,
                        cond: tc,
                        lhs,
                        rhs: len_v,
                        from_colored_branch: f.from_colored_branch,
                    },
                    fact_cap,
                    alloc,
                );
            }
        }

        // Transitive BCE hoist from colored branch guards dominating `h`.
        let mut hoisted = guard_vec(Vec::<(IntCond, u32)>::new(), alloc);
        colored.for_each_active_color::<P>(cfg, h, |col| {
            for &fact in colored.facts_for_color(col) {
                if scan_budget == 0 {
                    return true;
                }
                if let ColoredFact::Rel { cond: fc, lhs: fl, rhs: fr } = fact {
                    scan_budget -= 1;
                    if let Some(pair) = match_transitive(fc, fl, fr) {
                        if hoisted.len() < 16 {
                            with alloc = alloc {
                                hoisted.push(pair);
                            }
                        }
                    }
                }
            }
            false
        });
        for &(tc, len_v) in hoisted.as_slice() {
            push_rel_fact(
                &mut out,
                RelFact {
                    dom_block: body_b,
                    after_inst: None,
                    cond: tc,
                    lhs,
                    rhs: len_v,
                    from_colored_branch: true,
                },
                fact_cap,
                alloc,
            );
        }
    }

    out
}

/// Queries whether `cond(lhs, rhs)` at `(at_block, at_inst)` is provably constant `true`/`false`
/// from known-bits, intervals, dominating `Op::Assume`/SCEV facts, or the colored branch-fact
/// layer. Returns `Some((proven_bool, used_colored_branch_fact))`.
#[expect(
    clippy::too_many_arguments,
    reason = "bounded relational + colored branch + known-bits proof query"
)]
fn prove_icmp_at<P: RulePlantPolicy>(
    cfg: &CfgAnalysis<Alloc<'_>>,
    facts_table: &ValueInfo<'_>,
    rel_facts: &[RelFact],
    colored: &ColoredBranchLayer,
    rel_fuel: &mut usize,
    at_block: u32,
    at_inst: usize,
    cond: IntCond,
    lhs: u32,
    rhs: u32,
    width: u32,
) -> Option<(bool, bool)> {
    if lhs == rhs {
        return Some((
            matches!(
                cond,
                IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
            ),
            false,
        ));
    }
    let fa = facts_table.base_fact(lhs as usize);
    let fb = facts_table.base_fact(rhs as usize);
    if let Some(res) = eval_icmp_facts(cond, width, fa, fb) {
        return Some((res, false));
    }
    for f in rel_facts {
        if *rel_fuel == 0 {
            return None;
        }
        *rel_fuel -= 1;
        let doms = if f.dom_block == at_block {
            f.after_inst.map_or(true, |ai| at_inst > ai)
        } else {
            cfg.strictly_dominates(f.dom_block, at_block)
        };
        if doms {
            if let Some(res) = rel_implies::<P>(f.cond, f.lhs, f.rhs, cond, lhs, rhs) {
                return Some((res, f.from_colored_branch));
            }
        }
    }
    if let Some(res) = colored.prove_icmp_in_color::<P>(
        cfg, at_block, cond, lhs, rhs, rel_fuel,
    ).or_else(|| facts_table.eval_icmp(Block(at_block), cond, lhs as usize, rhs as usize)) {
        return Some((res, true));
    }
    None
}

// ---------------------------------------------------------------------------
// Verified rewrite planning
// ---------------------------------------------------------------------------

/// Simplified rewrite action chosen for one original instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RewritePlan {
    /// Keep original instruction unchanged.
    Keep,
    /// Replace every use with an existing dominating SSA value `old_val`.
    Alias(u32),
    /// Replace with an integer constant of the instruction's result type.
    ConstInt(u128),
    /// Replace with `op(old_lhs, const_rhs)` (e.g., `x * 2^k -> x << k`, `x % 2^k -> x & (2^k-1)`,
    /// `(x + c1) + c2 -> x + (c1 + c2)`, `(x << k1) << k2 -> x << (k1 + k2)`).
    BinaryWithConst { op: Op, lhs: u32, rhs_const: u128 },
    /// Replace with `op(old_lhs, old_rhs)` (e.g., De Morgan `~(~x & ~y) -> x | y`).
    Binary { op: Op, lhs: u32, rhs: u32 },
    Powi { base: Value, exponent: i32 },
    RebasedMem { base: Value, offset: i32 },
    SliceCmp { nonzero: bool, constant_len: Option<u128> },
    SwitchLut(u8),
    /// Replace with a general zero-TCB verified declarative `DataRule` RHS DAG (`rule_data.rs`).
    DataRule(rule_data::MatchedRhs),
}

impl RewritePlan {
    /// Visit operands of the replacement. A nested match can expose a value that
    /// the original instruction used only indirectly, so it must survive extraction.
    fn each_value(&self, view: View<'_>, inst: usize, mut f: impl FnMut(u32)) {
        match *self {
            Self::Keep | Self::SliceCmp { .. } | Self::SwitchLut(_) => view.each_value(inst, f),
            Self::Alias(v) | Self::BinaryWithConst { lhs: v, .. } => f(v),
            Self::ConstInt(_) => {}
            Self::Powi { base, .. } => f(base.0),
            Self::Binary { lhs, rhs, .. } => {
                f(lhs);
                f(rhs);
            }
            Self::RebasedMem { base, .. } => {
                f(base.0);
                if view.op(inst) == Op::Store {
                    f(view.operands(inst).value().0);
                }
            }
            Self::DataRule(rhs) => rhs.each_value(f),
        }
    }
}

/// Callers check the (T, i32) -> T ABI and supply a resolved runtime or intrinsic name.
/// Each bit above the first costs one square, each additional set bit one product.
pub fn small_powi_exponent(name: &[u8], ty: Ty, bits: u32) -> Option<i32> {
    if !(ty == Ty::F32 && matches!(name, b"__powisf2" | b"llvm.powi.f32.i32"))
        && !(ty == Ty::F64 && matches!(name, b"__powidf2" | b"llvm.powi.f64.i32"))
    {
        return None;
    }
    let exponent = i32::from_ne_bytes(bits.to_ne_bytes());
    let n = exponent.unsigned_abs();
    (n <= 16 && (n == 0 || n.ilog2() + n.count_ones() - 1 <= 4)).then_some(exponent)
}

/// Square from the low bit up, as in compiler-rt. Reciprocate only the final
/// product so rounding and overflow agree. Positive exponents never read `one`.
pub fn expand_small_powi<V: Copy>(
    exponent: i32,
    x: V,
    one: V,
    mut binary: impl FnMut(Op, V, V) -> V,
) -> V {
    let mut n = exponent.unsigned_abs();
    let mut power = x;
    let mut product = None;
    while n != 0 {
        if n & 1 != 0 {
            product = Some(match product {
                None => power,
                Some(acc) => binary(Op::Fmul, acc, power),
            });
        }
        n >>= 1;
        if n != 0 {
            power = binary(Op::Fmul, power, power);
        }
    }
    let result = product.unwrap_or(one);
    if exponent < 0 { binary(Op::Fdiv, one, result) } else { result }
}

// Ordinary Call references only carry a place in the instance table. Never infer
// the callee from the ABI alone. Named target intrinsics retain the exact name.
fn powi_plan(view: View<'_>, inst: usize, plans: &[RewritePlan]) -> Option<RewritePlan> {
    let mut operands = view.operands(inst);
    let intrinsic = operands.intrinsic();
    let args = operands.values();
    let ty = view.ty(Value(u32::try_from(inst).ok()?));
    let sig = view.sig(SigId(view.intrinsics.get(intrinsic.index())?.sig));
    if sig.bits != 0 || Conv::from_byte(sig.conv) != Some(Conv::C)
        || args.len() != 2 || view.ty(args.get(0)) != ty || view.ty(args.get(1)) != Ty::I32
    {
        return None;
    }
    let (bits, _) = resolve_const(view, args.get(1).0, plans)?;
    let exponent = small_powi_exponent(view.intrinsic_name(intrinsic), ty, u32::try_from(bits & u128::from(u32::MAX)).ok()?)?;
    Some(RewritePlan::Powi { base: args.get(0), exponent })
}

fn slicecmp_tail(view: View<'_>, a: Value, b: Value, len: Value) -> bool {
    let adjusts_by_one = |value: Value, op| {
        if view.op(value.index()) != op {
            return false;
        }
        let mut o = view.operands(value.index());
        o.value();
        const_int(&view, o.value().index()).is_some_and(|(c, _)| c == 1)
    };
    // The tail length is either len - 1 or its constant value, whether
    // emitted directly by lower_slicecmp_fast_guards or folded later.
    adjusts_by_one(a, Op::PtrAdd)
        && adjusts_by_one(b, Op::PtrAdd)
        && (matches!(view.op(len.index()), Op::Iconst | Op::IconstWide)
            || adjusts_by_one(len, Op::Sub))
}

/// Ends the current block and starts its continuation with the memcmp result as a parameter.
fn lower_slicecmp_fast_guards(
    writer: &mut FuncWriter<'_>,
    ptr_ty: Ty,
    a: Value,
    b: Value,
    len: Value,
    len_ty: Ty,
    constant_len: Option<u128>,
    nonzero: bool,
    kind: BlockKind,
    loc: u32,
) -> Result<Value, RuleError> {
    let byte = Block(u32::try_from(writer.func.block_starts.len()).map_err(|_| RULE_BOUNDS)?);
    let tail_check = Block(byte.0.checked_add(1).ok_or(RULE_BOUNDS)?);
    let tail_call = Block(byte.0.checked_add(2).ok_or(RULE_BOUNDS)?);
    let join = Block(byte.0.checked_add(3).ok_or(RULE_BOUNDS)?);
    let zero = writer.iconst(Ty::I32, 0, loc)?;
    if nonzero {
        writer.jump(byte, &[], loc);
    } else {
        let len_zero = writer.iconst(len_ty, 0, loc)?;
        let empty = writer.icmp(IntCond::Eq, len, len_zero, loc)?;
        writer.br(Flags::NONE, empty, join, &[zero], byte, &[], loc);
    }

    writer.begin_block(kind);
    let first_a = writer.load(Ty::I8, Flags::NONE, a, 0, 0, loc);
    let first_b = writer.load(Ty::I8, Flags::NONE, b, 0, 0, loc);
    let wide_a = writer.unary(Op::Zext, Flags::NONE, Ty::I32, first_a, loc);
    let wide_b = writer.unary(Op::Zext, Flags::NONE, Ty::I32, first_b, loc);
    let diff = writer.binary(Op::Sub, Flags::NONE, Ty::I32, wide_a, wide_b, loc);
    let mismatch = writer.icmp(IntCond::Ne, diff, zero, loc)?;
    writer.br(Flags::NONE, mismatch, join, &[diff], tail_check, &[], loc);

    writer.begin_block(kind);
    let one = writer.iconst(len_ty, 1, loc)?;
    let single = writer.icmp(IntCond::Eq, len, one, loc)?;
    writer.br(Flags::NONE, single, join, &[zero], tail_call, &[], loc);

    writer.begin_block(kind);
    let step = writer.iconst(ptr_ty, 1, loc)?;
    let a_tail = writer.ptr_add(Flags::NONE, a, step, loc)?;
    let b_tail = writer.ptr_add(Flags::NONE, b, step, loc)?;
    let rem = match constant_len {
        Some(c) => writer.iconst(len_ty, c - 1, loc)?,
        None => writer.binary(Op::Sub, Flags::NONE, len_ty, len, one, loc),
    };
    let operands = u32::try_from(writer.func.extra.len()).map_err(|_| RULE_BOUNDS)?;
    writer.func.extra.extend_from_slice(&[a_tail.0, b_tail.0, rem.0]);
    let result = writer.push_raw(Op::Memcmp, Flags::NONE, Ty::I32, operands, 0, loc);
    writer.jump(join, &[result], loc);

    writer.begin_block(kind);
    Ok(writer.param(Ty::I32, loc))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LutShape {
    Int(Ty),
    Str,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct LutOutcome {
    target: Option<Block>,
    shape: LutShape,
}

#[derive(Clone, Copy)]
struct LutEntry {
    reference: Option<u32>,
    integer: u64,
}

#[derive(Clone, Copy)]
struct DenseSwitch {
    min: u128,
    span: u32,
    outcome: LutOutcome,
    fill: LutEntry,
}

fn lut_case_key(words: &[u32]) -> u128 {
    words.iter().rev().fold(0, |key, &word| (key << 32) | u128::from(word))
}

fn lut_outcome_values(
    view: View<'_>,
    target: Option<Block>,
    args: Values<'_>,
) -> Option<(LutOutcome, LutEntry)> {
    let (shape, entry) = match args.len() {
        1 => {
            let value = args.get(0);
            let ty = view.ty(value);
            let (integer, width) = const_int(&view, value.index())?;
            if !matches!(width, 8 | 16 | 32 | 64) {
                return None;
            }
            (LutShape::Int(ty), LutEntry { reference: None, integer: u64::try_from(integer).ok()? })
        }
        2 => {
            let ptr = args.get(0);
            let len = args.get(1);
            if view.op(ptr.index()) != Op::DataAddr {
                return None;
            }
            let reference = view.operands(ptr.index()).reference().0;
            let (integer, width) = const_int(&view, len.index())?;
            if width != view.head.ptr_bits || view.refs.get(reference as usize).is_none() {
                return None;
            }
            (LutShape::Str, LutEntry { reference: Some(reference), integer: u64::try_from(integer).ok()? })
        }
        0 | 3.. => return None,
    };
    Some((LutOutcome { target, shape }, entry))
}

fn lut_arm(view: View<'_>, edge: Target<'_>) -> Option<(LutOutcome, LutEntry)> {
    if !edge.args.is_empty() {
        return lut_outcome_values(view, Some(edge.block), edge.args);
    }
    let range = view.block(edge.block);
    let term = range.clone().next_back()?;
    if range.len() > 3
        || !(range.start..term)
            .all(|at| matches!(view.op(at), Op::Iconst | Op::IconstWide | Op::DataAddr))
    {
        return None;
    }
    let mut operands = view.operands(term);
    match view.op(term) {
        Op::Jump => {
            let target = operands.target();
            lut_outcome_values(view, Some(target.block), target.args)
        }
        Op::Return => lut_outcome_values(view, None, operands.values()),
        other_egraph_ops!() | Op::Rotl | Op::Rotr | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem
         | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Umin
         | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc
         | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm | Op::FrameAddress
         | Op::StackPointer | Op::Br | Op::Switch | Op::AsmBr => None,
    }
}

fn dense_switch_lut(view: View<'_>, inst: usize, live_out: &[bool]) -> Option<DenseSwitch> {
    let mut o = view.operands(inst);
    let scrutinee = o.value();
    let width = view.ty(scrutinee).bits(view.head.ptr_bits);
    if width > 64 {
        return None;
    }
    let default = o.target();
    let cases = o.cases(scrutinee);
    let mut count = 0u32;
    let mut min = u128::MAX;
    let mut max = 0;
    for (words, _) in cases {
        count += 1;
        if count > 256 {
            return None;
        }
        let key = lut_case_key(words);
        min = min.min(key);
        max = max.max(key);
    }
    if count < 3 || max - min >= 256 {
        return None;
    }
    let span = u32::try_from(max - min + 1).ok()?;
    if count * 4 < span * 3 {
        return None;
    }
    let arm = |target: Target<'_>| {
        // A bypassed block cannot keep defining a value used along the new edge.
        if target.args.is_empty() && *live_out.get(target.block.index())? {
            return None;
        }
        lut_arm(view, target)
    };
    let mut arms = cases.map(|(_, target)| arm(target));
    let (outcome, first) = arms.next()??;
    if !arms.all(|arm| arm.is_some_and(|(other, _)| other == outcome)) {
        return None;
    }
    let fill = if count == span {
        first
    } else {
        let (other, fill) = arm(default)?;
        if other != outcome {
            return None;
        }
        fill
    };
    Some(DenseSwitch { min, span, outcome, fill })
}

// The guard proves idx < span <= 256, so even an i8 result index is lossless.
fn lut_index(writer: &mut FuncWriter<'_>, idx: Value, ty: Ty, loc: u32) -> Result<Value, RuleError> {
    let from = Ty(*writer.func.tys.get(idx.index()).ok_or(RULE_BOUNDS)?).bits(writer.ptr_bits());
    Ok(match from.cmp(&ty.bits(writer.ptr_bits())) {
        core::cmp::Ordering::Less => writer.unary(Op::Zext, Flags::NONE, ty, idx, loc),
        core::cmp::Ordering::Greater => writer.unary(Op::Trunc, Flags::NONE, ty, idx, loc),
        core::cmp::Ordering::Equal => idx,
    })
}

fn emit_lut_address(
    writer: &mut FuncWriter<'_>,
    ptr_ty: Ty,
    entries: &[LutEntry],
    storage: LutShape,
    idx: Value,
    loc: u32,
) -> Result<Value, RuleError> {
    let ptr_bytes = writer.ptr_bits() / 8;
    let (elem_bytes, stride) = match storage {
        LutShape::Int(ty) => {
            let bytes = ty.bits(writer.ptr_bits()) / 8;
            (bytes, bytes)
        }
        LutShape::Str => (ptr_bytes, 2 * ptr_bytes),
    };
    let bytes_first = u32::try_from(writer.func.data_bytes.len()).map_err(|_| RULE_BOUNDS)?;
    let relocs_first = u32::try_from(writer.func.data_relocs.len()).map_err(|_| RULE_BOUNDS)?;
    let positions_first = u32::try_from(writer.func.data_positions.len()).map_err(|_| RULE_BOUNDS)?;
    for (i, entry) in entries.iter().enumerate() {
        if let Some(target) = entry.reference {
            for _ in 0..ptr_bytes {
                writer.func.data_bytes.push(0);
            }
            writer.func.data_relocs.push(DataRelocRec { addend: 0, offset: u32::try_from(i).map_err(|_| RULE_BOUNDS)? * stride, target });
        }
        let bytes = entry.integer.to_le_bytes();
        writer.func.data_bytes.extend_from_slice(bytes.get(..elem_bytes as usize).ok_or(RULE_BOUNDS)?);
    }
    let data = u32::try_from(writer.func.datas.len()).map_err(|_| RULE_BOUNDS)?;
    let relocs_len = u32::try_from(writer.func.data_relocs.len()).map_err(|_| RULE_BOUNDS)? - relocs_first;
    writer.func.datas.push(DataRec {
        bytes_first,
        bytes_len: u32::try_from(entries.len()).map_err(|_| RULE_BOUNDS)? * stride,
        relocs_first,
        relocs_len,
        align: elem_bytes.trailing_zeros(),
        positions_first,
        positions_len: 0,
    });
    let reference = u32::try_from(writer.func.refs.len()).map_err(|_| RULE_BOUNDS)?;
    writer.func.refs.push(RefRec { place: data, kind: RefKind::Data as u32 });
    let idx = lut_index(writer, idx, ptr_ty, loc)?;
    let offset = if stride == 1 {
        idx
    } else {
        let shift = writer.iconst(ptr_ty, u128::from(stride.trailing_zeros()), loc)?;
        writer.binary(Op::Shl, Flags::NONE, ptr_ty, idx, shift, loc)
    };
    let base = writer.push_raw(Op::DataAddr, Flags::NONE, Ty::PTR, reference, 0, loc);
    writer.ptr_add(Flags::NONE, base, offset, loc)
}

fn emit_lut_integer(
    writer: &mut FuncWriter<'_>,
    ptr_ty: Ty,
    entries: &[LutEntry],
    ty: Ty,
    idx: Value,
    loc: u32,
) -> Result<Value, RuleError> {
    let bits = ty.bits(writer.ptr_bits());
    // Constant first differences modulo 2^bits prove the formula across both
    // signed and unsigned wrap, including any holes filled by the default arm.
    let delta = |pair: &[LutEntry]| {
        let [a, b] = pair else { return None };
        Some(sign_extend(u128::from(b.integer.wrapping_sub(a.integer)), bits))
    };
    let first = entries.first().ok_or(RULE_BOUNDS)?.integer;
    let step = entries.get(..2).and_then(delta).ok_or(RULE_BOUNDS)?;
    if matches!(step, 1 | -1 | 2 | -2 | 4 | 8)
        && entries.windows(2).all(|pair| delta(pair) == Some(step))
    {
        let idx = lut_index(writer, idx, ty, loc)?;
        // Negating a power of two preserves its trailing zero count.
        let shift = step.trailing_zeros();
        let scaled = if shift == 0 {
            idx
        } else {
            let shift = writer.iconst(ty, u128::from(shift), loc)?;
            writer.binary(Op::Shl, Flags::NONE, ty, idx, shift, loc)
        };
        if step > 0 && first == 0 {
            return Ok(scaled);
        }
        let base = writer.iconst(ty, u128::from(first), loc)?;
        let op = if step < 0 { Op::Sub } else { Op::Add };
        return Ok(writer.binary(op, Flags::NONE, ty, base, scaled, loc));
    }

    // A single extension must reconstruct every arm. Test unsigned first
    // at each width so a signed byte still wins over an unsigned halfword.
    let mut max_unsigned = 0u128;
    let mut min_signed = 0i128;
    let mut max_signed = 0i128;
    for entry in entries {
        let value = u128::from(entry.integer);
        let signed = sign_extend(value, bits);
        max_unsigned = max_unsigned.max(value);
        min_signed = min_signed.min(signed);
        max_signed = max_signed.max(signed);
    }
    let mut storage = ty;
    let mut extension = None;
    for narrow in [Ty::I8, Ty::I16, Ty::I32] {
        let width = narrow.bits(writer.ptr_bits());
        if width >= bits {
            break;
        }
        let limit = 1i128 << (width - 1);
        if max_unsigned <= width_mask(width) {
            extension = Some(Op::Zext);
        } else if min_signed >= -limit && max_signed < limit {
            extension = Some(Op::Sext);
        } else {
            continue;
        }
        storage = narrow;
        break;
    }
    let addr = emit_lut_address(writer, ptr_ty, entries, LutShape::Int(storage), idx, loc)?;
    let value = writer.load(storage, Flags::NONE, addr, 0, 0, loc);
    Ok(match extension {
        Some(op) => writer.unary(op, Flags::NONE, ty, value, loc),
        None => value,
    })
}

fn lower_dense_switch_luts(
    view: View<'_>,
    ptr_ty: Ty,
    inst: usize,
    lut: DenseSwitch,
    writer: &mut FuncWriter<'_>,
    map_value: impl Fn(Value) -> Result<Value, RuleError>,
    block_map: &[u32],
    blk_fixups: &mut Vec<(FixupSite, u32)>,
    kind: BlockKind,
) -> Result<(), RuleError> {
    let alloc = *writer.func.allocator();
    let mut o = view.operands(inst);
    let scrutinee = o.value();
    let default = o.target();
    let loc = *view.locs.get(inst).ok_or(RULE_BOUNDS)?;
    let ty = view.ty(scrutinee);
    let bits = ty.bits(view.head.ptr_bits);
    let min = writer.iconst(ty, lut.min, loc)?;
    let idx = writer.binary(Op::Sub, Flags::NONE, ty, map_value(scrutinee)?, min, loc);
    let table = Block(u32::try_from(writer.func.block_starts.len()).map_err(|_| RULE_BOUNDS)?);
    if u128::from(lut.span) > width_mask(bits) {
        // The entire scrutinee domain is in the table, so its span needs no encoding.
        writer.jump(table, &[], loc);
    } else {
        let span = writer.iconst(ty, u128::from(lut.span), loc)?;
        let in_bounds = writer.icmp(IntCond::Ult, idx, span, loc)?;
        let mut args = guard_vec(
            with alloc = alloc { Vec::with_capacity(default.args.len().min(MAX_INITIAL_ROWS)) },
            alloc,
        );
        for arg in default.args.iter() {
            let value = map_value(arg)?;
            with alloc = alloc { args.push(value); }
        }
        let mapped = *block_map.get(default.block.index()).ok_or(RULE_BOUNDS)?;
        let (_, site) = writer.br(
            Flags::NONE, in_bounds, table, &[], Block(mapped), args.as_slice(), loc,
        );
        if mapped == NONE_U32 {
            with alloc = alloc { blk_fixups.push((FixupSite::Extra(site), default.block.0)); }
        }
    }

    writer.begin_block(kind);
    let mut table_entries = [lut.fill; 256];
    let entries = table_entries.get_mut(..lut.span as usize)
        .filter(|entries| entries.len() >= 2)
        .ok_or(RuleError::Malformed { pass: "rules", detail: "invalid switch LUT span" })?;
    for (words, target) in o.cases(scrutinee) {
        let entry = lut_case_key(words).checked_sub(lut.min)
            .filter(|&offset| offset < u128::from(lut.span))
            .and_then(|offset| usize::try_from(offset).ok())
            .and_then(|offset| entries.get_mut(offset))
            .ok_or(RuleError::Malformed { pass: "rules", detail: "switch case outside LUT" })?;
        *entry = lut_arm(view, target)
            .ok_or(RuleError::Malformed { pass: "rules", detail: "invalid switch LUT arm" })?.1;
    }
    let (values, len) = match lut.outcome.shape {
        LutShape::Int(elem_ty) => {
            let value = emit_lut_integer(writer, ptr_ty, entries, elem_ty, idx, loc)?;
            ([value, value], 1)
        }
        LutShape::Str => {
            let ptr_bytes = view.head.ptr_bits / 8;
            let addr = emit_lut_address(writer, ptr_ty, entries, LutShape::Str, idx, loc)?;
            let ptr = writer.load(Ty::PTR, Flags::NONE, addr, 0, 0, loc);
            let len = writer.load(ptr_ty, Flags::NONE, addr, i32::try_from(ptr_bytes).map_err(|_| RULE_BOUNDS)?, 0, loc);
            ([ptr, len], 2)
        }
    };
    let values = values.get(..len).ok_or(RULE_BOUNDS)?;
    if let Some(target) = lut.outcome.target {
        let mapped = *block_map.get(target.index()).ok_or(RULE_BOUNDS)?;
        let site = writer.jump(Block(mapped), values, loc);
        if mapped == NONE_U32 {
            with alloc = alloc { blk_fixups.push((FixupSite::Extra(site), target.0)); }
        }
    } else {
        writer.ret(values, loc);
    }
    Ok(())
}

struct EgraphRuleEnv<'v, 'a, 'id, P: RulePlantPolicy> {
    view: View<'v>,
    cfg: &'v CfgAnalysis<Alloc<'a>>,
    facts: &'v ValueInfo<'id>,
    rel_facts: &'v [RelFact],
    inst: usize,
    colored: &'v ColoredBranchLayer,
    plans: &'v [RewritePlan],
    block: u32,
    _plant: core::marker::PhantomData<P>,
}

impl<P: RulePlantPolicy> rule_data::RuleMatchEnv for EgraphRuleEnv<'_, '_, '_, P> {
    fn resolve_alias(&self, v: u32) -> u32 {
        resolve_alias(v, self.plans)
    }

    fn resolve_const(&self, v: u32) -> (Option<(u128, u32)>, bool) {
        if let Some(base) = resolve_const(self.view, v, self.plans) {
            (Some(base), false)
        } else if let Some(col_c) = self.colored.const_in_color::<P>(self.cfg, self.block, v) {
            (Some(col_c), true)
        } else {
            (None, false)
        }
    }

    fn vars_equal(&self, a: u32, b: u32) -> (bool, bool) {
        if a == b {
            (true, false)
        } else if self.colored.vars_equal_in_color::<P>(self.cfg, self.block, a, b) {
            (true, true)
        } else {
            (false, false)
        }
    }

    fn is_nonzero(&self, v: u32) -> (bool, bool) {
        let rv = resolve_alias(v, self.plans) as usize;
        let known = self.facts.base_fact(rv).is_nonzero();
        let local = !known && self.facts.is_nonzero(Block(self.block), rv);
        (known || local, local)
    }

    fn is_nonnegative(&self, v: u32) -> (bool, bool) {
        let rv = resolve_alias(v, self.plans) as usize;
        let known = self.facts.base_fact(rv).srange.lo >= 0;
        let local = !known && self.facts.fact_at(Block(self.block), rv).srange.lo >= 0;
        (known || local, local)
    }

    fn inspect_binconst(&self, v: u32) -> Option<(Op, u32, u128)> {
        let rv = resolve_alias(v, self.plans);
        match *self.plans.get(rv as usize)? {
            RewritePlan::BinaryWithConst { op, lhs, rhs_const } => Some((op, lhs, rhs_const)),
            RewritePlan::Keep | RewritePlan::Alias(_) | RewritePlan::ConstInt(_)
            | RewritePlan::Binary { .. } | RewritePlan::RebasedMem { .. } | RewritePlan::SliceCmp { .. }
            | RewritePlan::Powi { .. } | RewritePlan::SwitchLut(_) | RewritePlan::DataRule(_) => None,
        }
    }
}

impl<P: RulePlantPolicy> verified_rules::VerifiedRuleEnv for EgraphRuleEnv<'_, '_, '_, P> {
    fn match_binary_const(&self, v: u32, expected_op: Op) -> Option<(u32, u128)> {
        match_binary_const(self.view, v, expected_op, self.plans)
    }

    fn is_assumed_ult(&self, lhs: u32, rhs: u32) -> (bool, bool) {
        // `Op::Assume` facts are pushed first in `collect_relational_facts`; cap scan to O(1)
        // per comparison so unmatched `Ult` ops never incur quadratic work.
        for f in self.rel_facts.iter().take(64) {
            if f.cond != IntCond::Ult {
                continue;
            }
            let dom_ok = if f.dom_block == self.block {
                f.after_inst.map_or(true, |ai| self.inst > ai)
            } else {
                self.cfg.dominates(f.dom_block, self.block)
            };
            if !dom_ok {
                continue;
            }
            let fl = resolve_alias(f.lhs, self.plans);
            let fr = resolve_alias(f.rhs, self.plans);
            if fl == lhs && fr == rhs {
                return (true, f.from_colored_branch);
            }
        }
        (false, false)
    }
}

/// Resolves an operand through existing `Alias` chains in `plans`.
fn resolve_alias(mut v: u32, plans: &[RewritePlan]) -> u32 {
    for _ in 0..8 {
        let Some(&RewritePlan::Alias(next)) = plans.get(v as usize) else { break };
        if next == v { break; }
        v = next;
    }
    v
}

/// Returns a constant value for `v` if `v` is an `Iconst`/`IconstWide` or planned `ConstInt`.
fn resolve_const(view: View<'_>, v: u32, plans: &[RewritePlan]) -> Option<(u128, u32)> {
    let rv = resolve_alias(v, plans);
    if let RewritePlan::ConstInt(c) = *plans.get(rv as usize)? {
        let ty = view.ty(Value(rv));
        if ty.is_scalar() && ty.is_int() {
            return Some((c, ty.bits(view.head.ptr_bits)));
        }
    }
    const_int(&view, rv as usize)
}

/// Return an existing value agreeing on all demanded bits, or None for zero.
/// Follow at most one operand per level, using only global per-value facts.
/// The replacement is local to this consumer, even if the pack has other uses.
fn demanded_value(
    view: View<'_>,
    facts: &ValueInfo<'_>,
    value: Value,
    want: u128,
    depth: u8,
) -> Option<Value> {
    let possible = |v: Value| !facts.base_fact(v.index()).bits.zeros;
    if possible(value) & want == 0 {
        return None;
    }
    let op = view.op(value.index());
    if depth == 0 || !matches!(op, Op::Or | Op::Xor | Op::And | Op::Add) {
        return Some(value);
    }
    let mut args = view.operands(value.index());
    let (x, y) = (args.value(), args.value());
    if op == Op::And {
        for (child, mask) in [(x, y), (y, x)] {
            if let Some((bits, _)) = const_int(&view, mask.index()) {
                let sub = want & bits;
                let replacement = demanded_value(view, facts, child, sub, depth - 1)?;
                // Removing the mask must not reintroduce a demanded one.
                if possible(replacement) & (want & !bits) == 0 {
                    return Some(replacement);
                }
                break;
            }
        }
    } else if op != Op::Add || possible(x) & possible(y) == 0 {
        // Disjoint addends cannot carry, so their sum is also a bitwise OR.
        if possible(x) & want == 0 {
            return demanded_value(view, facts, y, want, depth - 1);
        }
        if possible(y) & want == 0 {
            return demanded_value(view, facts, x, want, depth - 1);
        }
    }
    Some(value)
}

/// Extracts `(inner_var, const_operand)` if `inst` is a `BinaryWithConst` or `op(x, const)`.
fn match_binary_const(
    view: View<'_>,
    v: u32,
    expected_op: Op,
    plans: &[RewritePlan],
) -> Option<(u32, u128)> {
    let rv = resolve_alias(v, plans);
    if let RewritePlan::BinaryWithConst { op, lhs, rhs_const } = *plans.get(rv as usize)? {
        if op == expected_op {
            return Some((resolve_alias(lhs, plans), rhs_const));
        }
        return None;
    }
    if view.op(rv as usize) != expected_op {
        return None;
    }
    let mut o = view.operands(rv as usize);
    let a = resolve_alias(o.value().0, plans);
    let b = resolve_alias(o.value().0, plans);
    if let Some((cb, _)) = resolve_const(view, b, plans) {
        return Some((a, cb));
    }
    if is_commutative(expected_op) {
        if let Some((ca, _)) = resolve_const(view, a, plans) {
            return Some((b, ca));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Treewidth / Statewalk DP Exact DAG + Effect Extraction (Bounded tw <= 6)
// ---------------------------------------------------------------------------

const MAX_BAG_SIZE: usize = MAX_EXTRACTION_TREEWIDTH + 1;
const MAX_BAG_STATES: usize = 1 << MAX_BAG_SIZE;
const MAX_SEP_STATES: usize = 1 << MAX_EXTRACTION_TREEWIDTH;
const MAX_COMP_CLASSES: usize = 48;
const MAX_BLOCK_CLASSES: usize = 128;
const _: () = assert!(MAX_COMP_CLASSES <= u64::BITS as usize);
const _: () = assert!(MAX_BLOCK_CLASSES <= u128::BITS as usize);
const MAX_ALTS_PER_CLASS: usize = 4;
const INF_COST: u32 = u32::MAX / 4;
const NONE_U16: u16 = u16::MAX;
const NONE_U8: u8 = u8::MAX;

/// Operand referenced by a multi-choice E-Graph alternative inside a single basic block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DpOperand {
    /// SSA value already materialized outside the block's multi-choice E-Graph (dominating block,
    /// block parameter, load/call, constant, or non-egraph instruction defined earlier in block).
    External(u32),
    /// Internal e-class inside the current block's [`BlockDpPlan`].
    Class(u16),
}

/// One candidate e-node inside a [`DpEClass`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DpNodeAlt {
    /// Binary op combining two operands (e.g. `Add(Class(c_shl1), External(x))`).
    Bin { op: Op, lhs: DpOperand, rhs: DpOperand, node_cost: u32 },
    /// Binary op with an immediate integer constant (e.g. `Shl(x, 1)`, `Mul(x, 3)`).
    BinConst { op: Op, lhs: DpOperand, rhs_const: u128, node_cost: u32 },
}

impl DpNodeAlt {
    #[inline]
    const fn node_cost(self) -> u32 {
        match self {
            Self::Bin { node_cost, .. } | Self::BinConst { node_cost, .. } => node_cost,
        }
    }

    /// Returns up to 2 child internal e-class IDs referenced by this alternative.
    #[inline]
    const fn child_classes(self) -> (Option<u16>, Option<u16>) {
        match self {
            Self::Bin { lhs, rhs, .. } => {
                let c0 = match lhs {
                    DpOperand::Class(c) => Some(c),
                    DpOperand::External(_) => None,
                };
                let c1 = match rhs {
                    DpOperand::Class(c) => Some(c),
                    DpOperand::External(_) => None,
                };
                (c0, c1)
            }
            Self::BinConst { lhs, .. } => {
                let c0 = match lhs {
                    DpOperand::Class(c) => Some(c),
                    DpOperand::External(_) => None,
                };
                (c0, None)
            }
        }
    }
}

/// One e-class in a basic block's acyclic multi-choice E-Graph.
#[derive(Clone, Copy, Debug)]
struct DpEClass {
    ty: Ty,
    loc: u32,
    /// First original instruction in this block mapped to this e-class (`NONE_U32` if synthesized).
    first_inst: u32,
    /// `true` if any instruction in this e-class feeds an effectful/non-egraph op or exits the block.
    is_root: bool,
    alts: [DpNodeAlt; MAX_ALTS_PER_CLASS],
    alt_count: u8,
}

impl DpEClass {
    fn new(ty: Ty, loc: u32, first_inst: u32, first_alt: DpNodeAlt) -> Self {
        Self {
            ty,
            loc,
            first_inst,
            is_root: false,
            alts: [first_alt; MAX_ALTS_PER_CLASS],
            alt_count: 1,
        }
    }

    fn push_alt(&mut self, alt: DpNodeAlt) {
        let cnt = self.alt_count as usize;
        for existing in self.alts.iter().take(cnt) {
            if *existing == alt {
                return;
            }
        }
        if let Some(slot) = self.alts.get_mut(cnt) {
            *slot = alt;
            self.alt_count += 1;
        }
    }
}

/// CPU latency/size cost of a pure scalar integer binary op for global DAG extraction.
#[inline]
const fn op_dag_cost(op: Op) -> u32 {
    match op {
        Op::Mul => 3,
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem => 12,
        other_egraph_ops!() | Op::Rotl | Op::Rotr | Op::Add | Op::Sub | Op::Neg | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl
         | Op::Lshr | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select
         | Op::Zext | Op::Sext | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm
         | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::AsmBr => 2,
    }
}

#[inline]
const fn is_dp_pure_binop(op: Op) -> bool {
    matches!(
        op,
        Op::Add
            | Op::Sub
            | Op::Mul
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
    )
}

#[inline]
const fn is_dp_associative(op: Op) -> bool {
    matches!(op, Op::Add | Op::And | Op::Or | Op::Xor)
}

#[inline]
fn canonical_bin_operands(op: Op, a: DpOperand, b: DpOperand) -> (DpOperand, DpOperand) {
    if !is_commutative(op) {
        return (a, b);
    }
    let key = |o: DpOperand| -> (u8, u32) {
        match o {
            DpOperand::External(v) => (0, v),
            DpOperand::Class(c) => (1, u32::from(c)),
        }
    };
    if key(a) > key(b) { (b, a) } else { (a, b) }
}

/// Extracted optimal DAG plan for one basic block.
struct BlockDpPlan {
    block_start_inst: usize,
    /// Maps `(inst - block_start_inst)` -> e-class ID (`NONE_U16` if not in multi-choice E-Graph).
    inst_to_class: Vec<u16>,
    classes: Vec<DpEClass>,
    /// `true` iff this e-class belongs to a component rewritten by Treewidth DP / DAG extraction.
    in_dp_component: Vec<bool>,
    /// `true` iff this e-class is materialized in the optimal extracted DAG.
    selected: Vec<bool>,
    /// Chosen alternative index in `classes[c].alts[..alt_count]`.
    chosen_alt: Vec<u8>,
}

impl BlockDpPlan {
    #[blaze::consumes]
    fn drop_with_alloc(self, alloc: Alloc<'_>) {
        self.inst_to_class.drop_with(alloc);
        self.classes.drop_with(alloc);
        self.in_dp_component.drop_with(alloc);
        self.selected.drop_with(alloc);
        self.chosen_alt.drop_with(alloc);
    }
}

/// Finds an existing e-class containing `target_alt` (with matching `ty`).
fn find_class_with_alt(classes: &[DpEClass], ty: Ty, target_alt: DpNodeAlt) -> Option<u16> {
    for (idx, cls) in classes.iter().enumerate() {
        if cls.ty != ty {
            continue;
        }
        for &alt in cls.alts.iter().take(cls.alt_count as usize) {
            if alt == target_alt {
                return Some(u16::try_from(idx).ok()?);
            }
        }
    }
    None
}

/// Checks if `start` can reach `target` through current e-class child links (guards acyclicity).
fn class_can_reach(classes: &[DpEClass], start: u16, target: u16) -> bool {
    if start == target {
        return true;
    }
    let mut visited = [false; MAX_BLOCK_CLASSES];
    let mut stack = [0u16; MAX_BLOCK_CLASSES];
    let mut sp = 0usize;
    if (start as usize) >= MAX_BLOCK_CLASSES {
        return true;
    }
    let Some(mark) = visited.get_mut(start as usize) else { return true };
    *mark = true;
    let Some(slot) = stack.get_mut(sp) else { return true };
    *slot = start;
    sp += 1;
    while sp > 0 {
        sp -= 1;
        let Some(&cur) = stack.get(sp) else { return true };
        let Some(cls) = classes.get(cur as usize) else { return true };
        for &alt in cls.alts.iter().take(cls.alt_count as usize) {
            let (c0, c1) = alt.child_classes();
            for ch in [c0, c1].into_iter().flatten() {
                if ch == target {
                    return true;
                }
                let Some(mark) = visited.get_mut(ch as usize) else { return true };
                if !*mark {
                    *mark = true;
                    if sp < MAX_BLOCK_CLASSES {
                        let Some(slot) = stack.get_mut(sp) else { return true };
                        *slot = ch;
                        sp += 1;
                    }
                }
            }
        }
    }
    false
}

/// Interns or reuses a helper e-class for `alt` (e.g. `Shl(x, 1)` or `Add(a, b)`).
fn intern_helper_class(
    classes: &mut Vec<DpEClass>,
    ty: Ty,
    loc: u32,
    alt: DpNodeAlt,
    alloc: Alloc<'_>,
) -> Option<u16> {
    if let Some(existing) = find_class_with_alt(classes.as_slice(), ty, alt) {
        return Some(existing);
    }
    if classes.len() >= MAX_BLOCK_CLASSES {
        return None;
    }
    let id = u16::try_from(classes.len()).ok()?;
    let mut cls = DpEClass::new(ty, loc, NONE_U32, alt);
    // Unify `Shl(x, 1)` and `Add(x, x)` ONLY for width > 1 (for `i1`, LIR masks shift count
    // `1 & 0 == 0` so `shl i1 x, 1 == x`, whereas `add i1 x, x == 0`).
    if ty.bits(64) > 1 {
        if let DpNodeAlt::BinConst { op: Op::Shl, lhs, rhs_const: 1, .. } = alt {
            cls.push_alt(DpNodeAlt::Bin {
                op: Op::Add,
                lhs,
                rhs: lhs,
                node_cost: op_dag_cost(Op::Add),
            });
        }
    }
    with alloc = alloc {
        classes.push(cls);
    }
    Some(id)
}

/// Bottom-up greedy local tree-cost extraction on one component, returning `(selected, chosen_alt,
/// true_deduplicated_dag_cost)` as the exact baseline for Treewidth DP comparison.
fn solve_component_tree_greedy(
    classes: &[DpEClass],
    comp: &[u16],
    global_to_local: &[u8; MAX_BLOCK_CLASSES],
) -> Result<([bool; MAX_COMP_CLASSES], [u8; MAX_COMP_CLASSES], u32), RuleError> {
    let n = comp.len();
    // A 48-deep binary DAG can expand to 2^48 - 1 tree occurrences.
    let mut tree_cost = [u64::MAX; MAX_COMP_CLASSES];
    let mut chosen_alt = [0u8; MAX_COMP_CLASSES];

    // Wait for every distinct child, then charge each occurrence in the tree.
    // The first alternative wins ties, independent of the order of ready nodes.
    let mut parents = [0u64; MAX_COMP_CLASSES];
    let mut pending = [0u64; MAX_COMP_CLASSES];
    let mut ready = 0u64;
    for (li, &id) in comp.iter().enumerate() {
        let cls = classes.get(id as usize).ok_or(RULE_BOUNDS)?;
        for alt in cls.alts.iter().take(cls.alt_count as usize) {
            let (a, b) = alt.child_classes();
            for ch in [a, b].into_iter().flatten() {
                let child = *global_to_local.get(ch as usize).ok_or(RULE_BOUNDS)? as usize;
                if child >= n {
                    return Err(RuleError::Malformed {
                        pass: "rules",
                        detail: "extraction edge outside its component",
                    });
                }
                *pending.get_mut(li).ok_or(RULE_BOUNDS)? |= 1u64 << child;
                *parents.get_mut(child).ok_or(RULE_BOUNDS)? |= 1u64 << li;
            }
        }
        if *pending.get(li).ok_or(RULE_BOUNDS)? == 0 {
            ready |= 1u64 << li;
        }
    }
    for _ in 0..n {
        if ready == 0 {
            return Err(RuleError::Malformed {
                pass: "rules",
                detail: "cycle in extraction alternatives",
            });
        }
        let li = ready.trailing_zeros() as usize;
        ready &= ready - 1;
        let cls = classes.get(*comp.get(li).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)?;
        for ai in 0..cls.alt_count as usize {
            let alt = *cls.alts.get(ai).ok_or(RULE_BOUNDS)?;
            let mut cost = u64::from(alt.node_cost());
            let (a, b) = alt.child_classes();
            for ch in [a, b].into_iter().flatten() {
                let child = *global_to_local.get(ch as usize).ok_or(RULE_BOUNDS)? as usize;
                cost = cost.checked_add(*tree_cost.get(child).ok_or(RULE_BOUNDS)?).ok_or(RuleError::Malformed {
                    pass: "rules",
                    detail: "extraction tree cost overflow",
                })?;
            }
            if cost < *tree_cost.get(li).ok_or(RULE_BOUNDS)? {
                *tree_cost.get_mut(li).ok_or(RULE_BOUNDS)? = cost;
                *chosen_alt.get_mut(li).ok_or(RULE_BOUNDS)? = u8::try_from(ai).map_err(|_| RULE_BOUNDS)?;
            }
        }
        let mut users = *parents.get(li).ok_or(RULE_BOUNDS)?;
        while users != 0 {
            let parent = users.trailing_zeros() as usize;
            users &= users - 1;
            *pending.get_mut(parent).ok_or(RULE_BOUNDS)? &= !(1u64 << li);
            if *pending.get(parent).ok_or(RULE_BOUNDS)? == 0 {
                ready |= 1u64 << parent;
            }
        }
    }

    // Walk reachable selected nodes from component roots to compute true deduplicated DAG cost.
    let mut selected = [false; MAX_COMP_CLASSES];
    let mut stack = [0usize; MAX_COMP_CLASSES];
    let mut sp = 0usize;
    for li in 0..n {
        if classes.get(*comp.get(li).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)?.is_root && !*selected.get(li).ok_or(RULE_BOUNDS)? {
            *selected.get_mut(li).ok_or(RULE_BOUNDS)? = true;
            *stack.get_mut(sp).ok_or(RULE_BOUNDS)? = li;
            sp += 1;
        }
    }
    while sp > 0 {
        sp -= 1;
        let li = *stack.get(sp).ok_or(RULE_BOUNDS)?;
        let cls = classes.get(*comp.get(li).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)?;
        let alt = *cls.alts.get(*chosen_alt.get(li).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)?;
        let (c0, c1) = alt.child_classes();
        for ch in [c0, c1].into_iter().flatten() {
            let lch = *global_to_local.get(ch as usize).ok_or(RULE_BOUNDS)? as usize;
            if lch < n && !*selected.get(lch).ok_or(RULE_BOUNDS)? {
                *selected.get_mut(lch).ok_or(RULE_BOUNDS)? = true;
                *stack.get_mut(sp).ok_or(RULE_BOUNDS)? = lch;
                sp += 1;
            }
        }
    }

    let mut dag_cost = 0u32;
    for li in 0..n {
        if *selected.get(li).ok_or(RULE_BOUNDS)? {
            let cls = classes.get(*comp.get(li).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)?;
            dag_cost = dag_cost.checked_add(cls.alts.get(*chosen_alt.get(li).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)?.node_cost())
                .ok_or(RuleError::Malformed {
                    pass: "rules",
                    detail: "extraction DAG cost overflow",
                })?;
        }
    }
    Ok((selected, chosen_alt, dag_cost))
}

/// Exact Bottom-Up Treewidth / Statewalk DP DAG extractor for bounded-treewidth (`<= 6`)
/// connected components.
///
/// Guarantees:
/// - Every selected e-class `c` has at least one chosen alternative whose children are ALL selected.
/// - Every root e-class is selected.
/// - Each selected e-class's `node_cost` is charged **exactly once** at its unique `owner_bag[c]`,
///   optimizing true deduplicated shared-subexpression DAG cost globally (zero ILP solver!).
/// - Returns `None` if the component exceeds [`MAX_EXTRACTION_TREEWIDTH`] (caller records fallback).
fn solve_component_treewidth_dp(
    classes: &[DpEClass],
    comp: &[u16],
    global_to_local: &[u8; MAX_BLOCK_CLASSES],
    alloc: Alloc<'_>,
) -> Option<([bool; MAX_COMP_CLASSES], [u8; MAX_COMP_CLASSES], u32)> {
    let n = comp.len();
    if n == 0 || n > MAX_COMP_CLASSES {
        return None;
    }

    // 1. Build primal clique graph: for each e-class `li`, form a clique over `{li} U all_children(li)`.
    let mut adj = [0u64; MAX_COMP_CLASSES];
    let mut clique_of = [0u64; MAX_COMP_CLASSES];
    for li in 0..n {
        let cls = classes.get(*comp.get(li)? as usize)?;
        let mut mask = 1u64 << li;
        for ai in 0..cls.alt_count as usize {
            let (c0, c1) = cls.alts.get(ai)?.child_classes();
            for ch in [c0, c1].into_iter().flatten() {
                let lch = *global_to_local.get(ch as usize)?;
                if lch == NONE_U8 || (lch as usize) >= n {
                    return None;
                }
                mask |= 1u64 << lch;
            }
        }
        if (mask.count_ones() as usize) > MAX_BAG_SIZE {
            return None;
        }
        *clique_of.get_mut(li)? = mask;
        let mut rem = mask;
        while rem != 0 {
            let u = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            *adj.get_mut(u)? |= mask & !(1u64 << u);
        }
    }

    // 2. Min-Degree elimination with hard width cap `MAX_EXTRACTION_TREEWIDTH` (`6`).
    // Keep only eligible degrees. Removing a vertex or filling its clique
    // affects only its neighbors. Low bits break ties by original local ID.
    const { assert!(MAX_BAG_SIZE <= 64); }
    let mut by_degree = [0u64; MAX_BAG_SIZE];
    for (v, &edges) in adj.iter().take(n).enumerate() {
        let degree = edges.count_ones() as usize;
        if degree <= MAX_EXTRACTION_TREEWIDTH {
            *by_degree.get_mut(degree)? |= 1u64 << v;
        }
    }
    let mut bag_verts = [[0u8; MAX_BAG_SIZE]; MAX_COMP_CLASSES];
    let mut bag_len = [0u8; MAX_COMP_CLASSES];
    let mut bag_mask = [0u64; MAX_COMP_CLASSES];
    let mut elim_step = [NONE_U8; MAX_COMP_CLASSES];

    for step in 0..n {
        let bucket = by_degree.iter_mut().find(|bits| **bits != 0)?;
        let v = bucket.trailing_zeros() as usize;
        *bucket &= *bucket - 1;
        let nbrs = *adj.get(v)?;
        *elim_step.get_mut(v)? = u8::try_from(step).ok()?;
        *bag_verts.get_mut(step)?.get_mut(0)? = u8::try_from(v).ok()?;
        let mut len = 1usize;
        let mut rem = nbrs;
        while rem != 0 {
            let u = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            *bag_verts.get_mut(step)?.get_mut(len)? = u8::try_from(u).ok()?;
            len += 1;
        }
        *bag_len.get_mut(step)? = u8::try_from(len).ok()?;
        *bag_mask.get_mut(step)? = (1u64 << v) | nbrs;

        // Fill edges among surviving neighbors of `v`.
        let mut fill = nbrs;
        while fill != 0 {
            let u = fill.trailing_zeros() as usize;
            fill &= fill - 1;
            let old_degree = adj.get(u)?.count_ones() as usize;
            if old_degree <= MAX_EXTRACTION_TREEWIDTH {
                *by_degree.get_mut(old_degree)? &= !(1u64 << u);
            }
            *adj.get_mut(u)? = (*adj.get(u)? | nbrs) & !((1u64 << v) | (1u64 << u));
            let degree = adj.get(u)?.count_ones() as usize;
            if degree <= MAX_EXTRACTION_TREEWIDTH {
                *by_degree.get_mut(degree)? |= 1u64 << u;
            }
        }
    }

    // 3. Connect elimination tree: parent of `step` is the earliest later-eliminated vertex in `B_step \ {v}`.
    let mut parent_bag = [NONE_U8; MAX_COMP_CLASSES];
    let mut child_bags = [0u64; MAX_COMP_CLASSES];
    for step in 0..n {
        let len = *bag_len.get(step)? as usize;
        let mut earliest = NONE_U8;
        for j in 1..len {
            let u = *bag_verts.get(step)?.get(j)? as usize;
            let es = *elim_step.get(u)?;
            if es < earliest {
                earliest = es;
            }
        }
        *parent_bag.get_mut(step)? = earliest;
        if earliest != NONE_U8 {
            *child_bags.get_mut(earliest as usize)? |= 1u64 << step;
        }
    }

    // 4. Assign unique `owner_bag[li]` containing `{li} U all_children(li)`.
    let mut owner_bag = [NONE_U8; MAX_COMP_CLASSES];
    for li in 0..n {
        let mut rem = *clique_of.get(li)?;
        let mut first_step = NONE_U8;
        while rem != 0 {
            let u = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            if *elim_step.get(u)? < first_step {
                first_step = *elim_step.get(u)?;
            }
        }
        if first_step == NONE_U8 || (*bag_mask.get(first_step as usize)? & *clique_of.get(li)?) != *clique_of.get(li)?
        {
            return None;
        }
        *owner_bag.get_mut(li)? = first_step;
    }

    // 5. Bottom-Up Statewalk DP in elimination order `step = 0..n` (valid post-order since `parent > step`).
    let mut dp = guard_vec(
        with alloc = alloc { Vec::from_elem([INF_COST; MAX_BAG_STATES], n) },
        alloc,
    );
    let mut child_best_bit = guard_vec(
        with alloc = alloc { Vec::from_elem([0u8; MAX_SEP_STATES], n) },
        alloc,
    );

    // Helper: position of vertex `v` inside `bag_verts[step][..len]`.
    let pos_in_bag = |step: usize, v: u8| -> Option<u8> {
        let len = *bag_len.get(step)? as usize;
        for j in 0..len {
            if *bag_verts.get(step)?.get(j)? == v {
                return Some(u8::try_from(j).ok()?);
            }
        }
        None
    };

    for step in 0..n {
        let len = *bag_len.get(step)? as usize;
        let num_states = 1usize << len;

        // Precompute root-bit mask and list of e-classes owned by `step`.
        let mut root_bits = 0usize;
        for j in 0..len {
            let li = *bag_verts.get(step)?.get(j)? as usize;
            if classes.get(*comp.get(li)? as usize)?.is_root {
                root_bits |= 1usize << j;
            }
        }
        let mut owned = [0u8; MAX_BAG_SIZE];
        let mut owned_pos = [0u8; MAX_BAG_SIZE];
        let mut owned_cnt = 0usize;
        for j in 0..len {
            let li = *bag_verts.get(step)?.get(j)? as usize;
            if *owner_bag.get(li)? as usize == step {
                *owned.get_mut(owned_cnt)? = u8::try_from(li).ok()?;
                *owned_pos.get_mut(owned_cnt)? = u8::try_from(j).ok()?;
                owned_cnt += 1;
            }
        }

        // Local cost for each valid bag state `mask`.
        for mask in 0..num_states {
            if (mask & root_bits) != root_bits {
                continue;
            }
            let mut cost = 0u32;
            let mut valid = true;
            for k in 0..owned_cnt {
                let li = *owned.get(k)? as usize;
                let bit = *owned_pos.get(k)? as usize;
                if ((mask >> bit) & 1) == 0 {
                    continue;
                }
                let cls = classes.get(*comp.get(li)? as usize)?;
                let mut best_alt_cost = INF_COST;
                for ai in 0..cls.alt_count as usize {
                    let alt = *cls.alts.get(ai)?;
                    let (c0, c1) = alt.child_classes();
                    let mut children_set = true;
                    for ch in [c0, c1].into_iter().flatten() {
                        let lch = *global_to_local.get(ch as usize)?;
                        let Some(p) = pos_in_bag(step, lch) else {
                            children_set = false;
                            break;
                        };
                        if ((mask >> p) & 1) == 0 {
                            children_set = false;
                            break;
                        }
                    }
                    if children_set && alt.node_cost() < best_alt_cost {
                        best_alt_cost = alt.node_cost();
                    }
                }
                if best_alt_cost >= INF_COST {
                    valid = false;
                    break;
                }
                cost = cost.saturating_add(best_alt_cost);
            }
            if valid {
                *dp.get_mut(step)?.get_mut(mask)? = cost;
            }
        }

        // Child bits preserve ascending elimination order.
        let mut children = *child_bags.get(step)?;
        while children != 0 {
            let ch = children.trailing_zeros() as usize;
            children &= children - 1;
            let ch_len = *bag_len.get(ch)? as usize;
            let sep_len = ch_len.saturating_sub(1);
            let sep_states = 1usize << sep_len;

            // Project `dp[ch]` over forgotten vertex `bag_verts[ch][0]` (bit 0).
            let mut sep_best = [INF_COST; MAX_SEP_STATES];
            for sep_idx in 0..sep_states {
                let c0 = *dp.get(ch)?.get(sep_idx << 1)?;
                let c1 = *dp.get(ch)?.get((sep_idx << 1) | 1)?;
                if c1 < c0 {
                    *sep_best.get_mut(sep_idx)? = c1;
                    *child_best_bit.get_mut(ch)?.get_mut(sep_idx)? = 1;
                } else {
                    *sep_best.get_mut(sep_idx)? = c0;
                    *child_best_bit.get_mut(ch)?.get_mut(sep_idx)? = 0;
                }
            }

            // Map each separator vertex `bag_verts[ch][1..ch_len]` to its bit in parent bag `step`.
            let mut map_to_parent = [0u8; MAX_EXTRACTION_TREEWIDTH];
            for j in 0..sep_len {
                let v = *bag_verts.get(ch)?.get(j + 1)?;
                let Some(p) = pos_in_bag(step, v) else {
                    return None;
                };
                *map_to_parent.get_mut(j)? = p;
            }

            for p_mask in 0..num_states {
                let cur = *dp.get(step)?.get(p_mask)?;
                if cur >= INF_COST {
                    continue;
                }
                let mut sep_idx = 0usize;
                for j in 0..sep_len {
                    if ((p_mask >> *map_to_parent.get(j)?) & 1) != 0 {
                        sep_idx |= 1usize << j;
                    }
                }
                let add = *sep_best.get(sep_idx)?;
                if add >= INF_COST {
                    *dp.get_mut(step)?.get_mut(p_mask)? = INF_COST;
                } else {
                    *dp.get_mut(step)?.get_mut(p_mask)? = cur.saturating_add(add);
                }
            }
        }
    }

    // 6. Top-Down Backtracking from root bag(s) (`step = n-1` down to `0`).
    let mut chosen_mask = [0u8; MAX_COMP_CLASSES];
    let mut total_opt_cost = 0u32;
    for step in (0..n).rev() {
        let len = *bag_len.get(step)? as usize;
        let num_states = 1usize << len;
        let p = *parent_bag.get(step)?;
        if p == NONE_U8 {
            let mut best_m = 0usize;
            let mut best_c = INF_COST;
            for mask in 0..num_states {
                if *dp.get(step)?.get(mask)? < best_c {
                    best_c = *dp.get(step)?.get(mask)?;
                    best_m = mask;
                }
            }
            if best_c >= INF_COST {
                return None;
            }
            *chosen_mask.get_mut(step)? = u8::try_from(best_m).ok()?;
            total_opt_cost = total_opt_cost.saturating_add(best_c);
        } else {
            let p_step = p as usize;
            let p_mask = usize::from(*chosen_mask.get(p_step)?);
            let sep_len = len.saturating_sub(1);
            let mut sep_idx = 0usize;
            for j in 0..sep_len {
                let v = *bag_verts.get(step)?.get(j + 1)?;
                let Some(pb) = pos_in_bag(p_step, v) else {
                    return None;
                };
                if ((p_mask >> pb) & 1) != 0 {
                    sep_idx |= 1usize << j;
                }
            }
            let fbit = usize::from(*child_best_bit.get(step)?.get(sep_idx)?);
            *chosen_mask.get_mut(step)? = u8::try_from((sep_idx << 1) | fbit).ok()?;
        }
    }

    // Extract `(selected, chosen_alt)` for every e-class from its unique `owner_bag`.
    let mut selected = [false; MAX_COMP_CLASSES];
    let mut chosen_alt = [0u8; MAX_COMP_CLASSES];
    for li in 0..n {
        let ob = *owner_bag.get(li)? as usize;
        let mask = usize::from(*chosen_mask.get(ob)?);
        let Some(bit) = pos_in_bag(ob, u8::try_from(li).ok()?) else {
            return None;
        };
        if ((mask >> bit) & 1) == 0 {
            continue;
        }
        *selected.get_mut(li)? = true;
        let cls = classes.get(*comp.get(li)? as usize)?;
        let mut best_c = INF_COST;
        let mut best_a = 0u8;
        for ai in 0..cls.alt_count as usize {
            let alt = *cls.alts.get(ai)?;
            let (c0, c1) = alt.child_classes();
            let mut ok = true;
            for ch in [c0, c1].into_iter().flatten() {
                let lch = *global_to_local.get(ch as usize)?;
                let Some(p) = pos_in_bag(ob, lch) else {
                    ok = false;
                    break;
                };
                if ((mask >> p) & 1) == 0 {
                    ok = false;
                    break;
                }
            }
            if ok && alt.node_cost() < best_c {
                best_c = alt.node_cost();
                best_a = u8::try_from(ai).ok()?;
            }
        }
        if best_c >= INF_COST {
            return None;
        }
        *chosen_alt.get_mut(li)? = best_a;
    }

    Some((selected, chosen_alt, total_opt_cost))
}

/// Builds a basic block's acyclic multi-choice E-Graph and extracts globally optimal shared DAGs
/// via bounded Treewidth / Statewalk DP (`tw <= 6`), updating `stats`.
/// Returns `Some(BlockDpPlan)` only if at least one component has a multi-choice DP extraction
/// that improves DAG cost or selects a rewritten e-node.
fn build_and_extract_block_dp<'a>(
    view: View<'_>,
    b_u32: u32,
    plans: &[RewritePlan],
    used_outside_block: &[bool],
    stats: &mut RuleStats,
    alloc: Alloc<'a>,
) -> Result<Option<BlockDpPlan>, RuleError> {
    let range = view.block(Block(b_u32));
    let b_len = range.len();
    if b_len < 2 {
        return Ok(None);
    }

    let mut inst_to_class = guard_vec(with alloc = alloc { Vec::from_elem(NONE_U16, b_len) }, alloc);
    let mut classes = guard_vec(Vec::<DpEClass>::new(), alloc);

    let resolve_opnd = |old_v: u32, inst_to_class: &[u16]| -> DpOperand {
        let rv = resolve_alias(old_v, plans);
        if range.contains(&(rv as usize)) {
            let c = inst_to_class.get(rv as usize - range.start).copied().unwrap_or(NONE_U16);
            if c != NONE_U16 {
                return DpOperand::Class(c);
            }
        }
        DpOperand::External(rv)
    };

    // 1. Populate pure scalar integer binary ops in block order with algebraic alternatives.
    for inst in range.start..range.end {
        if classes.len() >= MAX_BLOCK_CLASSES {
            break;
        }
        let ty = view.ty(Value(u32::try_from(inst).map_err(|_| RULE_BOUNDS)?));
        if !ty.is_scalar() || !ty.is_int() {
            continue;
        }
        let width = ty.bits(view.head.ptr_bits);
        let wmask = width_mask(width);
        let loc = *view.locs.get(inst).ok_or(RULE_BOUNDS)?;
        let local_idx = inst - range.start;

        // Decode either a Step-3 `BinaryWithConst` or an unrewritten pure binary instruction.
        let (eff_op, lhs_opnd, rhs_opnd, rhs_const_opt) = match *plans.get(inst).ok_or(RULE_BOUNDS)? {
            RewritePlan::BinaryWithConst { op, lhs, rhs_const } if is_dp_pure_binop(op) => {
                let lo = resolve_opnd(lhs, inst_to_class.as_slice());
                (op, lo, DpOperand::External(NONE_U32), Some(rhs_const & wmask))
            }
            RewritePlan::Keep => {
                let op = view.op(inst);
                if !is_dp_pure_binop(op) {
                    continue;
                }
                let mut o = view.operands(inst);
                let a = resolve_alias(o.value().0, plans);
                let b = resolve_alias(o.value().0, plans);
                let ca = resolve_const(view, a, plans).map(|(c, _)| c & wmask);
                let cb = resolve_const(view, b, plans).map(|(c, _)| c & wmask);
                if let Some(c) = cb {
                    (op, resolve_opnd(a, inst_to_class.as_slice()), DpOperand::External(NONE_U32), Some(c))
                } else if is_commutative(op) && ca.is_some() {
                    (
                        op,
                        resolve_opnd(b, inst_to_class.as_slice()),
                        DpOperand::External(NONE_U32),
                        ca,
                    )
                } else {
                    let lo = resolve_opnd(a, inst_to_class.as_slice());
                    let ro = resolve_opnd(b, inst_to_class.as_slice());
                    let (cl, cr) = canonical_bin_operands(op, lo, ro);
                    (op, cl, cr, None)
                }
            }
            RewritePlan::BinaryWithConst { .. } | RewritePlan::Alias(_) | RewritePlan::ConstInt(_)
            | RewritePlan::Binary { .. } | RewritePlan::RebasedMem { .. } | RewritePlan::SliceCmp { .. }
            | RewritePlan::Powi { .. } | RewritePlan::SwitchLut(_) | RewritePlan::DataRule(_) => continue,
        };

        let primary_alt = if let Some(rc) = rhs_const_opt {
            DpNodeAlt::BinConst { op: eff_op, lhs: lhs_opnd, rhs_const: rc, node_cost: op_dag_cost(eff_op) }
        } else {
            DpNodeAlt::Bin { op: eff_op, lhs: lhs_opnd, rhs: rhs_opnd, node_cost: op_dag_cost(eff_op) }
        };

        // Check if this exact expression (or canonical equivalent `Add(x, x) == Shl(x, 1)` for
        // `width > 1`) already exists in the block's E-Graph!
        let mut cid_opt = find_class_with_alt(classes.as_slice(), ty, primary_alt);
        if cid_opt.is_none()
            && width > 1
            && eff_op == Op::Add
            && rhs_const_opt.is_none()
            && lhs_opnd == rhs_opnd
        {
            let shl1 = DpNodeAlt::BinConst {
                op: Op::Shl,
                lhs: lhs_opnd,
                rhs_const: 1,
                node_cost: op_dag_cost(Op::Shl),
            };
            cid_opt = find_class_with_alt(classes.as_slice(), ty, shl1);
        }

        let cid = if let Some(existing) = cid_opt {
            classes.get_mut(existing as usize).ok_or(RULE_BOUNDS)?.push_alt(primary_alt);
            if classes.get(existing as usize).ok_or(RULE_BOUNDS)?.first_inst == NONE_U32 {
                classes.get_mut(existing as usize).ok_or(RULE_BOUNDS)?.first_inst = u32::try_from(inst).map_err(|_| RULE_BOUNDS)?;
            }
            existing
        } else {
            let id = u16::try_from(classes.len()).map_err(|_| RULE_BOUNDS)?;
            let mut cls = DpEClass::new(ty, loc, u32::try_from(inst).map_err(|_| RULE_BOUNDS)?, primary_alt);
            // Unify `Shl(x, 1)` <-> `Add(x, x)` strictly for `width > 1`.
            if eff_op == Op::Shl && rhs_const_opt == Some(1) && width > 1 {
                cls.push_alt(DpNodeAlt::Bin {
                    op: Op::Add,
                    lhs: lhs_opnd,
                    rhs: lhs_opnd,
                    node_cost: op_dag_cost(Op::Add),
                });
            } else if eff_op == Op::Add && rhs_const_opt.is_none() && lhs_opnd == rhs_opnd && width > 1 {
                cls.push_alt(DpNodeAlt::BinConst {
                    op: Op::Shl,
                    lhs: lhs_opnd,
                    rhs_const: 1,
                    node_cost: op_dag_cost(Op::Shl),
                });
            }
            with alloc = alloc {
                classes.push(cls);
            }
            id
        };
        *inst_to_class.get_mut(local_idx).ok_or(RULE_BOUNDS)? = cid;

        // Add algebraic strength-reduction alternatives so Treewidth DP can exploit DAG sharing:
        // - `Mul(x, 3) <-> Add(Shl(x, 1), x)`
        // - `Mul(x, 5) <-> Add(Shl(x, 2), x)`
        // - `Mul(x, 6) <-> Shl(Mul(x, 3), 1)` & `Add(Shl(x, 2), Shl(x, 1))`
        // - `Mul(x, 7) <-> Sub(Shl(x, 3), x)`
        // - `Mul(x, 9) <-> Add(Shl(x, 3), x)`
        // - `Mul(x, 10) <-> Shl(Mul(x, 5), 1)`
        if eff_op == Op::Mul {
            if let Some(rc) = rhs_const_opt {
                match rc {
                    3 if width > 1 => {
                        let shl1 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 1,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let Some(c_2x) = intern_helper_class(&mut classes, ty, loc, shl1, alloc) {
                            if !class_can_reach(classes.as_slice(), c_2x, cid) {
                                let (a, b) = canonical_bin_operands(Op::Add, DpOperand::Class(c_2x), lhs_opnd);
                                classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::Bin {
                                    op: Op::Add,
                                    lhs: a,
                                    rhs: b,
                                    node_cost: op_dag_cost(Op::Add),
                                });
                            }
                        }
                    }
                    5 if width > 2 => {
                        let shl2 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 2,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let Some(c_4x) = intern_helper_class(&mut classes, ty, loc, shl2, alloc) {
                            if !class_can_reach(classes.as_slice(), c_4x, cid) {
                                let (a, b) = canonical_bin_operands(Op::Add, DpOperand::Class(c_4x), lhs_opnd);
                                classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::Bin {
                                    op: Op::Add,
                                    lhs: a,
                                    rhs: b,
                                    node_cost: op_dag_cost(Op::Add),
                                });
                            }
                        }
                    }
                    6 if width > 2 => {
                        let mul3 = DpNodeAlt::BinConst {
                            op: Op::Mul,
                            lhs: lhs_opnd,
                            rhs_const: 3,
                            node_cost: op_dag_cost(Op::Mul),
                        };
                        if let Some(c_3x) = find_class_with_alt(classes.as_slice(), ty, mul3) {
                            if !class_can_reach(classes.as_slice(), c_3x, cid) {
                                classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::BinConst {
                                    op: Op::Shl,
                                    lhs: DpOperand::Class(c_3x),
                                    rhs_const: 1,
                                    node_cost: op_dag_cost(Op::Shl),
                                });
                            }
                        }
                        let shl1 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 1,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        let shl2 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 2,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let (Some(c_2x), Some(c_4x)) = (
                            intern_helper_class(&mut classes, ty, loc, shl1, alloc),
                            intern_helper_class(&mut classes, ty, loc, shl2, alloc),
                        ) {
                            if !class_can_reach(classes.as_slice(), c_2x, cid)
                                && !class_can_reach(classes.as_slice(), c_4x, cid)
                            {
                                let (a, b) = canonical_bin_operands(
                                    Op::Add,
                                    DpOperand::Class(c_4x),
                                    DpOperand::Class(c_2x),
                                );
                                classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::Bin {
                                    op: Op::Add,
                                    lhs: a,
                                    rhs: b,
                                    node_cost: op_dag_cost(Op::Add),
                                });
                            }
                        }
                    }
                    7 if width > 3 => {
                        let shl3 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 3,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let Some(c_8x) = intern_helper_class(&mut classes, ty, loc, shl3, alloc) {
                            if !class_can_reach(classes.as_slice(), c_8x, cid) {
                                classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::Bin {
                                    op: Op::Sub,
                                    lhs: DpOperand::Class(c_8x),
                                    rhs: lhs_opnd,
                                    node_cost: op_dag_cost(Op::Sub),
                                });
                            }
                        }
                    }
                    9 if width > 3 => {
                        let shl3 = DpNodeAlt::BinConst {
                            op: Op::Shl,
                            lhs: lhs_opnd,
                            rhs_const: 3,
                            node_cost: op_dag_cost(Op::Shl),
                        };
                        if let Some(c_8x) = intern_helper_class(&mut classes, ty, loc, shl3, alloc) {
                            if !class_can_reach(classes.as_slice(), c_8x, cid) {
                                let (a, b) = canonical_bin_operands(Op::Add, DpOperand::Class(c_8x), lhs_opnd);
                                classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::Bin {
                                    op: Op::Add,
                                    lhs: a,
                                    rhs: b,
                                    node_cost: op_dag_cost(Op::Add),
                                });
                            }
                        }
                    }
                    10 if width > 2 => {
                        let mul5 = DpNodeAlt::BinConst {
                            op: Op::Mul,
                            lhs: lhs_opnd,
                            rhs_const: 5,
                            node_cost: op_dag_cost(Op::Mul),
                        };
                        if let Some(c_5x) = find_class_with_alt(classes.as_slice(), ty, mul5) {
                            if !class_can_reach(classes.as_slice(), c_5x, cid) {
                                classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::BinConst {
                                    op: Op::Shl,
                                    lhs: DpOperand::Class(c_5x),
                                    rhs_const: 1,
                                    node_cost: op_dag_cost(Op::Shl),
                                });
                            }
                        }
                    }
                    0.. => {}
                }
            }
        }

        // Distributivity factoring: `Add/Sub(Mul(a, k), Mul(b, k)) <-> Mul(Add/Sub(a, b), k)`.
        if matches!(eff_op, Op::Add | Op::Sub) && rhs_const_opt.is_none() {
            if let (DpOperand::Class(cl), DpOperand::Class(cr)) = (lhs_opnd, rhs_opnd) {
                let alt_l = *classes.get(cl as usize).ok_or(RULE_BOUNDS)?.alts.first().ok_or(RULE_BOUNDS)?;
                let alt_r = *classes.get(cr as usize).ok_or(RULE_BOUNDS)?.alts.first().ok_or(RULE_BOUNDS)?;
                match (alt_l, alt_r) {
                    (
                        DpNodeAlt::BinConst { op: Op::Mul, lhs: a, rhs_const: k1, .. },
                        DpNodeAlt::BinConst { op: Op::Mul, lhs: b, rhs_const: k2, .. },
                    ) if k1 == k2 => {
                        let (na, nb) = canonical_bin_operands(eff_op, a, b);
                        let inner_alt = DpNodeAlt::Bin {
                            op: eff_op,
                            lhs: na,
                            rhs: nb,
                            node_cost: op_dag_cost(eff_op),
                        };
                        if let Some(c_ab) = intern_helper_class(&mut classes, ty, loc, inner_alt, alloc) {
                            if !class_can_reach(classes.as_slice(), c_ab, cid) {
                                classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::BinConst {
                                    op: Op::Mul,
                                    lhs: DpOperand::Class(c_ab),
                                    rhs_const: k1,
                                    node_cost: op_dag_cost(Op::Mul),
                                });
                            }
                        }
                    }
                    (
                        DpNodeAlt::Bin { op: Op::Mul, lhs: a1, rhs: a2, .. },
                        DpNodeAlt::Bin { op: Op::Mul, lhs: b1, rhs: b2, .. },
                    ) => {
                        let shared = if a2 == b2 {
                            Some((a1, b1, a2))
                        } else if a1 == b1 {
                            Some((a2, b2, a1))
                        } else if a1 == b2 {
                            Some((a2, b1, a1))
                        } else if a2 == b1 {
                            Some((a1, b2, a2))
                        } else {
                            None
                        };
                        if let Some((x, y, k)) = shared {
                            let (nx, ny) = canonical_bin_operands(eff_op, x, y);
                            let inner_alt = DpNodeAlt::Bin {
                                op: eff_op,
                                lhs: nx,
                                rhs: ny,
                                node_cost: op_dag_cost(eff_op),
                            };
                            if let Some(c_xy) =
                                intern_helper_class(&mut classes, ty, loc, inner_alt, alloc)
                            {
                                if !class_can_reach(classes.as_slice(), c_xy, cid) {
                                    let (ml, mr) =
                                        canonical_bin_operands(Op::Mul, DpOperand::Class(c_xy), k);
                                    classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::Bin {
                                        op: Op::Mul,
                                        lhs: ml,
                                        rhs: mr,
                                        node_cost: op_dag_cost(Op::Mul),
                                    });
                                }
                            }
                        }
                    }
                    (DpNodeAlt::BinConst { .. } | DpNodeAlt::Bin { .. }, _) => {}
                }
            }
        }

        // Associative reassociation sharing when `op(b, c)` or `op(a, c)` is ALREADY live in block.
        if is_dp_associative(eff_op) && rhs_const_opt.is_none() {
            for (inner_opnd, outer_opnd) in [(lhs_opnd, rhs_opnd), (rhs_opnd, lhs_opnd)] {
                if let DpOperand::Class(inner_c) = inner_opnd {
                    if let DpNodeAlt::Bin { op: inner_op, lhs: a, rhs: b, .. } =
                        *classes.get(inner_c as usize).ok_or(RULE_BOUNDS)?.alts.first().ok_or(RULE_BOUNDS)?
                    {
                        if inner_op == eff_op {
                            for (other_in, keep_in) in [(b, a), (a, b)] {
                                let (p0, p1) = canonical_bin_operands(eff_op, other_in, outer_opnd);
                                let probe = DpNodeAlt::Bin {
                                    op: eff_op,
                                    lhs: p0,
                                    rhs: p1,
                                    node_cost: op_dag_cost(eff_op),
                                };
                                if let Some(existing_c) =
                                    find_class_with_alt(classes.as_slice(), ty, probe)
                                {
                                    if !class_can_reach(classes.as_slice(), existing_c, cid) {
                                        let (nl, nr) = canonical_bin_operands(
                                            eff_op,
                                            keep_in,
                                            DpOperand::Class(existing_c),
                                        );
                                        classes.get_mut(cid as usize).ok_or(RULE_BOUNDS)?.push_alt(DpNodeAlt::Bin {
                                            op: eff_op,
                                            lhs: nl,
                                            rhs: nr,
                                            node_cost: op_dag_cost(eff_op),
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let n_classes = classes.len();
    if n_classes == 0 {
        return Ok(None);
    }

    // 2. Mark roots (values escaping the block or feeding effectful / non-egraph instructions).
    for inst in range.start..range.end {
        let local_idx = inst - range.start;
        let my_c = *inst_to_class.get(local_idx).ok_or(RULE_BOUNDS)?;
        if my_c != NONE_U16 && *used_outside_block.get(inst).ok_or(RULE_BOUNDS)? {
            classes.get_mut(my_c as usize).ok_or(RULE_BOUNDS)?.is_root = true;
        }
        if my_c == NONE_U16 {
            // Effectful/terminator/non-egraph consumer pins its pure operands as roots!
            let mut invalid = false;
            plans.get(inst).ok_or(RULE_BOUNDS)?.each_value(view, inst, |old_v| {
                let rv = resolve_alias(old_v, plans);
                if range.contains(&(rv as usize)) {
                    let Some(&oc) = inst_to_class.get(rv as usize - range.start) else { invalid = true; return };
                    if oc != NONE_U16 {
                        if let Some(class) = classes.get_mut(oc as usize) { class.is_root = true; }
                        else { invalid = true; }
                    }
                }
            });
            if invalid { return Err(RULE_BOUNDS); }
        }
    }

    // 3. Find e-classes reachable from roots, then partition into undirected connected components.
    let mut reachable_cls = [false; MAX_BLOCK_CLASSES];
    let mut incoming = [0u128; MAX_BLOCK_CLASSES];
    let mut rstack = [0u16; MAX_BLOCK_CLASSES];
    let mut rsp = 0usize;
    for c in 0..n_classes {
        if classes.get(c).ok_or(RULE_BOUNDS)?.is_root {
            *reachable_cls.get_mut(c).ok_or(RULE_BOUNDS)? = true;
            *rstack.get_mut(rsp).ok_or(RULE_BOUNDS)? = u16::try_from(c).map_err(|_| RULE_BOUNDS)?;
            rsp += 1;
        }
    }
    while rsp > 0 {
        rsp -= 1;
        let cur = *rstack.get(rsp).ok_or(RULE_BOUNDS)? as usize;
        for ai in 0..classes.get(cur).ok_or(RULE_BOUNDS)?.alt_count as usize {
            let (c0, c1) = classes.get(cur).ok_or(RULE_BOUNDS)?.alts.get(ai).ok_or(RULE_BOUNDS)?.child_classes();
            for ch in [c0, c1].into_iter().flatten() {
                *incoming.get_mut(ch as usize).ok_or(RULE_BOUNDS)? |= 1u128 << cur;
                if !*reachable_cls.get(ch as usize).ok_or(RULE_BOUNDS)? {
                    *reachable_cls.get_mut(ch as usize).ok_or(RULE_BOUNDS)? = true;
                    *rstack.get_mut(rsp).ok_or(RULE_BOUNDS)? = ch;
                    rsp += 1;
                }
            }
        }
    }

    let mut in_dp_component = guard_vec(with alloc = alloc { Vec::from_elem(false, n_classes) }, alloc);
    let mut selected = guard_vec(with alloc = alloc { Vec::from_elem(false, n_classes) }, alloc);
    let mut chosen_alt = guard_vec(with alloc = alloc { Vec::from_elem(0u8, n_classes) }, alloc);
    let mut comp_visited = [false; MAX_BLOCK_CLASSES];
    let mut any_dp_active = false;

    for seed in 0..n_classes {
        if !*reachable_cls.get(seed).ok_or(RULE_BOUNDS)? || *comp_visited.get(seed).ok_or(RULE_BOUNDS)? {
            continue;
        }
        // BFS undirected connected component over reachable e-classes.
        let mut comp = [0u16; MAX_BLOCK_CLASSES];
        let mut comp_len = 0usize;
        *comp_visited.get_mut(seed).ok_or(RULE_BOUNDS)? = true;
        *comp.get_mut(comp_len).ok_or(RULE_BOUNDS)? = u16::try_from(seed).map_err(|_| RULE_BOUNDS)?;
        comp_len += 1;
        let mut head = 0usize;
        let mut has_multi_choice = false;
        while head < comp_len {
            let cur = *comp.get(head).ok_or(RULE_BOUNDS)? as usize;
            head += 1;
            if classes.get(cur).ok_or(RULE_BOUNDS)?.alt_count >= 2 {
                has_multi_choice = true;
            }
            // Outgoing edges.
            for ai in 0..classes.get(cur).ok_or(RULE_BOUNDS)?.alt_count as usize {
                let (c0, c1) = classes.get(cur).ok_or(RULE_BOUNDS)?.alts.get(ai).ok_or(RULE_BOUNDS)?.child_classes();
                for ch in [c0, c1].into_iter().flatten() {
                    if *reachable_cls.get(ch as usize).ok_or(RULE_BOUNDS)? && !*comp_visited.get(ch as usize).ok_or(RULE_BOUNDS)? {
                        *comp_visited.get_mut(ch as usize).ok_or(RULE_BOUNDS)? = true;
                        *comp.get_mut(comp_len).ok_or(RULE_BOUNDS)? = ch;
                        comp_len += 1;
                    }
                }
            }
            // The traversal above indexed only reachable parents. Low bits
            // preserve the same incoming order as ascending class IDs.
            let mut users = *incoming.get(cur).ok_or(RULE_BOUNDS)?;
            while users != 0 {
                let other = users.trailing_zeros() as usize;
                users &= users - 1;
                if !*comp_visited.get(other).ok_or(RULE_BOUNDS)? {
                    *comp_visited.get_mut(other).ok_or(RULE_BOUNDS)? = true;
                    *comp.get_mut(comp_len).ok_or(RULE_BOUNDS)? = u16::try_from(other).map_err(|_| RULE_BOUNDS)?;
                    comp_len += 1;
                }
            }
        }

        if !has_multi_choice {
            continue;
        }

        // Only solve components that fit in `MAX_COMP_CLASSES`; otherwise record fallback explicitly.
        if comp_len > MAX_COMP_CLASSES {
            stats.treewidth_dp_fallbacks = stats.treewidth_dp_fallbacks.saturating_add(1);
            continue;
        }

        let mut global_to_local = [NONE_U8; MAX_BLOCK_CLASSES];
        for li in 0..comp_len {
            *global_to_local.get_mut(*comp.get(li).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)? = u8::try_from(li).map_err(|_| RULE_BOUNDS)?;
        }
        let (greedy_sel, greedy_alt, greedy_dag_cost) =
            solve_component_tree_greedy(classes.as_slice(), comp.get(..comp_len).ok_or(RULE_BOUNDS)?, &global_to_local)?;

        match solve_component_treewidth_dp(
            classes.as_slice(),
            comp.get(..comp_len).ok_or(RULE_BOUNDS)?,
            &global_to_local,
            alloc,
        ) {
            Some((dp_sel, dp_alt, dp_dag_cost)) => {
                stats.treewidth_dp_extractions = stats.treewidth_dp_extractions.saturating_add(1);
                let (win_sel, win_alt, saved) = if dp_dag_cost <= greedy_dag_cost {
                    (dp_sel, dp_alt, greedy_dag_cost - dp_dag_cost)
                } else {
                    (greedy_sel, greedy_alt, 0)
                };
                stats.treewidth_dp_cost_saved = stats.treewidth_dp_cost_saved.saturating_add(saved);
                // Commit extracted component whenever DP saves DAG cost or selects any non-0 alt.
                let mut any_non_orig = saved > 0;
                for li in 0..comp_len {
                    if *win_sel.get(li).ok_or(RULE_BOUNDS)? && *win_alt.get(li).ok_or(RULE_BOUNDS)? != 0 {
                        any_non_orig = true;
                        break;
                    }
                    if !*win_sel.get(li).ok_or(RULE_BOUNDS)? && classes.get(*comp.get(li).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)?.first_inst != NONE_U32 {
                        any_non_orig = true;
                        break;
                    }
                }
                if any_non_orig {
                    any_dp_active = true;
                    for li in 0..comp_len {
                        let gc = *comp.get(li).ok_or(RULE_BOUNDS)? as usize;
                        *in_dp_component.get_mut(gc).ok_or(RULE_BOUNDS)? = true;
                        *selected.get_mut(gc).ok_or(RULE_BOUNDS)? = *win_sel.get(li).ok_or(RULE_BOUNDS)?;
                        *chosen_alt.get_mut(gc).ok_or(RULE_BOUNDS)? = *win_alt.get(li).ok_or(RULE_BOUNDS)?;
                    }
                }
            }
            None => {
                stats.treewidth_dp_fallbacks = stats.treewidth_dp_fallbacks.saturating_add(1);
            }
        }
    }

    if !any_dp_active {
        return Ok(None);
    }

    // Any pure e-class unreachable from roots is dead inside this block; mark it skipped so no
    // dead consumer can fall through to Step-6 copy and reference an unselected DP e-class.
    for c in 0..n_classes {
        if !*reachable_cls.get(c).ok_or(RULE_BOUNDS)? {
            *in_dp_component.get_mut(c).ok_or(RULE_BOUNDS)? = true;
            *selected.get_mut(c).ok_or(RULE_BOUNDS)? = false;
        }
    }

    Ok(Some(BlockDpPlan {
        block_start_inst: range.start,
        inst_to_class: inst_to_class.into_inner(),
        classes: classes.into_inner(),
        in_dp_component: in_dp_component.into_inner(),
        selected: selected.into_inner(),
        chosen_alt: chosen_alt.into_inner(),
    }))
}

/// Lazily emits `root_cid` (and any un-emitted child e-classes in topological post-order) into
/// `writer`, caching each materialized e-class in `dp_emitted` so shared subexpressions emit ONCE.
#[expect(
    clippy::too_many_arguments,
    reason = "topological DAG emitter updating value map and fixup list"
)]
fn emit_dp_class(
    plan: &BlockDpPlan,
    root_cid: u16,
    dp_emitted: &mut [u32],
    writer: &mut FuncWriter<'_>,
    val_map: &[u32],
    plans: &[RewritePlan],
    val_fixups: &mut Vec<(FixupSite, u32)>,
    alloc: Alloc<'_>,
) -> Result<u32, RuleError> {
    if *dp_emitted.get(root_cid as usize).ok_or(RULE_BOUNDS)? != NONE_U32 {
        return Ok(*dp_emitted.get(root_cid as usize).ok_or(RULE_BOUNDS)?);
    }
    let mut stack = [0u16; MAX_BLOCK_CLASSES];
    let mut sp = 0usize;
    *stack.get_mut(sp).ok_or(RULE_BOUNDS)? = root_cid;
    sp += 1;

    while sp > 0 {
        let cid = *stack.get(sp - 1).ok_or(RULE_BOUNDS)? as usize;
        if *dp_emitted.get(cid).ok_or(RULE_BOUNDS)? != NONE_U32 {
            sp -= 1;
            continue;
        }
        let cls = plan.classes.get(cid).ok_or(RULE_BOUNDS)?;
        let alt = *cls.alts.get(*plan.chosen_alt.get(cid).ok_or(RULE_BOUNDS)? as usize).ok_or(RULE_BOUNDS)?;
        let (c0, c1) = alt.child_classes();
        let mut pushed_child = false;
        for ch in [c0, c1].into_iter().flatten() {
            if *dp_emitted.get(ch as usize).ok_or(RULE_BOUNDS)? == NONE_U32 && sp < MAX_BLOCK_CLASSES {
                *stack.get_mut(sp).ok_or(RULE_BOUNDS)? = ch;
                sp += 1;
                pushed_child = true;
            }
        }
        if pushed_child {
            continue;
        }

        sp -= 1;
        let emitted_v = match alt {
            DpNodeAlt::Bin { op, lhs, rhs, .. } => {
                let (lv, l_fix) = match lhs {
                    DpOperand::Class(ch) => (*dp_emitted.get(ch as usize).ok_or(RULE_BOUNDS)?, NONE_U32),
                    DpOperand::External(ov) => {
                        let rv = resolve_alias(ov, plans);
                        (*val_map.get(rv as usize).ok_or(RULE_BOUNDS)?, rv)
                    }
                };
                let (rv_val, r_fix) = match rhs {
                    DpOperand::Class(ch) => (*dp_emitted.get(ch as usize).ok_or(RULE_BOUNDS)?, NONE_U32),
                    DpOperand::External(ov) => {
                        let rv = resolve_alias(ov, plans);
                        (*val_map.get(rv as usize).ok_or(RULE_BOUNDS)?, rv)
                    }
                };
                let extra_pos = writer.func.extra.len();
                let v = writer.binary(op, Flags::NONE, cls.ty, Value(lv), Value(rv_val), cls.loc);
                if lv == NONE_U32 && l_fix != NONE_U32 {
                    with alloc = alloc {
                        val_fixups.push((FixupSite::Extra(extra_pos), l_fix));
                    }
                }
                if rv_val == NONE_U32 && r_fix != NONE_U32 {
                    with alloc = alloc {
                        val_fixups.push((FixupSite::Extra(extra_pos + 1), r_fix));
                    }
                }
                v.0
            }
            DpNodeAlt::BinConst { op, lhs, rhs_const, .. } => {
                let (lv, l_fix) = match lhs {
                    DpOperand::Class(ch) => (*dp_emitted.get(ch as usize).ok_or(RULE_BOUNDS)?, NONE_U32),
                    DpOperand::External(ov) => {
                        let rv = resolve_alias(ov, plans);
                        (*val_map.get(rv as usize).ok_or(RULE_BOUNDS)?, rv)
                    }
                };
                let c_val = writer.iconst(cls.ty, rhs_const, cls.loc)?;
                let extra_pos = writer.func.extra.len();
                let v = writer.binary(op, Flags::NONE, cls.ty, Value(lv), c_val, cls.loc);
                if lv == NONE_U32 && l_fix != NONE_U32 {
                    with alloc = alloc {
                        val_fixups.push((FixupSite::Extra(extra_pos), l_fix));
                    }
                }
                v.0
            }
        };
        *dp_emitted.get_mut(cid).ok_or(RULE_BOUNDS)? = emitted_v;
    }

    Ok(*dp_emitted.get(root_cid as usize).ok_or(RULE_BOUNDS)?)
}

/// Apply verified rewrites and extract shared expressions under a bounded cost model.
/// An unchanged function stays borrowed by the caller.
pub fn apply_rules<'a>(
    view: View<'_>,
    fuel: RuleFuel,
    alloc: Alloc<'a>,
) -> Result<Option<Func<Alloc<'a>>>, RuleError> {
    egraph_changes::<NoBcePlant>(view, fuel, alloc).map(|(replacement, _)| replacement)
}

#[cfg(test)]
fn apply_rules_owned<'a>(
    view: View<'_>,
    fuel: RuleFuel,
    alloc: Alloc<'a>,
) -> Result<RuleOutput<'a>, RuleError> {
    apply_rules_with_policy::<NoBcePlant>(view, fuel, alloc)
}

/// Parameterized entry point allowing DST planted-bug controls (`NoBcePlant` vs `UnsoundBcePlant`).
#[cfg(test)]
fn apply_rules_with_policy<'a, P: RulePlantPolicy>(
    view: View<'_>,
    fuel: RuleFuel,
    alloc: Alloc<'a>,
) -> Result<RuleOutput<'a>, RuleError> {
    let (output, stats) = egraph_changes::<P>(view, fuel, alloc)?;
    Ok(RuleOutput {
        changed: output.is_some(),
        func: output.unwrap_or_else(|| view.to_func_in(alloc)),
        stats,
    })
}

fn egraph_changes<'a, P: RulePlantPolicy>(
    view: View<'_>,
    fuel: RuleFuel,
    alloc: Alloc<'a>,
) -> Result<(Option<Func<Alloc<'a>>>, RuleStats), RuleError> {
    verify_in(view, alloc).map_err(|error| RuleError::Verify {
        pass: "rules_entry",
        error,
    })?;

    // Branch facts and shared expressions require stable SSA values. Resume
    // rebinds entry parameters and unfrozen uninit can differ between uses.
    if super::aegraph::unstable_values(&view) {
        return Ok((None, RuleStats::default()));
    }
    let cpu = !Conv::from_byte(view.sig(SigId(view.head.sig)).conv).is_some_and(Conv::is_gpu);
    let initial_cfg = CfgAnalysis::build(&view, alloc);
    let promoted = if cpu {
        promote_enum_slot_tags(view, &initial_cfg, fuel.max_rewrites, alloc)?
    } else {
        None
    };
    let tagphi_promoted = promoted.as_ref().map_or(0, |(_, count)| *count);
    let view = promoted.as_ref().map_or(view, |(func, _)| func.view());
    let promoted_cfg = promoted.as_ref().map(|_| CfgAnalysis::build(&view, alloc));
    let cfg = promoted_cfg.as_ref().unwrap_or(&initial_cfg);
    let (replacement, stats) = BrandedAlloc::scope(alloc, |branded| {
        let facts = LinearGuard::new(ValueInfo::analyze(view, branded), |f| f.free(branded));
        rewrite_with_facts::<P>(view, cfg, &facts, cpu, tagphi_promoted, fuel, alloc)
    })?;
    Ok((replacement.or_else(|| promoted.map(|(func, _)| func)), stats))
}

fn rewrite_with_facts<'a, P: RulePlantPolicy>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'a>>,
    facts: &ValueInfo<'_>,
    cpu: bool,
    tagphi_promoted: u32,
    fuel: RuleFuel,
    alloc: Alloc<'a>,
) -> Result<(Option<Func<Alloc<'a>>>, RuleStats), RuleError> {
    let n_insts = view.len();
    let n_blocks = view.blocks();
    if n_insts == 0 || n_blocks == 0 {
        return Ok((None, RuleStats::default()));
    }
    let ptr_ty = Ty::int(view.head.ptr_bits)
        .filter(|_| matches!(view.head.ptr_bits, 32 | 64))
        .ok_or(RuleError::Malformed { pass: "rules", detail: "invalid pointer width" })?;

    let mut block_of = guard_vec(with alloc = alloc { Vec::from_elem(0u32, n_insts) }, alloc);
    for b in 0..n_blocks {
        let range = view.block(Block(u32::try_from(b).map_err(|_| RULE_BOUNDS)?));
        for inst in range.start..range.end {
            *block_of.get_mut(inst).ok_or(RULE_BOUNDS)? = u32::try_from(b).map_err(|_| RULE_BOUNDS)?;
        }
    }

    // Layer only equalities, slot tags and relational guards over canonical ValueInfo.
    let fact_cap = (n_blocks.saturating_mul(6)).min(fuel.max_facts as usize);
    let slots = guard_vec(slot_tag_history(view, alloc), alloc);
    let colored = LinearGuard::new(
        ColoredBranchLayer::build(view, cfg, slots.as_slice(), fact_cap, alloc)?,
        move |layer| layer.drop_with_alloc(alloc),
    );
    let rel_facts = guard_vec(
        collect_relational_facts::<P>(view, cfg, facts, &colored, fact_cap, alloc),
        alloc,
    );
    let mut rel_fuel = (fuel.max_rewrites as usize).saturating_mul(16).max(256);

    let mut plans = guard_vec(
        with alloc = alloc { Vec::from_elem(RewritePlan::Keep, n_insts) },
        alloc,
    );
    // Branch fold decisions: `NONE_U32` = keep `Br`, `0` = fold to `then`, `1` = fold to `else`.
    let mut br_fold = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_blocks) },
        alloc,
    );

    let mut stats = RuleStats { tagphi_promoted, ..RuleStats::default() };
    let mut rewrites_left = fuel.max_rewrites - tagphi_promoted;
    let mut slot_fuel = (fuel.max_rewrites as usize).saturating_mul(16);
    let mut bumps = guard_vec(
        with alloc = alloc { Vec::from_elem(None::<(Value, i32)>, 0) },
        alloc,
    );
    let mut luts = [None; 8];
    let mut lut_count = 0;
    let mut slicecmp_count = 0;
    let lut_enabled = cpu && view.ops.contains(&Op::Switch.to_byte())
        && view.data_bytes.len() <= u32::MAX as usize - luts.len() * 256 * 16
        && view.data_relocs.len() <= u32::MAX as usize - luts.len() * 256
        && view.data_positions.len() <= u32::MAX as usize
        && view.datas.len().max(view.refs.len()) <= u32::MAX as usize - luts.len();
    let mut live_out = guard_vec(
        with alloc = alloc { Vec::from_elem(false, if lut_enabled { n_blocks } else { 0 }) },
        alloc,
    );
    if lut_enabled {
        for inst in 0..n_insts {
            let mut invalid = false;
            view.each_value(inst, |v| {
                let Some(&source) = block_of.get(v as usize) else { invalid = true; return };
                if block_of.get(inst) != Some(&source) {
                    if let Some(row) = live_out.get_mut(source as usize) { *row = true; }
                    else { invalid = true; }
                }
            });
            if invalid { return Err(RULE_BOUNDS); }
        }
    }
    for &b_u32 in &cfg.rpo {
        let range = view.block(Block(b_u32));
        let loop_params = if cfg.preds(b_u32).iter().any(|&p| cfg.dominates(b_u32, p)) {
            view.params(Block(b_u32))
        } else {
            range.start..range.start
        };
        with alloc = alloc { bumps.resize(loop_params.len(), None); }
        bumps.as_mut_slice().fill(None);
        for inst in range.start..range.end {
            let op = view.op(inst);
            let ty = view.ty(Value(u32::try_from(inst).map_err(|_| RULE_BOUNDS)?));
            let is_scalar_int = ty.is_scalar() && ty.is_int();

            // Check if a rewrite is available within fuel budget.
            let mut chosen = RewritePlan::Keep;
            let mut used_color = false;
            if rewrites_left > 0 && is_scalar_int && !matches!(op, Op::Param | Op::Iconst | Op::IconstWide) {
                let width = ty.bits(view.head.ptr_bits);
                let wmask = width_mask(width);
                let mut o = view.operands(inst);

                let env = EgraphRuleEnv::<P> {
                    view,
                    cfg,
                    facts,
                    colored: &colored,
                    rel_facts: rel_facts.as_slice(),
                    plans: &plans,
                    block: b_u32,
                    inst,
                    _plant: core::marker::PhantomData,
                };

                // Constant folding & tag-phi load promotion run before pattern rewrites.
                match op {
                    Op::Load if slot_fuel != 0 => {
                        if let Some(tag) = slot_tag_load(view, inst, slots.as_slice()) {
                            if let Some(value) = colored.slot_const_in_color::<P>(
                                cfg, b_u32, tag, width, &mut slot_fuel,
                            ) {
                                chosen = RewritePlan::ConstInt(value);
                                used_color = true;
                                stats.tagphi_promoted += 1;
                            }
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
                    | Op::Rotl
                    | Op::Rotr
                    | Op::Smax => {
                        let a = resolve_alias(o.value().0, &plans);
                        let b = resolve_alias(o.value().0, &plans);
                        let (ca_opt, ca_col) = env.resolve_const(a);
                        let (cb_opt, cb_col) = env.resolve_const(b);
                        if let (Some((va, _)), Some((vb, _))) = (ca_opt, cb_opt) {
                            if let Ok(folded) = binary(op, va, vb, width) {
                                chosen = RewritePlan::ConstInt(folded);
                                used_color = ca_col || cb_col;
                            }
                        }
                    }
                    Op::Neg | Op::Not => {
                        let a = resolve_alias(o.value().0, &plans);
                        let (ca, col) = env.resolve_const(a);
                        if let Some(value) = ca.and_then(|(va, _)| arith::unary(op, va, width)) {
                            chosen = RewritePlan::ConstInt(value);
                            used_color = col;
                        }
                    }
                    Op::Zext | Op::Sext | Op::Trunc => {
                        let a = resolve_alias(o.value().0, &plans);
                        let (ca_opt, ca_col) = env.resolve_const(a);
                        if let Some((va, src_w)) = ca_opt {
                            if let Some(value) = arith::convert(op, va, src_w, width) {
                                chosen = RewritePlan::ConstInt(value);
                                used_color = ca_col;
                            }
                        } else if op == Op::Trunc
                            && matches!(view.op(a as usize), Op::Zext | Op::Sext)
                        {
                            let mut ao = view.operands(a as usize);
                            let inner = resolve_alias(ao.value().0, &plans);
                            if view.ty(Value(inner)) == ty {
                                chosen = RewritePlan::Alias(inner);
                            }
                        }
                    }
                    Op::Icmp => {
                        let cond = o.int_cond();
                        let a = resolve_alias(o.value().0, &plans);
                        let b = resolve_alias(o.value().0, &plans);
                        let a_ty = view.ty(Value(a));
                        if a_ty.is_scalar() && a_ty.is_int() {
                            let cmp_w = a_ty.bits(view.head.ptr_bits);
                            let (ca_opt, ca_col) = env.resolve_const(a);
                            let (cb_opt, cb_col) = env.resolve_const(b);
                            if let (Some((va, _)), Some((vb, _))) = (ca_opt, cb_opt) {
                                chosen = RewritePlan::ConstInt(u128::from(eval_icmp(
                                    cond, va, vb, cmp_w,
                                )));
                                used_color = ca_col || cb_col;
                            }
                        }
                    }
                    other_egraph_ops!() | Op::Select | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store
                     | Op::Asm | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
                     | Op::Return | Op::AsmBr => {}
                }

                // Unified Lean-4-verified rewrite table (30 rules from `BlazeSemantics.RewriteVerify.verifiedRules`).
                if chosen == RewritePlan::Keep {
                    if let Some(hit) =
                        verified_rules::apply_verified_rules(view, inst, &env)
                    {
                        chosen = match hit.action {
                            verified_rules::VerifiedRewriteAction::Alias(v) => {
                                RewritePlan::Alias(v)
                            }
                            verified_rules::VerifiedRewriteAction::ConstInt(c) => {
                                RewritePlan::ConstInt(c)
                            }
                            verified_rules::VerifiedRewriteAction::BinaryWithConst {
                                op,
                                lhs,
                                rhs_const,
                            } => RewritePlan::BinaryWithConst { op, lhs, rhs_const },
                            verified_rules::VerifiedRewriteAction::Binary {
                                op,
                                lhs,
                                rhs,
                            } => RewritePlan::Binary { op, lhs, rhs },
                        };
                        used_color |= hit.used_color;
                        stats.verified_rules_applied =
                            stats.verified_rules_applied.saturating_add(1);
                    }
                }

                // Remaining non-duplicate identities, known-bits masks, and Icmp prover.
                if chosen == RewritePlan::Keep {
                    let mut o = view.operands(inst);
                    match op {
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
                            let a = resolve_alias(o.value().0, &plans);
                            let b = resolve_alias(o.value().0, &plans);
                            let (ca_opt, ca_col) = env.resolve_const(a);
                            let (cb_opt, cb_col) = env.resolve_const(b);
                            let ca = ca_opt.map(|(c, _)| c);
                            let cb = cb_opt.map(|(c, _)| c);

                            let (lhs, rhs, rconst, rconst_col) =
                                if is_commutative(op) && ca.is_some() && cb.is_none() {
                                    (b, a, ca, ca_col)
                                } else {
                                    (a, b, cb, cb_col)
                                };

                            // Identities outside the 30-rule Lean table + known-bits mask elim.
                            match (op, rconst) {
                                (Op::Or | Op::Shl | Op::Lshr | Op::Ashr, Some(0)) => {
                                    chosen = RewritePlan::Alias(lhs);
                                    used_color = rconst_col;
                                }
                                (Op::Udiv, Some(1)) => {
                                    chosen = RewritePlan::Alias(lhs);
                                    used_color = rconst_col;
                                }
                                (Op::Urem, Some(1)) => {
                                    chosen = RewritePlan::ConstInt(0);
                                    used_color = rconst_col;
                                }
                                (Op::And, Some(c)) if c == wmask => {
                                    chosen = RewritePlan::Alias(lhs);
                                    used_color = rconst_col;
                                }
                                (Op::And, Some(m)) => {
                                    let global = facts.base_fact(lhs as usize).bits.zeros;
                                    let known = (global | m) & wmask == wmask;
                                    if known || (facts.known_bits(Block(b_u32), lhs as usize).zeros | m) & wmask == wmask {
                                        chosen = RewritePlan::Alias(lhs);
                                        used_color = rconst_col || !known;
                                    }
                                }
                                (Op::And, None)
                                | (Op::Or | Op::Shl | Op::Lshr | Op::Ashr, None | Some(1..))
                                | (Op::Udiv | Op::Urem, None | Some(0 | 2..))
                                | (other_egraph_ops!() | Op::Rotl | Op::Rotr | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Sdiv
                                    | Op::Srem | Op::Xor | Op::Not | Op::Umin | Op::Umax | Op::Smin | Op::Smax
                                    | Op::Icmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc | Op::SlotLive
                                    | Op::SlotDead | Op::Load | Op::Store | Op::Asm | Op::FrameAddress
                                    | Op::StackPointer | Op::Jump | Op::Br | Op::Switch | Op::Return | Op::AsmBr, _) => {}
                            }

                            if chosen == RewritePlan::Keep && matches!(op, Op::And | Op::Lshr | Op::Shl) {
                                if let Some(c) = rconst {
                                    // Scalar integer widths are powers of two.
                                    let shift = u32::try_from(c & u128::from(width - 1)).map_err(|_| RULE_BOUNDS)?;
                                    let want = if op == Op::And {
                                        c
                                    } else if op == Op::Lshr {
                                        wmask << shift
                                    } else {
                                        wmask >> shift
                                    };
                                    match demanded_value(view, facts, Value(lhs), want & wmask, 6) {
                                        None => chosen = RewritePlan::ConstInt(0),
                                        Some(v) if v.0 != lhs => {
                                            chosen = RewritePlan::BinaryWithConst { op, lhs: v.0, rhs_const: c };
                                        }
                                        Some(_) => {}
                                    }
                                    used_color |= rconst_col && chosen != RewritePlan::Keep;
                                }
                            }

                            // Min/max self-operand identities (not in the 30-rule Lean table).
                            if chosen == RewritePlan::Keep
                                && matches!(op, Op::Umin | Op::Umax | Op::Smin | Op::Smax)
                            {
                                let same_in_color = lhs != rhs
                                    && colored.vars_equal_in_color::<P>(cfg, b_u32, lhs, rhs);
                                if lhs == rhs || same_in_color {
                                    chosen = RewritePlan::Alias(lhs);
                                    if same_in_color {
                                        used_color = true;
                                    }
                                }
                            }
                        }
                        Op::Icmp => {
                            let cond = o.int_cond();
                            let a = resolve_alias(o.value().0, &plans);
                            let b = resolve_alias(o.value().0, &plans);
                            let a_ty = view.ty(Value(a));
                            if a_ty.is_scalar() && a_ty.is_int() {
                                let cmp_w = a_ty.bits(view.head.ptr_bits);
                                if let Some((res, col_hit)) = prove_icmp_at::<P>(
                                    cfg,
                                    facts,
                                    &rel_facts,
                                    &colored,
                                    &mut rel_fuel,
                                    b_u32,
                                    inst,
                                    cond,
                                    a,
                                    b,
                                    cmp_w,
                                ) {
                                    chosen = RewritePlan::ConstInt(u128::from(res));
                                    used_color = col_hit;
                                }
                            }
                        }
                        other_egraph_ops!() | Op::Rotl | Op::Rotr | Op::Neg | Op::Not | Op::Select | Op::Zext | Op::Sext
                         | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Asm
                         | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
                         | Op::Return | Op::AsmBr => {}
                    }
                }

                // Declarative zero-TCB verified DataRules (`crates/blaze-lir/src/simplify/rules/rules.blzrules`).
                if chosen == RewritePlan::Keep {
                    if let Some(hit) = rule_data::match_first_rule(
                        &rule_data::SHIPPED_RULES,
                        view,
                        inst,
                        &env,
                    ) {
                        chosen = match hit.outcome {
                            rule_data::DataRuleMatch::Alias(v) => RewritePlan::Alias(v),
                            rule_data::DataRuleMatch::ConstInt(c) => RewritePlan::ConstInt(c),
                            rule_data::DataRuleMatch::BinaryWithConst { op, lhs, rhs_const } => {
                                RewritePlan::BinaryWithConst { op, lhs, rhs_const }
                            }
                            rule_data::DataRuleMatch::Emit(rhs) => RewritePlan::DataRule(rhs),
                        };
                        used_color |= hit.used_color;
                    }
                }
            }

            if rewrites_left > 0 && chosen == RewritePlan::Keep {
                let mut o = view.operands(inst);
                match op {
                    Op::TargetIntrinsic if cpu => {
                        if let Some(plan) = powi_plan(view, inst, &plans) {
                            chosen = plan;
                        }
                    }
                    Op::PtrAdd if !loop_params.is_empty() => {
                        let ptr = o.value();
                        let step = o.value();
                        if loop_params.contains(&ptr.index()) {
                            if let Some((bits, width)) = const_int(&view, step.index()) {
                                if let Ok(delta) = i32::try_from(sign_extend(bits, width)) {
                                    if delta != 0 {
                                        *bumps.get_mut(ptr.index() - loop_params.start).ok_or(RULE_BOUNDS)? = Some((Value(u32::try_from(inst).map_err(|_| RULE_BOUNDS)?), delta));
                                    }
                                }
                            }
                        }
                    }
                    Op::Load | Op::Store if !loop_params.is_empty() => {
                        if op == Op::Store {
                            o.value();
                        }
                        let ptr = o.value();
                        let offset = o.offset();
                        if loop_params.contains(&ptr.index()) {
                            if let Some((base, delta)) = *bumps.get(ptr.index() - loop_params.start).ok_or(RULE_BOUNDS)? {
                                if let Some(offset) = offset.checked_sub(delta) {
                                    chosen = RewritePlan::RebasedMem { base, offset };
                                }
                            }
                        }
                    }
                    Op::Memcmp if cpu && slicecmp_count < 8 => {
                        let (a, b, len) = (o.value(), o.value(), o.value());
                        let constant_len = const_int(&view, len.index()).map(|(c, _)| c);
                        if !constant_len.is_some_and(|c| c <= 16) && !slicecmp_tail(view, a, b, len) {
                            let nonzero = facts.is_nonzero(Block(b_u32), len.index());
                            chosen = RewritePlan::SliceCmp { nonzero, constant_len };
                            slicecmp_count += 1;
                        }
                    }
                    Op::Switch if lut_enabled && lut_count < luts.len() => {
                        if let Some(lut) = dense_switch_lut(view, inst, live_out.as_slice()) {
                            *luts.get_mut(lut_count).ok_or(RULE_BOUNDS)? = Some(lut);
                            chosen = RewritePlan::SwitchLut(u8::try_from(lut_count).map_err(|_| RULE_BOUNDS)?);
                            lut_count += 1;
                        }
                    }
                    other_egraph_ops!() | Op::Rotl | Op::Rotr | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                     | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                     | Op::Ashr | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Icmp | Op::Select
                     | Op::Zext | Op::Sext | Op::Trunc | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store
                     | Op::Asm | Op::FrameAddress | Op::StackPointer | Op::Jump | Op::Br | Op::Switch
                     | Op::Return | Op::AsmBr => {}
                }
            }

            if chosen != RewritePlan::Keep {
                *plans.get_mut(inst).ok_or(RULE_BOUNDS)? = chosen;
                rewrites_left = rewrites_left.saturating_sub(1);
                if !matches!(chosen, RewritePlan::RebasedMem { .. }) {
                    stats.egraph_rewrites_applied += 1;
                }
                if used_color {
                    stats.colored_branch_facts_used =
                        stats.colored_branch_facts_used.saturating_add(1);
                }
            }
        }

        // 4. Bounds-check elimination on block terminator `Op::Br`.
        let term = range.end - 1;
        if rewrites_left > 0 && view.op(term) == Op::Br {
            let mut o = view.operands(term);
            let cond_v = resolve_alias(o.value().0, &plans);
            let then_b = o.target().block.0;
            let else_b = o.target().block.0;

            let proven = match resolve_const(view, cond_v, &plans) {
                Some((cv, _)) => Some((cv != 0, false)),
                None => {
                    if let Some((cv, _)) = colored.const_in_color::<P>(cfg, b_u32, cond_v) {
                        Some((cv != 0, true))
                    } else if view.op(cond_v as usize) == Op::Icmp {
                        let mut co = view.operands(cond_v as usize);
                        let cond = co.int_cond();
                        let a = resolve_alias(co.value().0, &plans);
                        let b = resolve_alias(co.value().0, &plans);
                        let a_ty = view.ty(Value(a));
                        if a_ty.is_scalar() && a_ty.is_int() {
                            prove_icmp_at::<P>(
                                cfg,
                                facts,
                                &rel_facts,
                                &colored,
                                &mut rel_fuel,
                                b_u32,
                                term,
                                cond,
                                a,
                                b,
                                a_ty.bits(view.head.ptr_bits),
                            )
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
            };

            if let Some((dir, col_hit)) = proven {
                let live_idx = if dir { 0u32 } else { 1u32 };
                *br_fold.get_mut(b_u32 as usize).ok_or(RULE_BOUNDS)? = live_idx;
                rewrites_left = rewrites_left.saturating_sub(1);
                if col_hit {
                    stats.colored_branch_facts_used =
                        stats.colored_branch_facts_used.saturating_add(1);
                }
                // Equal targets keep the same successor, even when it traps.
                if then_b != else_b {
                    stats.bce_checks_eliminated = stats.bce_checks_eliminated.saturating_add(1);
                }
            }
        }
    }

    // 5. Recompute reachable blocks after BCE branch folding so dead trap blocks are pruned.
    let mut reachable = guard_vec(with alloc = alloc { Vec::from_elem(false, n_blocks) }, alloc);
    let mut work = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks.min(MAX_INITIAL_ROWS)) }, alloc);
    *reachable.get_mut(0).ok_or(RULE_BOUNDS)? = true;
    with alloc = alloc {
        work.push(0u32);
    }
    while let Some(b) = work.pop() {
        let term = view.terminator(Block(b));
        let fold = *br_fold.get(b as usize).ok_or(RULE_BOUNDS)?;
        if view.op(term) == Op::Br && fold != NONE_U32 {
            let mut o = view.operands(term);
            let _ = o.value();
            let t0 = o.target().block.0;
            let t1 = o.target().block.0;
            let chosen_target = if fold == 0 { t0 } else { t1 };
            if !*reachable.get(chosen_target as usize).ok_or(RULE_BOUNDS)? {
                *reachable.get_mut(chosen_target as usize).ok_or(RULE_BOUNDS)? = true;
                with alloc = alloc {
                    work.push(chosen_target);
                }
            }
        } else {
            for &succ in cfg.succs(b) {
                if !*reachable.get(succ as usize).ok_or(RULE_BOUNDS)? {
                    *reachable.get_mut(succ as usize).ok_or(RULE_BOUNDS)? = true;
                    with alloc = alloc {
                        work.push(succ);
                    }
                }
            }
        }
    }

    // 5b. Treewidth / Statewalk DP Exact DAG + Effect Extraction on reachable blocks.
    let mut used_outside_block =
        guard_vec(with alloc = alloc { Vec::from_elem(false, n_insts) }, alloc);
    for &b_u32 in &cfg.rpo {
        if !*reachable.get(b_u32 as usize).ok_or(RULE_BOUNDS)? {
            continue;
        }
        let range = view.block(Block(b_u32));
        for inst in range.start..range.end {
            let mut invalid = false;
            plans.get(inst).ok_or(RULE_BOUNDS)?.each_value(view, inst, |old_v| {
                let rv = resolve_alias(old_v, &plans);
                if block_of.get(rv as usize) != Some(&b_u32) {
                    if let Some(row) = used_outside_block.get_mut(rv as usize) { *row = true; }
                    else { invalid = true; }
                }
            });
            if invalid { return Err(RULE_BOUNDS); }
        }
    }

    let mut dp_plans_raw = with alloc = alloc { Vec::<Option<BlockDpPlan>>::with_capacity(n_blocks.min(MAX_INITIAL_ROWS)) };
    for _ in 0..n_blocks {
        with alloc = alloc {
            dp_plans_raw.push(None);
        }
    }
    let mut dp_plans = LinearGuard::new(dp_plans_raw, move |mut v| {
        for slot in v.as_mut_slice() {
            if let Some(p) = blaze_own::take_option(slot) {
                p.drop_with_alloc(alloc);
            }
        }
        v.drop_with(alloc);
    });
    let mut any_dp_rewrite = false;
    for &b_u32 in &cfg.rpo {
        if !*reachable.get(b_u32 as usize).ok_or(RULE_BOUNDS)? {
            continue;
        }
        let slot = dp_plans.get_mut(b_u32 as usize).ok_or(RULE_BOUNDS)?;
        if let Some(dp_plan) = build_and_extract_block_dp(
            view,
            b_u32,
            plans.as_slice(),
            used_outside_block.as_slice(),
            &mut stats,
            alloc,
        )? {
            if let Some(old) = blaze_own::replace_linear(slot, Some(dp_plan)) {
                old.drop_with_alloc(alloc);
            }
            any_dp_rewrite = true;
        }
    }

    if rewrites_left == fuel.max_rewrites - tagphi_promoted && !any_dp_rewrite {
        return Ok((None, stats));
    }

    // 6. Rebuild verified `Func` in layout order over reachable blocks with fixups.
    let mut writer = FuncWriter::from_tables(view, alloc);
    let mut block_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_blocks) },
        alloc,
    );
    let mut val_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_insts) },
        alloc,
    );
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity((n_insts / 4 + 8).min(MAX_INITIAL_ROWS)) }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks.saturating_add(8).min(MAX_INITIAL_ROWS)) }, alloc);

    for &b_u32 in &cfg.rpo {
        let b = b_u32 as usize;
        if !*reachable.get(b).ok_or(RULE_BOUNDS)? {
            continue;
        }
        let new_b = writer.begin_block(view.block_kind(Block(b_u32)));
        *block_map.get_mut(b).ok_or(RULE_BOUNDS)? = new_b.0;
        let continuation_kind = if view.block_kind(Block(b_u32)) == BlockKind::Cold {
            BlockKind::Cold
        } else {
            BlockKind::Normal
        };

        let range = view.block(Block(b_u32));
        let mut dp_emitted = [NONE_U32; MAX_BLOCK_CLASSES];

        for inst in range.start..range.end {
            // Handle folded `Br` -> unconditional `Jump`.
            if inst == range.end - 1 && view.op(inst) == Op::Br && *br_fold.get(b).ok_or(RULE_BOUNDS)? != NONE_U32 {
                let mut o = view.operands(inst);
                let _ = o.value();
                let t0 = o.target();
                let t1 = o.target();
                let chosen = if *br_fold.get(b).ok_or(RULE_BOUNDS)? == 0 { t0 } else { t1 };
                let target_old = chosen.block.0;
                let mut mapped_args = guard_vec(
                    with alloc = alloc { Vec::with_capacity(chosen.args.len().min(MAX_INITIAL_ROWS)) },
                    alloc,
                );
                let mut arg_old_ids = guard_vec(
                    with alloc = alloc { Vec::with_capacity(chosen.args.len().min(MAX_INITIAL_ROWS)) },
                    alloc,
                );
                for arg in chosen.args.iter() {
                    let ra = resolve_alias(arg.0, &plans);
                    let mapped = *val_map.get(ra as usize).ok_or(RULE_BOUNDS)?;
                    with alloc = alloc {
                        mapped_args.push(Value(mapped));
                        arg_old_ids.push(ra);
                    }
                }
                let mapped_blk = *block_map.get(target_old as usize).ok_or(RULE_BOUNDS)?;
                let extra_at = writer.jump(
                    Block(mapped_blk),
                    mapped_args.as_slice(),
                    *view.locs.get(inst).ok_or(RULE_BOUNDS)?,
                );
                if mapped_blk == NONE_U32 {
                    with alloc = alloc {
                        blk_fixups.push((FixupSite::Extra(extra_at), target_old));
                    }
                }
                for (k, &old_v) in arg_old_ids.as_slice().iter().enumerate() {
                    if *val_map.get(old_v as usize).ok_or(RULE_BOUNDS)? == NONE_U32 {
                        with alloc = alloc {
                            val_fixups.push((FixupSite::Extra(extra_at + 2 + k), old_v));
                        }
                    }
                }
                continue;
            }

            // If this instruction belongs to an extracted Treewidth DP component, emit lazily in
            // topological order (shared subexpressions emit once; unselected dead ops are skipped).
            if let Some(dp_plan) = dp_plans.get(b).ok_or(RULE_BOUNDS)?.as_ref() {
                let cid = *dp_plan.inst_to_class.get(inst - dp_plan.block_start_inst).ok_or(RULE_BOUNDS)?;
                if cid != NONE_U16 && *dp_plan.in_dp_component.get(cid as usize).ok_or(RULE_BOUNDS)? {
                    if *dp_plan.selected.get(cid as usize).ok_or(RULE_BOUNDS)? {
                        let new_v = emit_dp_class(
                            dp_plan,
                            cid,
                            &mut dp_emitted,
                            &mut writer,
                            val_map.as_slice(),
                            plans.as_slice(),
                            &mut val_fixups,
                            alloc,
                        )?;
                        *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = new_v;
                    }
                    continue;
                }
            }

            let ty = view.ty(Value(u32::try_from(inst).map_err(|_| RULE_BOUNDS)?));
            let loc = *view.locs.get(inst).ok_or(RULE_BOUNDS)?;
            // In RPO a dominating operand must already exist. These expansions
            // inspect its type immediately, before deferred fixups can run.
            let map_value = |v: Value| {
                let mapped = *val_map.get(resolve_alias(v.0, &plans) as usize).ok_or(RULE_BOUNDS)?;
                if mapped == NONE_U32 {
                    return Err(RuleError::Malformed {
                        pass: "rules",
                        detail: "missing dominating operand during expansion",
                    });
                }
                Ok(Value(mapped))
            };
            match *plans.get(inst).ok_or(RULE_BOUNDS)? {
                RewritePlan::Alias(target) => {
                    let rt = resolve_alias(target, &plans);
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = *val_map.get(rt as usize).ok_or(RULE_BOUNDS)?;
                }
                RewritePlan::ConstInt(c) => {
                    let v = writer.iconst(ty, c, loc)?;
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = v.0;
                }
                RewritePlan::Powi { base, exponent } => {
                    let x = map_value(base)?;
                    let one = if exponent > 0 {
                        x
                    } else if ty == Ty::F32 {
                        writer.push_raw(Op::Fconst, Flags::NONE, ty, 1f32.to_bits(), 0, loc)
                    } else {
                        let at = u32::try_from(writer.func.extra.len()).map_err(|_| RULE_BOUNDS)?;
                        writer.func.extra.push(0);
                        writer.func.extra.push(u32::try_from(1f64.to_bits() >> 32).map_err(|_| RULE_BOUNDS)?);
                        writer.push_raw(Op::FconstWide, Flags::NONE, ty, at, 0, loc)
                    };
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = expand_small_powi(exponent, x, one, |op, a, b| {
                        writer.binary(op, Flags::NONE, ty, a, b, loc)
                    }).0;
                }
                RewritePlan::BinaryWithConst { op, lhs, rhs_const } => {
                    let rl = resolve_alias(lhs, &plans);
                    let c_val = writer.iconst(ty, rhs_const, loc)?;
                    let lhs_mapped = *val_map.get(rl as usize).ok_or(RULE_BOUNDS)?;
                    let extra_pos = writer.func.extra.len();
                    let v = writer.binary(op, Flags::NONE, ty, Value(lhs_mapped), c_val, loc);
                    if lhs_mapped == NONE_U32 {
                        with alloc = alloc {
                            val_fixups.push((FixupSite::Extra(extra_pos), rl));
                        }
                    }
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = v.0;
                }
                RewritePlan::Binary { op, lhs, rhs } => {
                    let rl = resolve_alias(lhs, &plans);
                    let rr = resolve_alias(rhs, &plans);
                    let lhs_mapped = *val_map.get(rl as usize).ok_or(RULE_BOUNDS)?;
                    let rhs_mapped = *val_map.get(rr as usize).ok_or(RULE_BOUNDS)?;
                    let extra_pos = writer.func.extra.len();
                    let v = writer.binary(
                        op,
                        Flags::NONE,
                        ty,
                        Value(lhs_mapped),
                        Value(rhs_mapped),
                        loc,
                    );
                    if lhs_mapped == NONE_U32 {
                        with alloc = alloc {
                            val_fixups.push((FixupSite::Extra(extra_pos), rl));
                        }
                    }
                    if rhs_mapped == NONE_U32 {
                        with alloc = alloc {
                            val_fixups.push((FixupSite::Extra(extra_pos + 1), rr));
                        }
                    }
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = v.0;
                }
                RewritePlan::RebasedMem { base, offset } => {
                    let ptr = map_value(base)?;
                    let flags = view.flags(inst);
                    let attrs = *view.attrs.get(inst).ok_or(RULE_BOUNDS)?;
                    let v = if view.op(inst) == Op::Load {
                        writer.load(ty, flags, ptr, offset, attrs, loc)
                    } else {
                        let value = map_value(view.operands(inst).value())?;
                        writer.store(flags, value, ptr, offset, attrs, loc)
                    };
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = v.0;
                    stats.bump_rewrites += 1;
                    stats.egraph_rewrites_applied += 1;
                }
                RewritePlan::SliceCmp { nonzero, constant_len } => {
                    let mut o = view.operands(inst);
                    let (a, b, len) = (o.value(), o.value(), o.value());
                    let value = lower_slicecmp_fast_guards(
                        &mut writer, ptr_ty, map_value(a)?, map_value(b)?, map_value(len)?,
                        view.ty(len), constant_len, nonzero, continuation_kind, loc,
                    )?;
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = value.0;
                    stats.slicecmp_inlined += 1;
                }
                RewritePlan::SwitchLut(index) => {
                    let lut = luts.get(index as usize).copied().flatten()
                        .ok_or(RuleError::Malformed { pass: "rules", detail: "missing planned switch LUT" })?;
                    lower_dense_switch_luts(
                        view, ptr_ty, inst, lut, &mut writer,
                        map_value, block_map.as_slice(), &mut blk_fixups, continuation_kind,
                    )?;
                    stats.switch_lut_emitted += 1;
                }
                RewritePlan::DataRule(rhs) => {
                    let mut push_fixup = |site: FixupSite, old_v: u32| {
                        with alloc = alloc {
                            val_fixups.push((site, old_v));
                        }
                    };
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = rule_data::emit_matched_rhs(
                        rhs,
                        ty,
                        loc,
                        &mut writer,
                        val_map.as_slice(),
                        |v| resolve_alias(v, &plans),
                        &mut push_fixup,
                    )?;
                }
                RewritePlan::Keep => {
                    let v = writer.copy_inst_remapped(
                        view,
                        inst,
                        |old_v| {
                            let rv = resolve_alias(old_v, &plans);
                            val_map.get(rv as usize).copied().unwrap_or(NONE_U32)
                        },
                        |old_b| block_map.get(old_b as usize).copied().unwrap_or(NONE_U32),
                        |site, old_v| {
                            let rv = resolve_alias(old_v, &plans);
                            with alloc = alloc {
                                val_fixups.push((site, rv));
                            }
                        },
                        |site, old_b| {
                            with alloc = alloc {
                                blk_fixups.push((site, old_b));
                            }
                        },
                    );
                    *val_map.get_mut(inst).ok_or(RULE_BOUNDS)? = v.0;
                }
            }
        }
    }

    for &(site, old_v) in val_fixups.as_slice() {
        let mapped = *val_map.get(old_v as usize).ok_or(RULE_BOUNDS)?;
        if mapped == NONE_U32 {
            return Err(RuleError::Malformed {
                pass: "rules",
                detail: "unresolved forward value after rewrite",
            });
        }
        writer.patch(site, mapped)?;
    }
    for &(site, old_b) in blk_fixups.as_slice() {
        let mapped = *block_map.get(old_b as usize).ok_or(RULE_BOUNDS)?;
        if mapped == NONE_U32 {
            return Err(RuleError::Malformed {
                pass: "rules",
                detail: "unresolved forward block after rewrite",
            });
        }
        writer.patch(site, mapped)?;
    }

    let func = writer.finish_verified("rules")?;
    Ok((Some(func), stats))
}
