//! Copy and constant propagation with folding (docs/plan/design/backend-next.md, D100
//! point 1: the third pass of the linear simplify stage).
//!
//! Facts, each a true invariant of every run, found over the reached blocks until none is new
//! (each value gains at most one fact, so the passes are at most one more than the values):
//!
//! - a value STANDS FOR another: a block parameter whose every argument, on the edges from
//!   reached blocks, is one value or the parameter itself (the value dominates the block, so
//!   every use may read it); a `select` on a known condition, or with one value on both arms;
//! - a value is a KNOWN integer: `iconst` and `iconst_wide`; an integer operation without
//!   flags whose operands are known, folded by the evaluator's own arithmetic
//!   ([`crate::arith`]: `binary`, `unary`, `overflow`, `compare`, `convert`), so the constant is
//!   what the evaluator gives for every operation and width; a `project` of a known overflow
//!   pair; a `freeze` of a known integer; a block parameter whose every argument is one known
//!   integer.
//!
//! What is not folded, by rule: an operation that traps on its operands (division by zero,
//! `sdiv` of `MIN` by -1) stays, so its trap stays; an instruction with any flags stays (a
//! promise such as `nsw` or `exact` could make the folded value undefined, and the evaluator
//! models no flag); floats, vectors and pointers are not folded.
//!
//! The output ([`super::dce::rebuild`]): every use reads the value its value stands for; an
//! instruction with a known integer, not a parameter, is that `iconst` (or `iconst_wide`) in
//! place. Nothing is removed: what this leaves unused, [`super::dead`] removes.

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, LinearGuard, Vec};

use super::{
    SimplifyError,
    dce::{Edit, Incoming, NONE, filled, incoming, rebuild, reachable},
    value_info::{ValFact, ValueInfo, eval_icmp_facts, scalar_int_width, width_mask},
    set_at, to_idx, to_u32,
};
use crate::{
    Block, Flags, Func, IntCond, Op, Ty, View,
    arith::{
        binary, compare, convert, fold_float_binary, fold_float_cmp, fold_float_convert,
        fold_float_unary, iconst_value, mask, overflow, unary, wide_value,
    },
};

/// A planted wrong rewrite, for the pass's control test (rule 53); [`Plant::None`] in every
/// build. Read only under `cfg!(test)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// `sub` of two known integers folded as their sum.
    FoldSubAsAdd,
}

/// What is known of a value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Known {
    No,
    /// A scalar integer, its bits above its width zero.
    Int(u128),
    /// A scalar IEEE-754 float (`f32`/`f64`), held as its bit pattern in the low bits of `u128`.
    Float(u128),
    /// An overflow operation's `{T, i1}`.
    Pair(u128, bool),
    /// A function pointer produced by `Op::FuncAddr(r)` (or merged from identical `FuncAddr`s).
    FuncRef(u32),
}

/// A fact found for one instruction.
enum Fact {
    None,
    Stands(u32),
    Known(Known),
}

/// The function `view` with its copies and constants propagated and its integer operations
/// on constants folded, in `alloc`, verified.
pub fn propagate<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    propagate_planted(view, Plant::None, alloc)
}

/// [`propagate`] with `plant` (a test's control; ignored outside tests).
pub fn propagate_planted<A: Allocator + Copy>(view: View<'_>, plant: Plant, alloc: A) -> Result<Func<A>, SimplifyError> {
    let mut work = 0u64;
    propagate_inner(view, plant, alloc, &mut work)
}

#[cfg(test)]
pub(super) fn propagate_counted<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<(Func<A>, u64), SimplifyError> {
    let mut work = 0u64;
    let func = propagate_inner(view, Plant::None, alloc, &mut work)?;
    Ok((func, work))
}

fn propagate_inner<A: Allocator + Copy>(
    view: View<'_>,
    plant: Plant,
    alloc: A,
    work: &mut u64,
) -> Result<Func<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    if view.blocks() == 0 {
        return Err(SimplifyError::Refused { inst: 0, what: "a function with no blocks" });
    }
    let len = view.len();
    let invalid = || SimplifyError::Refused { inst: len, what: "invalid propagation table index or edge count" };
    u32::try_from(len).map_err(|_| invalid())?;
    core::alloc::Layout::array::<Alias>(len).map_err(|_| invalid())?;
    core::alloc::Layout::array::<Option<u128>>(len).map_err(|_| invalid())?;
    let mut jump = filled(len, NONE, &alloc);
    let reached = reachable(&view, &jump, &alloc);
    let into = incoming(&view, &reached, &jump, &alloc);

    // Single pass over reached blocks: build CSR def-use edges for values that can ever gain a
    // fact, initialize each eligible block parameter's meet, and seed the worklist.
    let mut param_index = filled(len, NONE, &alloc);
    let mut meets = Vec::new_in(alloc);
    let mut use_counts = filled(len.checked_add(1).ok_or_else(invalid)?, 0u32, &alloc);
    let mut raw_edges = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = wave_alloc { v.free() },
    );
    let mut call_indirects = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut queue = Queue::new(len, &alloc);
    let mut in_work = filled(len, false, &alloc);

    for b in (0..view.blocks()).filter(|&b| at(&reached, b, false)) {
        let block = Block(to_u32(b));
        let params = view.params(block);
        if at(&into.targets_only, b, false) {
            let edges = into.edges_into(b);
            for (k, param) in (params.start..params.end).enumerate() {
                *param_index.get_mut(param).ok_or_else(invalid)? = to_u32(meets.len());
                meets.push(ParamMeet {
                    block: to_u32(b),
                    matched: 0,
                    first: NONE,
                    distinct: false,
                    #[cfg(test)]
                    visits: 0,
                });
                let p = to_u32(param);
                for &args in edges {
                    let arg = *view.extra.get(to_idx(args).checked_add(k).ok_or_else(invalid)?).ok_or_else(invalid)?;
                    if arg != p {
                        let count = use_counts.get_mut(to_idx(arg).saturating_add(1)).ok_or_else(invalid)?;
                        *count = count.checked_add(1).ok_or_else(invalid)?;
                        with alloc = wave_alloc { raw_edges.push((arg, p)) };
                    }
                }
                queue.push(p, &mut in_work);
            }
        }
        for inst in params.end..view.block(block).end {
            if view.op(inst) == Op::CallIndirect {
                with alloc = wave_alloc { call_indirects.push(to_u32(inst)) };
                continue;
            }
            let Some((n, deps, seed)) = foldable_deps(&view, inst) else {
                continue;
            };
            let u = to_u32(inst);
            for &d in deps.iter().take(usize::from(n)) {
                let count = use_counts.get_mut(to_idx(d).saturating_add(1)).ok_or_else(invalid)?;
                *count = count.checked_add(1).ok_or_else(invalid)?;
                with alloc = wave_alloc { raw_edges.push((d, u)) };
            }
            if seed {
                queue.push(u, &mut in_work);
            }
        }
    }

    let mut total = 0u32;
    for count in use_counts.iter_mut() {
        total = total.checked_add(*count).ok_or_else(invalid)?;
        *count = total;
    }
    let use_start = use_counts;
    let mut fill = filled(len, 0u32, &alloc);
    core::alloc::Layout::array::<u32>(to_idx(total)).map_err(|_| invalid())?;
    let mut use_list = filled(to_idx(total), 0u32, &alloc);
    for &(def, user) in raw_edges.iter() {
        let d = to_idx(def);
        let cursor = fill.get_mut(d).ok_or_else(invalid)?;
        let slot = use_start.get(d).ok_or_else(invalid)?.checked_add(*cursor).ok_or_else(invalid)?;
        *use_list.get_mut(to_idx(slot)).ok_or_else(invalid)? = user;
        *cursor += 1;
    }

    let mut aliases: Vec<Alias, A> = Vec::with_capacity_in(len, alloc);
    for value in 0..len {
        let id = to_u32(value);
        let uses = *fill.get(value).ok_or_else(invalid)?;
        aliases.push(Alias { class: id, next: id, name: id, weight: 1 + u64::from(uses) });
    }
    let mut facts = Facts {
        view,
        rebound: if view.ops.contains(&Op::Suspend.to_byte()) { view.params(Block(0)) } else { 0..0 },
        plant: cfg!(test) && plant == Plant::FoldSubAsAdd,
        aliases,
        known: filled(len, Known::No, &alloc),
    };
    let mut users = Users {
        param_index, meets, use_start, use_list, queue, in_work,
        #[cfg(test)]
        wake_work: 0,
    };

    let mut any_stands = false;
    let mut any_folded = false;
    let mut any_jump = false;

    drain_worklist(&view, &into, &mut facts, &mut users, &mut any_stands, &mut any_folded);

    let cfg_alloc = alloc;
    let folded_value_info = with alloc = wave_alloc { fold_value_info_facts(
        &view,
        &reached,
        &mut facts,
        &mut users,
        &mut any_folded,
        &mut jump,
        &mut any_jump,
        cfg_alloc,
        work,
    ) };
    if folded_value_info {
        drain_worklist(&view, &into, &mut facts, &mut users, &mut any_stands, &mut any_folded);
    }

    #[cfg(test)]
    {
        *work += users.wake_work;
        for meet in users.meets.iter() {
            *work += meet.visits;
        }
    }
    collapse_const_terminators(&view, &reached, &facts, &mut jump, &mut any_jump);

    let mut devirt = filled(len, NONE, &alloc);
    let mut any_devirt = false;
    for &ci in call_indirects.iter() {
        let inst = to_idx(ci);
        let callee = view.operands(inst).value().0;
        if let Some(target_ref) = facts.func_ref(callee) {
            *devirt.get_mut(inst).ok_or_else(invalid)? = target_ref;
            any_devirt = true;
        }
    }

    if !any_stands && !any_folded && !any_devirt && !any_jump {
        crate::verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
        return Ok(view.to_func_in(alloc));
    }

    let mut stands = Vec::with_capacity_in(len, alloc);
    let mut constant = filled(len, None, &alloc);
    for value in 0..len {
        stands.push(facts.resolve(to_u32(value)));
        if view.op(value) != Op::Param {
            if let Known::Int(it) | Known::Float(it) = at(&facts.known, value, Known::No) {
                set_at(&mut constant, value, Some(it));
            }
        }
    }
    let edit = Edit {
        block_kept: filled(view.blocks(), true, &alloc),
        inst_kept: filled(len, true, &alloc),
        stands,
        constant,
        jump,
        devirt,
        merge_next: filled(view.blocks(), NONE, &alloc),
        fma_fuse: filled(len, None, &alloc),
        flags_and: filled(len, u8::MAX, &alloc),
    };
    rebuild(view, &edit, alloc)
}

/// Fixed-capacity FIFO ring buffer bounded by the value count (`in_work` guarantees at most
/// `len` entries are queued at once).
struct Queue<A: Allocator> {
    buf: Vec<u32, A>,
    head: usize,
    tail: usize,
    count: usize,
}

impl<A: Allocator + Copy> Queue<A> {
    fn new(len: usize, alloc: &A) -> Self {
        Self { buf: filled(len.max(1), 0u32, alloc), head: 0, tail: 0, count: 0 }
    }

    #[inline]
    fn push(&mut self, v: u32, in_work: &mut [bool]) {
        let Some(flag) = in_work.get_mut(to_idx(v)) else { return };
        if !*flag {
            let Some(slot) = self.buf.get_mut(self.tail) else { return };
            *flag = true;
            *slot = v;
            self.tail += 1;
            if self.tail == self.buf.len() {
                self.tail = 0;
            }
            self.count += 1;
        }
    }

    #[inline]
    fn pop(&mut self, in_work: &mut [bool]) -> Option<u32> {
        if self.count == 0 {
            return None;
        }
        let v = *self.buf.get(self.head)?;
        self.head += 1;
        if self.head == self.buf.len() {
            self.head = 0;
        }
        self.count -= 1;
        *in_work.get_mut(to_idx(v))? = false;
        Some(v)
    }
}

#[inline]
fn dedup3(c: u32, a: u32, b: u32) -> (u8, [u32; 3]) {
    if a == c && b == c {
        (1, [c, 0, 0])
    } else if a == c {
        (2, [c, b, 0])
    } else if b == c || b == a {
        (2, [c, a, 0])
    } else {
        (3, [c, a, b])
    }
}

// Keep non-candidates exhaustive and shared by dependency discovery and folding.
macro_rules! opaque_ops {
    () => {(
        Op::Param | Op::Vconst | Op::Null | Op::Uninit | Op::Frem | Op::Sqrt | Op::Floor | Op::Ceil
        | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Expose
        | Op::FromExposed | Op::PtrWithAddr | Op::TlsAddr | Op::AtomicLoad | Op::AtomicStore
        | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::ReduceFmin | Op::ReduceFmax
        | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::CallIndirect
        | Op::TargetIntrinsic | Op::Asm | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
        | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCallIndirect | Op::AsmBr
        | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery
        | Op::DynAlloca | Op::StackSave | Op::StackRestore | Op::ReduceAdd | Op::ReduceMul
        | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax
        | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::Jump
        | Op::Br | Op::Switch | Op::Assume | Op::SlotAddr | Op::SlotLive | Op::SlotDead
        | Op::PtrAdd | Op::Load | Op::Store | Op::Splat | Op::Insert | Op::Extract | Op::Shuffle
        | Op::Swizzle | Op::Bitmask | Op::Call | Op::Return | Op::Trap | Op::Unreachable
        | Op::TailCall | Op::DataAddr | Op::PtrAddr | Op::Memcmp | Op::Memcpy | Op::Memmove | Op::Memset
    )};
}

macro_rules! int_results {
    () => {(
        Op::Iconst | Op::IconstWide | Op::Add | Op::Sub | Op::Mul | Op::Udiv | Op::Sdiv
        | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr
        | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat
        | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::Neg | Op::Not | Op::Clz
        | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Project | Op::Icmp | Op::Fcmp
        | Op::Zext | Op::Sext | Op::Trunc | Op::FptoUi | Op::FptoSi
    )};
}

macro_rules! float_results {
    () => {(
        Op::Fconst | Op::FconstWide | Op::Fneg | Op::Fabs | Op::Fadd | Op::Fsub | Op::Fmul
        | Op::Fdiv | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign
        | Op::UitoFp | Op::SitoFp | Op::Fpext | Op::Fptrunc
    )};
}

macro_rules! other_results {
    () => {(
        Op::FuncAddr | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
        | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
    )};
}

/// Value operands `Facts::inst(inst)` reads, if `inst` can ever gain a fact:
/// `(count, deps, seed_initially)`.
#[inline]
fn foldable_deps(view: &View<'_>, inst: usize) -> Option<(u8, [u32; 3], bool)> {
    if view.flags(inst) != Flags::NONE {
        return None;
    }
    let op = view.op(inst);
    let ty = Ty(at(view.tys, inst, 0));
    if !(ty.is_scalar() && ty.is_int()) {
        if ty.is_scalar() && ty.is_float() {
            return match op {
                Op::Fconst | Op::FconstWide => Some((0, [0, 0, 0], true)),
                Op::Fneg
                | Op::Fabs
                | Op::UitoFp
                | Op::SitoFp
                | Op::Fpext
                | Op::Fptrunc
                | Op::Bitcast
                | Op::Freeze => {
                    let mut o = view.operands(inst);
                    Some((1, [o.value().0, 0, 0], false))
                }
                Op::Fadd
                | Op::Fsub
                | Op::Fmul
                | Op::Fdiv
                | Op::FminNum
                | Op::FmaxNum
                | Op::Fminimum
                | Op::Fmaximum
                | Op::Fcopysign => {
                    let mut o = view.operands(inst);
                    let (a, b) = (o.value().0, o.value().0);
                    let (n, deps) = if a == b { (1, [a, 0, 0]) } else { (2, [a, b, 0]) };
                    Some((n, deps, false))
                }
                Op::Select => {
                    let mut o = view.operands(inst);
                    let (c, a, b) = (o.value().0, o.value().0, o.value().0);
                    let (n, deps) = dedup3(c, a, b);
                    Some((n, deps, a == b))
                }
                opaque_ops!() | int_results!() | other_results!() => None,
            };
        }
        return match op {
            Op::FuncAddr => Some((0, [0, 0, 0], true)),
            Op::Freeze if ty == Ty::PTR => {
                let mut o = view.operands(inst);
                Some((1, [o.value().0, 0, 0], false))
            }
            Op::UaddOverflow
            | Op::SaddOverflow
            | Op::UsubOverflow
            | Op::SsubOverflow
            | Op::UmulOverflow
            | Op::SmulOverflow => {
                let mut o = view.operands(inst);
                let (a, b) = (o.value().0, o.value().0);
                let (n, deps) = if a == b { (1, [a, 0, 0]) } else { (2, [a, b, 0]) };
                Some((n, deps, false))
            }
            Op::Select => {
                let mut o = view.operands(inst);
                let (c, a, b) = (o.value().0, o.value().0, o.value().0);
                let (n, deps) = dedup3(c, a, b);
                Some((n, deps, a == b))
            }
            opaque_ops!() | int_results!() | float_results!() | Op::Freeze | Op::Bitcast => None,
        };
    }
    match op {
        Op::Iconst | Op::IconstWide => Some((0, [0, 0, 0], true)),
        Op::Sub | Op::And | Op::Or | Op::Xor => {
            let mut o = view.operands(inst);
            let (a, b) = (o.value().0, o.value().0);
            let (n, deps) = if a == b { (1, [a, 0, 0]) } else { (2, [a, b, 0]) };
            Some((n, deps, a == b))
        }
        Op::Add | Op::Mul | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem
        | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr
        | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat
        | Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
            let mut o = view.operands(inst);
            let (a, b) = (o.value().0, o.value().0);
            let (n, deps) = if a == b { (1, [a, 0, 0]) } else { (2, [a, b, 0]) };
            Some((n, deps, false))
        }
        Op::Icmp => {
            let mut o = view.operands(inst);
            o.int_cond();
            let (a, b) = (o.value().0, o.value().0);
            let (n, deps) = if a == b { (1, [a, 0, 0]) } else { (2, [a, b, 0]) };
            Some((n, deps, false))
        }
        Op::Fcmp => {
            let mut o = view.operands(inst);
            o.float_cond();
            let (a, b) = (o.value().0, o.value().0);
            let (n, deps) = if a == b { (1, [a, 0, 0]) } else { (2, [a, b, 0]) };
            Some((n, deps, false))
        }
        Op::Neg
        | Op::Not
        | Op::Clz
        | Op::Ctz
        | Op::Popcnt
        | Op::Bswap
        | Op::Bitrev
        | Op::Project
        | Op::Zext
        | Op::Sext
        | Op::Trunc
        | Op::FptoUi
        | Op::FptoSi
        | Op::Bitcast
        | Op::Freeze => {
            let mut o = view.operands(inst);
            Some((1, [o.value().0, 0, 0], false))
        }
        Op::Select => {
            let mut o = view.operands(inst);
            let (c, a, b) = (o.value().0, o.value().0, o.value().0);
            let (n, deps) = dedup3(c, a, b);
            Some((n, deps, a == b))
        }
        opaque_ops!() | float_results!() | other_results!() => None,
    }
}

/// Undecided members form a ring. Only the physical class head owns the weight
/// and the SSA name safe to substitute (which need not be the head itself).
struct Alias {
    class: u32,
    next: u32,
    name: u32,
    weight: u64,
}

/// The facts found so far.
struct Facts<'v, A: Allocator> {
    view: View<'v>,
    /// Poll arguments are supplied anew on resume, unlike saved SSA values.
    rebound: core::ops::Range<usize>,
    /// `Plant::FoldSubAsAdd`, in a test.
    plant: bool,
    aliases: Vec<Alias, A>,
    known: Vec<Known, A>,
}

impl<A: Allocator> Facts<'_, A> {
    fn decided(&self, value: usize) -> bool {
        self.resolve(to_u32(value)) != to_u32(value) || at(&self.known, value, Known::No) != Known::No
    }

    /// Eager compression during the smaller ring's wake keeps every lookup O(1).
    fn resolve(&self, value: u32) -> u32 {
        self.aliases.get(to_idx(value))
            .and_then(|a| self.aliases.get(to_idx(a.class)))
            .map_or(value, |a| a.name)
    }

    /// The known integer `value` reads, when its type is a scalar integer.
    fn int(&self, value: u32) -> Option<(u128, u32)> {
        let ty = Ty(at(self.view.tys, to_idx(value), 0));
        if !ty.is_scalar() || !ty.is_int() {
            return None;
        }
        match at(&self.known, to_idx(self.resolve(value)), Known::No) {
            Known::Int(it) => Some((it, ty.bits(self.view.head.ptr_bits))),
            Known::No | Known::Float(..) | Known::Pair(..) | Known::FuncRef(..) => None,
        }
    }

    /// The known IEEE-754 float bits `value` reads, when its type is a scalar float.
    fn float(&self, value: u32) -> Option<(u128, Ty)> {
        let ty = Ty(at(self.view.tys, to_idx(value), 0));
        if !ty.is_scalar() || !ty.is_float() {
            return None;
        }
        match at(&self.known, to_idx(self.resolve(value)), Known::No) {
            Known::Float(bits) => Some((bits, ty)),
            Known::No | Known::Int(..) | Known::Pair(..) | Known::FuncRef(..) => None,
        }
    }

    /// The known `RefId` (of `RefKind::Func`) `value` resolves to, when `value` is a pointer
    /// originating from `Op::FuncAddr`.
    fn func_ref(&self, value: u32) -> Option<u32> {
        let ty = Ty(at(self.view.tys, to_idx(value), 0));
        if ty != Ty::PTR {
            return None;
        }
        match at(&self.known, to_idx(self.resolve(value)), Known::No) {
            Known::FuncRef(r) => Some(r),
            Known::No | Known::Int(..) | Known::Float(..) | Known::Pair(..) => None,
        }
    }

    /// Alias classes only merge and constants never change. A matched prefix
    /// therefore stays matched, even if its representative becomes a self edge.
    /// Retry only the first conflicting argument on each wake.
    fn param(&self, param: usize, meet: &mut ParamMeet, into: &Incoming<A>) -> Fact {
        let block = to_idx(meet.block);
        let Some(&start) = self.view.block_starts.get(block) else { return Fact::None };
        let Some(k) = param.checked_sub(to_idx(start)) else { return Fact::None };
        let edges = into.edges_into(block);
        let ty = Ty(at(self.view.tys, param, 0));
        if meet.first != NONE {
            meet.first = self.resolve(meet.first);
            if meet.first == to_u32(param) {
                meet.first = NONE;
            }
        }
        for &args in edges.iter().skip(meet.matched) {
            #[cfg(test)]
            {
                meet.visits += 1;
            }
            let Some(&input) = self.view.extra.get(to_idx(args).saturating_add(k)) else { return Fact::None };
            let arg = self.resolve(input);
            if arg != to_u32(param) {
                if meet.first == NONE {
                    meet.first = arg;
                } else if meet.first != arg {
                    let constant = at(&self.known, to_idx(meet.first), Known::No);
                    let supported = match constant {
                        Known::Int(_) => ty.is_scalar() && ty.is_int(),
                        Known::Float(_) => ty.is_scalar() && ty.is_float(),
                        Known::FuncRef(_) => ty == Ty::PTR,
                        Known::No | Known::Pair(..) => false,
                    };
                    if !supported || at(&self.known, to_idx(arg), Known::No) != constant {
                        return Fact::None;
                    }
                    // Distinct definitions of the same immutable constant.
                    meet.distinct = true;
                }
            }
            meet.matched += 1;
        }
        if meet.first == NONE {
            Fact::None
        } else if meet.distinct {
            Fact::Known(at(&self.known, to_idx(meet.first), Known::No))
        } else {
            Fact::Stands(meet.first)
        }
    }

    /// Instruction `inst`, not a parameter.
    fn inst(&self, inst: usize) -> Fact {
        let view = self.view;
        if view.flags(inst) != Flags::NONE {
            return Fact::None;
        }
        let op = view.op(inst);
        let ty = Ty(at(view.tys, inst, 0));
        let Some(width) = (ty.is_scalar() && ty.is_int()).then(|| ty.bits(view.head.ptr_bits)) else {
            if ty.is_scalar() && ty.is_float() {
                let mut o = view.operands(inst);
                let ptr_bits = view.head.ptr_bits;
                return match op {
                    Op::Fconst => {
                        Fact::Known(Known::Float(u128::from(o.imm()) & mask(ty.bits(ptr_bits))))
                    }
                    Op::FconstWide => {
                        Fact::Known(Known::Float(wide_value(o.constant(), ty.bits(ptr_bits))))
                    }
                    Op::Fneg | Op::Fabs => self
                        .float(o.value().0)
                        .and_then(|(a, _)| fold_float_unary(op, ty, a))
                        .map_or(Fact::None, |r| Fact::Known(Known::Float(r))),
                    Op::Fadd
                    | Op::Fsub
                    | Op::Fmul
                    | Op::Fdiv
                    | Op::FminNum
                    | Op::FmaxNum
                    | Op::Fminimum
                    | Op::Fmaximum
                    | Op::Fcopysign => match (self.float(o.value().0), self.float(o.value().0)) {
                        (Some((a, _)), Some((b, _))) => fold_float_binary(op, ty, a, b)
                            .map_or(Fact::None, |r| Fact::Known(Known::Float(r))),
                        (None, None) | (None, Some(_)) | (Some(_), None) => Fact::None,
                    },
                    Op::UitoFp | Op::SitoFp => {
                        let src = o.value().0;
                        let from_ty = Ty(at(view.tys, to_idx(src), 0));
                        self.int(src)
                            .and_then(|(a, _)| fold_float_convert(op, from_ty, ty, ptr_bits, a))
                            .map_or(Fact::None, |r| Fact::Known(Known::Float(r)))
                    }
                    Op::Fpext | Op::Fptrunc => {
                        let src = o.value().0;
                        self.float(src)
                            .and_then(|(a, from_ty)| fold_float_convert(op, from_ty, ty, ptr_bits, a))
                            .map_or(Fact::None, |r| Fact::Known(Known::Float(r)))
                    }
                    Op::Bitcast => {
                        let src = o.value().0;
                        let from_ty = Ty(at(view.tys, to_idx(src), 0));
                        let src_bits = self
                            .int(src)
                            .map(|(v, _)| v)
                            .or_else(|| self.float(src).map(|(v, _)| v));
                        src_bits
                            .and_then(|a| fold_float_convert(op, from_ty, ty, ptr_bits, a))
                            .map_or(Fact::None, |r| Fact::Known(Known::Float(r)))
                    }
                    Op::Freeze => match self.float(o.value().0) {
                        Some((a, _)) => Fact::Known(Known::Float(a)),
                        None => Fact::None,
                    },
                    Op::Select => self.select(inst),
                    opaque_ops!() | int_results!() | other_results!() => Fact::None,
                };
            }
            return match op {
                Op::FuncAddr => view.data.get(inst).map_or(Fact::None, |&id| Fact::Known(Known::FuncRef(id))),
                Op::Freeze if ty == Ty::PTR => match self.func_ref(view.operands(inst).value().0) {
                    Some(r) => Fact::Known(Known::FuncRef(r)),
                    None => Fact::None,
                },
                Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow => {
                    let mut o = view.operands(inst);
                    match (self.int(o.value().0), self.int(o.value().0)) {
                        (Some((a, width)), Some((b, _))) => {
                            overflow(op, a, b, width).map_or(Fact::None, |(value, flag)| Fact::Known(Known::Pair(value, flag)))
                        }
                        (None, None) | (None, Some(_)) | (Some(_), None) => Fact::None,
                    }
                }
                Op::Select => self.select(inst),
                opaque_ops!() | int_results!() | float_results!() | Op::Freeze | Op::Bitcast => Fact::None,
            };
        };
        let mut o = view.operands(inst);
        match op {
            Op::Iconst => Fact::Known(Known::Int(iconst_value(o.imm(), width))),
            Op::IconstWide => Fact::Known(Known::Int(wide_value(o.constant(), width))),
            Op::Add | Op::Sub | Op::Mul | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And
            | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr
            | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat
            | Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
                let (ra, rb) = (self.resolve(o.value().0), self.resolve(o.value().0));
                let (ka, kb) = (self.int(ra), self.int(rb));
                if let (Some((a, _)), Some((b, _))) = (ka, kb) {
                    // Planted (test builds only): `sub` folded as `add`.
                    let op = match self.plant && op == Op::Sub {
                        true => Op::Add,
                        false => op,
                    };
                    return match binary(op, a, b, width) {
                        Ok(it) => Fact::Known(Known::Int(it)),
                        // A trap is the instruction's to keep.
                        Err(_) => Fact::None,
                    };
                }
                if self.plant && op == Op::Sub {
                    return Fact::None;
                }
                if view.op(to_idx(ra)) == Op::Uninit || view.op(to_idx(rb)) == Op::Uninit {
                    return Fact::None;
                }
                // Safe flag-preserving algebraic identities (flags == Flags::NONE checked above).
                let zero_a = matches!(ka, Some((0, _)));
                let zero_b = matches!(kb, Some((0, _)));
                if (zero_b && matches!(op, Op::Add | Op::Sub | Op::Or | Op::Xor))
                    || (op == Op::Mul && matches!(kb, Some((1, _))))
                    || (ra == rb && matches!(op, Op::And | Op::Or))
                {
                    Fact::Stands(ra)
                } else if (zero_a && matches!(op, Op::Add | Op::Or | Op::Xor))
                    || (op == Op::Mul && matches!(ka, Some((1, _))))
                {
                    Fact::Stands(rb)
                } else if ((zero_a || zero_b) && matches!(op, Op::Mul | Op::And))
                    || (ra == rb && matches!(op, Op::Sub | Op::Xor))
                {
                    Fact::Known(Known::Int(0))
                } else {
                    Fact::None
                }
            }
            Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => match self.int(o.value().0) {
                Some((a, _)) => unary(op, a, width).map_or(Fact::None, |v| Fact::Known(Known::Int(v))),
                None => Fact::None,
            },
            Op::Project => {
                let pair = self.resolve(o.value().0);
                match (at(&self.known, to_idx(pair), Known::No), o.imm()) {
                    (Known::Pair(value, _), 0) => Fact::Known(Known::Int(value)),
                    (Known::Pair(_, flag), 1) => Fact::Known(Known::Int(u128::from(flag))),
                    (Known::Pair(..), 2..) | (Known::No | Known::Int(_) | Known::Float(_) | Known::FuncRef(_), _) => Fact::None,
                }
            }
            Op::Icmp => {
                let cond = o.int_cond();
                match (self.int(o.value().0), self.int(o.value().0)) {
                    (Some((a, from)), Some((b, _))) => Fact::Known(Known::Int(u128::from(compare(cond, a, b, from)))),
                    (None, None) | (None, Some(_)) | (Some(_), None) => Fact::None,
                }
            }
            Op::Fcmp => {
                let cond = o.float_cond();
                match (self.float(o.value().0), self.float(o.value().0)) {
                    (Some((a, fty)), Some((b, _))) => fold_float_cmp(cond, fty, a, b)
                        .map_or(Fact::None, |holds| Fact::Known(Known::Int(u128::from(holds)))),
                    (None, None) | (None, Some(_)) | (Some(_), None) => Fact::None,
                }
            }
            Op::Select => self.select(inst),
            Op::Zext | Op::Sext | Op::Trunc => match self.int(o.value().0) {
                Some((a, from)) => convert(op, a, from, width).map_or(Fact::None, |v| Fact::Known(Known::Int(v))),
                None => Fact::None,
            },
            Op::FptoUi | Op::FptoSi => {
                let src = o.value().0;
                self.float(src)
                    .and_then(|(a, from_ty)| fold_float_convert(op, from_ty, ty, view.head.ptr_bits, a))
                    .map_or(Fact::None, |r| Fact::Known(Known::Int(r)))
            }
            Op::Bitcast => {
                let src = o.value().0;
                let from_ty = Ty(at(view.tys, to_idx(src), 0));
                let src_bits = self
                    .int(src)
                    .map(|(v, _)| v)
                    .or_else(|| self.float(src).map(|(v, _)| v));
                src_bits
                    .and_then(|a| fold_float_convert(op, from_ty, ty, view.head.ptr_bits, a))
                    .map_or(Fact::None, |r| Fact::Known(Known::Int(r)))
            }
            Op::Freeze => match self.int(o.value().0) {
                Some((a, _)) => Fact::Known(Known::Int(a)),
                None => Fact::None,
            },
            opaque_ops!() | float_results!() | other_results!() => Fact::None,
        }
    }

    /// A `select`: the arm a known condition picks, the one value of both arms, or the one
    /// known integer, float or function reference of both.
    fn select(&self, inst: usize) -> Fact {
        let mut o = self.view.operands(inst);
        let cond = o.value().0;
        let (a, b) = (self.resolve(o.value().0), self.resolve(o.value().0));
        if let Some((cond, _)) = self.int(cond) {
            return Fact::Stands(if cond != 0 { a } else { b });
        }
        if a == b {
            return Fact::Stands(a);
        }
        let ty = Ty(at(self.view.tys, inst, 0));
        if ty.is_scalar() && ty.is_int() {
            if let (Some((x, _)), Some((y, _))) = (self.int(a), self.int(b)) {
                if x == y {
                    return Fact::Known(Known::Int(x));
                }
            }
        } else if ty.is_scalar() && ty.is_float() {
            if let (Some((x, _)), Some((y, _))) = (self.float(a), self.float(b)) {
                if x == y {
                    return Fact::Known(Known::Float(x));
                }
            }
        } else if ty == Ty::PTR {
            if let (Some(rx), Some(ry)) = (self.func_ref(a), self.func_ref(b)) {
                if rx == ry {
                    return Fact::Known(Known::FuncRef(rx));
                }
            }
        }
        Fact::None
    }
}

// ---------------------------------------------------------------------------
// Worklist helpers and ValueInfo-backed constant folding
// ---------------------------------------------------------------------------

#[inline]
fn at<T: Copy>(slice: &[T], i: usize, default: T) -> T {
    slice.get(i).copied().unwrap_or(default)
}

struct ParamMeet {
    block: u32,
    matched: usize,
    first: u32,
    distinct: bool,
    #[cfg(test)]
    visits: u64,
}

struct Users<A: Allocator> {
    param_index: Vec<u32, A>,
    meets: Vec<ParamMeet, A>,
    use_start: Vec<u32, A>,
    use_list: Vec<u32, A>,
    queue: Queue<A>,
    in_work: Vec<bool, A>,
    #[cfg(test)]
    wake_work: u64,
}

impl<A: Allocator + Copy> Users<A> {
    /// Only equality can become newly true when two unknowns merge. Sub, And,
    /// Or, Xor, Select and parameter meets all read both sides of that equality.
    /// Uninit can only disable identities. Every other fold needs a known value.
    fn alias(&mut self, facts: &mut Facts<'_, A>, value: usize, other: u32) {
        let Some(from) = facts.aliases.get(value).map(|a| a.class) else { return };
        let Some(to) = facts.aliases.get(to_idx(other)).map(|a| a.class) else { return };
        if at(&facts.known, to_idx(other), Known::No) != Known::No {
            self.wake(facts, from, to);
            return;
        }
        let Some(left) = facts.aliases.get(to_idx(from)) else { return };
        let Some(right) = facts.aliases.get(to_idx(to)) else { return };
        let (small, large) = if left.weight <= right.weight {
            (from, to)
        } else {
            // A parameter also compares each input to itself. An input in
            // 'from' becomes a self edge, even if 'to' has no explicit uses.
            if at(&self.param_index, to_idx(other), NONE) != NONE {
                self.queue.push(other, &mut self.in_work);
            }
            (to, from)
        };
        let s = to_idx(small);
        let l = to_idx(large);
        let Some(large_alias) = facts.aliases.get_mut(l) else { return };
        large_alias.name = other;
        self.wake(facts, small, large);
        // Each visited member and use at least doubles its class weight.
        let Some(small_alias) = facts.aliases.get(s) else { return };
        let (weight, next) = (small_alias.weight, small_alias.next);
        let Some(large_alias) = facts.aliases.get_mut(l) else { return };
        large_alias.weight += weight;
        let old = core::mem::replace(&mut large_alias.next, next);
        if let Some(alias) = facts.aliases.get_mut(s) {
            alias.next = old;
        }
    }

    fn publish(&mut self, facts: &mut Facts<'_, A>, value: usize, known: Known) {
        let Some(class) = facts.aliases.get(value).map(|a| a.class) else { return };
        set_at(&mut facts.known, value, known);
        self.wake(facts, class, class);
    }

    /// A known destination retires the whole source ring after this final
    /// wake. Later copies point directly to it without revisiting old users.
    fn wake(&mut self, facts: &mut Facts<'_, A>, source: u32, dest: u32) {
        let Some(name) = facts.aliases.get(to_idx(dest)).map(|a| a.name) else { return };
        let retire = at(&facts.known, to_idx(name), Known::No) != Known::No;
        let mut member = source;
        loop {
            let i = to_idx(member);
            let Some(alias) = facts.aliases.get_mut(i) else { return };
            let next = alias.next;
            alias.class = dest;
            if retire {
                alias.next = member;
            }
            let Some(&lo) = self.use_start.get(i) else { return };
            let Some(&hi) = self.use_start.get(i + 1) else { return };
            let Some(users) = self.use_list.get(to_idx(lo)..to_idx(hi)) else { return };
            #[cfg(test)]
            {
                self.wake_work += 1 + u64::from(hi - lo);
            }
            for &user in users {
                if !facts.decided(to_idx(user)) {
                    self.queue.push(user, &mut self.in_work);
                }
            }
            if next == source {
                break;
            }
            member = next;
        }
    }
}

fn drain_worklist<A: Allocator + Copy>(
    view: &View<'_>,
    into: &Incoming<A>,
    facts: &mut Facts<'_, A>,
    users: &mut Users<A>,
    any_stands: &mut bool,
    any_folded: &mut bool,
) {
    while let Some(v_u32) = users.queue.pop(&mut users.in_work) {
        let v = to_idx(v_u32);
        if facts.decided(v) {
            continue;
        }
        let index = at(&users.param_index, v, NONE);
        let fact = if index != NONE {
            users.meets.get_mut(to_idx(index)).map_or(Fact::None, |meet| facts.param(v, meet, into))
        } else {
            facts.inst(v)
        };
        match fact {
            Fact::None => {}
            Fact::Stands(other) => {
                let name = facts.resolve(other);
                // Aliases apply to every use, including saved values read after
                // suspension. Reject rebound names before any dependent fold.
                // A select or edge reads Uninit once. Substituting it at
                // every use would let those reads choose different bits.
                if name != v_u32 && !facts.rebound.contains(&to_idx(name))
                    && view.op(to_idx(name)) != Op::Uninit
                {
                    users.alias(facts, v, name);
                    *any_stands = true;
                }
            }
            Fact::Known(known) => {
                users.publish(facts, v, known);
                if matches!(known, Known::Int(_) | Known::Float(_))
                    && !matches!(view.op(v), Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide)
                {
                    *any_folded = true;
                }
            }
        }
    }
}

/// Pure, side-effect-free, non-trapping scalar integer operations that [`ValueInfo`] may fold
/// to an exact constant when flagless. Excludes `Iconst`, `IconstWide`, `Param`, `Uninit`, and
/// potentially trapping ops (`Udiv`, `Sdiv`, `Urem`, `Srem`).
#[inline]
fn is_pure_scalar_int_foldable(op: Op) -> bool {
    matches!(
        op,
        Op::Trunc
            | Op::Zext
            | Op::Sext
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Not
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Select
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
            | Op::Clz
            | Op::Ctz
            | Op::Popcnt
            | Op::Bswap
            | Op::Bitrev
            | Op::Project
    )
}

/// Returns the exact constant proved by `f` for a scalar integer of bit width `width`,
/// rejecting contradictory/empty lattice states and out-of-width values.
#[inline]
fn exact_const_fact(f: ValFact, width: u32) -> Option<u128> {
    if width == 0 {
        return None;
    }
    let m = width_mask(width);
    if (f.bits.zeros & f.bits.ones) == 0
        && f.range.lo == f.range.hi
        && f.range.lo <= m
        && f.contains(f.range.lo)
    {
        Some(f.range.lo)
    } else {
        None
    }
}

/// Target ordinal for an `Op::Switch` or `Op::Br` terminator at `inst` when its
/// scrutinee/condition is proved equal to `value`.
fn terminator_target_for_const(view: &View<'_>, inst: usize, value: u128) -> Option<u32> {
    if view.op(inst) == Op::Br {
        return Some(if value != 0 { 0 } else { 1 });
    }
    if view.op(inst) != Op::Switch {
        return None;
    }
    let mut o = view.operands(inst);
    let scrutinee = o.value();
    let width = scalar_int_width(Ty(at(view.tys, to_idx(scrutinee.0), 0)), view.head.ptr_bits);
    if width == 0 {
        return None;
    }
    o.target();
    // A successful lookup sets jump[inst], so the final sweep skips these cases.
    let found = o.cases(scrutinee).position(|(words, _)| wide_value(words, width) == value);
    let chosen = match found {
        Some(case) => to_u32(case).checked_add(1)?,
        None => 0,
    };
    if chosen == NONE { None } else { Some(chosen) }
}

/// Collapses an `Op::Switch` or `Op::Br` terminator in `block` to an unconditional jump when
/// its scrutinee/condition is proved constant by `facts` or block-local `vi`.
fn try_collapse_terminator<A: Allocator>(
    view: &View<'_>,
    block: Block,
    inst: usize,
    facts: &Facts<'_, A>,
    vi: Option<&ValueInfo<'_>>,
    jump: &mut [u32],
    any_jump: &mut bool,
    work: &mut u64,
) {
    if at(jump, inst, NONE) != NONE {
        return;
    }
    let op = view.op(inst);
    if !matches!(op, Op::Switch | Op::Br) {
        return;
    }
    let raw = view.operands(inst).value().0;
    let resolved = facts.resolve(raw);
    let width = scalar_int_width(Ty(at(view.tys, to_idx(resolved), 0)), view.head.ptr_bits);
    if width == 0 {
        return;
    }
    let const_val = if let Some((c, _)) = facts.int(resolved) {
        Some(c)
    } else if let Some(vi) = vi {
        let m = width_mask(width);
        let raw_idx = to_idx(raw);
        let base = if vi.has_dom_analysis() { exact_const_fact(vi.base_fact(raw_idx), width) } else { None };
        if let Some(c) = base {
            Some(c)
        } else {
            let f = fact_at_vi(vi, block, raw_idx, work);
            let combined = if resolved != raw {
                f.refine(fact_at_vi(vi, block, to_idx(resolved), work), m)
            } else {
                f
            };
            exact_const_fact(combined, width)
        }
    } else {
        None
    };
    if let Some(chosen) = const_val.and_then(|c| terminator_target_for_const(view, inst, c)) {
        set_at(jump, inst, chosen);
        *any_jump = true;
    }
}

#[inline]
fn fact_at_vi(vi: &ValueInfo<'_>, block: Block, inst: usize, work: &mut u64) -> ValFact {
    #[cfg(test)]
    {
        vi.fact_at_counted(block, inst, work)
    }
    #[cfg(not(test))]
    {
        let _ = work;
        vi.fact_at(block, inst)
    }
}

/// Collapses any reached `Op::Switch` or `Op::Br` terminator whose scrutinee/condition is
/// proved constant in `facts` (including block parameters folded to a single constant).
fn collapse_const_terminators<A: Allocator>(
    view: &View<'_>,
    reached: &[bool],
    facts: &Facts<'_, A>,
    jump: &mut [u32],
    any_jump: &mut bool,
) {
    let mut work = 0u64;
    for b in (0..view.blocks()).filter(|&b| at(reached, b, false)) {
        let block = Block(to_u32(b));
        let term = view.terminator(block);
        try_collapse_terminator(view, block, term, facts, None, jump, any_jump, &mut work);
    }
}

/// Folds undecided flagless scalar-integer `Op::Icmp` and pure scalar-integer instructions
/// proved constant by the unified [`ValueInfo`] analysis (known bits, unsigned ranges, and
/// dominator-scoped branch / XOR-range refinements), waking users of any folded instruction,
/// and collapses `Op::Switch`/`Op::Br` terminators whose scrutinee/condition is proved
/// constant in its block.
///
/// Strictly `O(V + E + N)`: reads `vi.base_fact(inst)` directly in O(1) for instructions in
/// their own defining block, and only queries `vi.fact_at` on `Op::Icmp` operands when `facts`
/// carries a tighter constant/copy not yet reflected in `vi`.
fn fold_value_info_facts<A: Allocator + Copy>(
    view: &View<'_>,
    reached: &[bool],
    facts: &mut Facts<'_, A>,
    users: &mut Users<A>,
    any_folded: &mut bool,
    jump: &mut [u32],
    any_jump: &mut bool,
    alloc: A,
    work: &mut u64,
) -> bool using alloc: blaze_own::Alloc<'_>
{
    let mut has_candidate = false;
    'scan: for b in (0..view.blocks()).filter(|&b| at(reached, b, false)) {
        let block = Block(to_u32(b));
        let params = view.params(block);
        for inst in params.end..view.block(block).end {
            let op = view.op(inst);
            if op == Op::Icmp && view.flags(inst) == Flags::NONE && !facts.decided(inst) {
                let mut o = view.operands(inst);
                let _cond = o.int_cond();
                let lhs = o.value().0;
                if scalar_int_width(Ty(at(view.tys, to_idx(lhs), 0)), view.head.ptr_bits) > 0 {
                    has_candidate = true;
                    break 'scan;
                }
            } else if is_pure_scalar_int_foldable(op)
                && view.flags(inst) == Flags::NONE
                && !facts.decided(inst)
                && scalar_int_width(Ty(at(view.tys, inst, 0)), view.head.ptr_bits) > 0
            {
                has_candidate = true;
                break 'scan;
            } else if matches!(op, Op::Switch | Op::Br) {
                let scrutinee = view.operands(inst).value().0;
                let rs = facts.resolve(scrutinee);
                if facts.int(rs).is_none()
                    && scalar_int_width(Ty(at(view.tys, to_idx(rs), 0)), view.head.ptr_bits) > 0
                {
                    has_candidate = true;
                    break 'scan;
                }
            }
        }
    }
    if !has_candidate {
        return false;
    }

    BrandedAlloc::scope(alloc, |balloc| {
    let vi = LinearGuard::new(ValueInfo::analyze(*view, balloc), |v| v.free(balloc));
    #[cfg(test)]
    {
        *work = work.saturating_add(vi.analyze_work());
    }
    let has_dom = vi.has_dom_analysis();
    let mut changed = false;
    for b in (0..view.blocks()).filter(|&b| at(reached, b, false)) {
        let block = Block(to_u32(b));
        let params = view.params(block);
        for inst in params.end..view.block(block).end {
            *work += 1;
            let op = view.op(inst);
            if op == Op::Icmp {
                if view.flags(inst) != Flags::NONE || facts.decided(inst) {
                    continue;
                }
                // Fast O(1) path: `vi.base_fact(inst)` was already evaluated at `block`.
                let base = if has_dom { exact_const_fact(vi.base_fact(inst), 1) } else { None };
                if let Some(val) = base {
                    users.publish(facts, inst, Known::Int(val));
                    *any_folded = true;
                    changed = true;
                    continue;
                }
                let mut o = view.operands(inst);
                let cond = o.int_cond();
                let lhs = o.value().0;
                let rhs = o.value().0;
                let width = scalar_int_width(Ty(at(view.tys, to_idx(lhs), 0)), view.head.ptr_bits);
                if width == 0
                    || width != scalar_int_width(Ty(at(view.tys, to_idx(rhs), 0)), view.head.ptr_bits)
                {
                    continue;
                }
                let rl = facts.resolve(lhs);
                let rr = facts.resolve(rhs);
                let folded = if rl == rr && to_idx(rl) < view.len() && view.op(to_idx(rl)) != Op::Uninit {
                    Some(matches!(
                        cond,
                        IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge
                    ))
                } else {
                    let l_int = facts.int(rl);
                    let r_int = facts.int(rr);
                    if has_dom && l_int.is_none() && r_int.is_none() && rl == lhs && rr == rhs {
                        // Already evaluated at `block` inside `vi.base_fact(inst)`.
                        None
                    } else {
                        let m = width_mask(width);
                        let fl = if let Some((c, _)) = l_int {
                            ValFact::constant(c, m)
                        } else {
                            let f = fact_at_vi(&vi, block, to_idx(lhs), work);
                            if rl != lhs { f.refine(fact_at_vi(&vi, block, to_idx(rl), work), m) } else { f }
                        };
                        let fr = if let Some((c, _)) = r_int {
                            ValFact::constant(c, m)
                        } else {
                            let f = fact_at_vi(&vi, block, to_idx(rhs), work);
                            if rr != rhs { f.refine(fact_at_vi(&vi, block, to_idx(rr), work), m) } else { f }
                        };
                        eval_icmp_facts(cond, width, fl, fr)
                    }
                };
                if let Some(val) = folded {
                    users.publish(facts, inst, Known::Int(u128::from(val)));
                    *any_folded = true;
                    changed = true;
                }
            } else if is_pure_scalar_int_foldable(op) {
                if view.flags(inst) != Flags::NONE || facts.decided(inst) {
                    continue;
                }
                let width = scalar_int_width(Ty(at(view.tys, inst, 0)), view.head.ptr_bits);
                if width == 0 {
                    continue;
                }
                // `inst` is evaluated in its own defining block `block`, so `vi.base_fact(inst)`
                // already holds the exact block-refined fact in O(1).
                let f = if has_dom { vi.base_fact(inst) } else { fact_at_vi(&vi, block, inst, work) };
                if let Some(c) = exact_const_fact(f, width) {
                    users.publish(facts, inst, Known::Int(c));
                    *any_folded = true;
                    changed = true;
                }
            } else if matches!(op, Op::Switch | Op::Br) {
                try_collapse_terminator(view, block, inst, facts, Some(&*vi), jump, any_jump, work);
            }
        }
    }
    changed
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::propagate_counted;
    use crate::{
        Block, BlockKind, Flags, Func, IntCond, Op, Ty, Value,
        builder::{Builder, Full, Param, Variadic},
        func::Conv,
    };

    #[test]
    fn saved_identities_do_not_read_the_next_polls_arguments() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C, Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I32), Param::of(Ty::I1)],
            &[Param::of(Ty::I32), Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let resume = b.create_block(BlockKind::Normal);
        let cancel = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _state = b.param(Ty::PTR);
        let x = b.param(Ty::I32);
        let flag = b.param(Ty::I1);
        let zero = b.iconst(Ty::I32, 0);
        let sum = b.binary(Op::Add, Flags::NONE, x, zero);
        let selected = b.select(Flags::NONE, flag, x, x);
        b.suspend(0, resume, cancel, &[zero, zero]);
        b.begin(resume);
        b.ret(&[sum, selected]);
        b.begin(cancel);
        b.cancelled();
        let input = b.finish_checked().unwrap();
        let (out, _) = propagate_counted(input.view(), TestHeap).unwrap();
        let view = out.view();
        let results = view.operands(view.terminator(resume)).values();
        assert_eq!(results.get(0), sum);
        assert_eq!(results.get(1), selected);
    }

    #[test]
    fn staggered_constant_arguments_advance_one_prefix() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let zero = b.iconst(Ty::I32, 0);
        let mut args = [[zero]; 256];
        // Each negation publishes zero one worklist step later.
        for i in 1..args.len() {
            args[i][0] = b.unary(Op::Neg, Flags::NONE, args[i - 1][0]);
        }
        let mut cases: [(u128, (Block, &[Value])); 255] = [(0, (merge, &[])); 255];
        for (i, case) in cases.iter_mut().enumerate() {
            *case = (u128::try_from(i).unwrap(), (merge, &args[i + 1]));
        }
        // All edges participate in the meet before terminator folding.
        b.switch(zero, (merge, &args[0]), &cases);
        b.begin(merge);
        let p = b.param(Ty::I32);
        let doubled = b.binary(Op::Add, Flags::NONE, p, p);
        b.ret(&[doubled]);
        let input = b.finish_checked().unwrap();
        let (out, work) = propagate_counted(input.view(), TestHeap).unwrap();
        let view = out.view();
        let result = view.operands(view.terminator(merge)).values().get(0);
        assert_eq!(view.op(result.index()), Op::Iconst);
        assert_eq!(view.operands(result.index()).imm(), 0);
        assert!(work < 256 * 16, "repeated parameter prefix scans: {work}");
    }

    #[test]
    fn bottom_up_aliases_wake_dependent_when_constant_arrives() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let producer = b.create_block(BlockKind::Normal);
        let mut next = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.jump((producer, &[]));
        // Reverse layout seeds the leaf first. Each new parameter absorbs
        // the previous chain before the producer has supplied its fact.
        b.begin(next);
        let leaf = b.param(Ty::I32);
        let one = b.iconst(Ty::I32, 1);
        let sum = b.binary(Op::Add, Flags::NONE, leaf, one);
        b.ret(&[sum]);
        for _ in 1..512 {
            let block = b.create_block(BlockKind::Normal);
            b.begin(block);
            let x = b.param(Ty::I32);
            b.jump((next, &[x]));
            next = block;
        }
        b.begin(producer);
        let n = b.iconst(Ty::I32, 41);
        b.jump((next, &[n]));
        let input = b.finish_checked().unwrap();
        let (out, work) = propagate_counted(input.view(), TestHeap).unwrap();
        let view = out.view();
        let result = view.operands(view.terminator(Block(1))).values().get(0);
        assert_eq!(view.op(result.index()), Op::Iconst);
        assert_eq!(view.operands(result.index()).imm(), 42);
        assert!(work < 512 * 16, "repeated alias wakes: {work}");
    }

    #[test]
    fn merged_unknown_chains_fold_param_select_and_comparison() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C, Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::I32), Param::of(Ty::I1)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let y = b.param(Ty::I32);
        let flag = b.param(Ty::I1);
        let one = b.iconst(Ty::I32, 1);
        // The comparison runs after all initially seeded equal-arm selects.
        let delayed = b.icmp(IntCond::Eq, one, one);
        let mut right = b.select(Flags::NONE, delayed, x, y);
        let mut left = x;
        for _ in 0..128 {
            left = b.select(Flags::NONE, flag, left, left);
            right = b.select(Flags::NONE, flag, right, right);
        }
        let same = b.select(Flags::NONE, flag, left, right);
        b.br(Flags::NONE, flag, (merge, &[left]), (merge, &[right]));
        b.begin(merge);
        let joined = b.param(Ty::I32);
        let equal = b.icmp(IntCond::Eq, joined, same);
        let result = b.select(Flags::NONE, equal, joined, y);
        b.ret(&[result]);
        let input = b.finish_checked().unwrap();
        let (out, _) = propagate_counted(input.view(), TestHeap).unwrap();
        let view = out.view();
        assert_eq!(view.operands(view.terminator(merge)).values().get(0), x);
        assert_eq!(view.op(equal.index()), Op::Iconst);
        assert_eq!(view.operands(equal.index()).imm(), 1);
        let mut arms = view.operands(result.index());
        let _condition = arms.value();
        assert_eq!(arms.value(), x);
    }

    #[test]
    fn newly_self_referential_parameter_revisits_its_other_argument() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C, Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::I1)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let latch = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let flag = b.param(Ty::I1);
        b.jump((header, &[x]));
        b.begin(header);
        let p = b.param(Ty::I32);
        b.br(Flags::NONE, flag, (latch, &[]), (exit, &[]));
        b.begin(latch);
        let v = b.select(Flags::NONE, flag, p, p);
        // The backedge and this use outweigh p's single deduplicated use.
        // Waking only p's explicit users would miss the new self edge.
        let _extra = b.binary(Op::Add, Flags::NONE, v, v);
        b.jump((header, &[v]));
        b.begin(exit);
        b.ret(&[p]);
        let input = b.finish_checked().unwrap();
        let (out, _) = propagate_counted(input.view(), TestHeap).unwrap();
        let view = out.view();
        assert_eq!(view.operands(view.terminator(exit)).values().get(0), x);
    }

    #[test]
    fn parameter_meets_256_distinct_definitions_of_one_constant() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let key = b.param(Ty::I32);
        let mut args = [[key]; 256];
        for arg in &mut args {
            arg[0] = b.iconst(Ty::I32, 7);
        }
        let mut cases: [(u128, (Block, &[Value])); 255] = [(0, (merge, &[])); 255];
        for (i, case) in cases.iter_mut().enumerate() {
            *case = (u128::try_from(i).unwrap(), (merge, &args[i]));
        }
        b.switch(key, (merge, &args[255]), &cases);
        b.begin(merge);
        let p = b.param(Ty::I32);
        let doubled = b.binary(Op::Add, Flags::NONE, p, p);
        b.ret(&[doubled]);
        let input = b.finish_checked().unwrap();
        let (out, _) = propagate_counted(input.view(), TestHeap).unwrap();
        let view = out.view();
        let result = view.operands(view.terminator(merge)).values().get(0);
        assert_eq!(view.op(result.index()), Op::Iconst);
        assert_eq!(view.operands(result.index()).imm(), 14);
    }

    fn build_switch_prop_cfg(k: usize) -> Func<TestHeap> {
    let wave_allocator = blaze_own::Erased::new(TestHeap);
    let wave_alloc = wave_allocator.handle();
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let default_blk = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);
        let mut case_blks = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(k) },
            move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
        );
        for _ in 0..k {
            with alloc = wave_alloc { case_blks.push(b.create_block(BlockKind::Normal)) };
        }

        b.begin(entry);
        let scrut = b.param(Ty::I32);
        let c1 = b.iconst(Ty::I32, 1);
        let c2 = b.iconst(Ty::I32, 2);
        let mut cases = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(k) },
            move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
        );
        for (i, &cb) in case_blks.iter().enumerate() {
            with alloc = wave_alloc { cases.push((u128::try_from(i).unwrap_or(0), (cb, &[][..]))) };
        }
        b.switch(scrut, (default_blk, &[]), &cases);

        for (i, &cb) in case_blks.iter().enumerate() {
            b.begin(cb);
            let ci = b.iconst(Ty::I32, u128::try_from(i).unwrap_or(0));
            let eq = b.icmp(IntCond::Eq, scrut, ci);
            let picked = b.select(Flags::NONE, eq, c1, c2);
            b.jump((merge, &[picked]));
        }

        b.begin(default_blk);
        b.jump((merge, &[c2]));

        b.begin(merge);
        let res = b.param(Ty::I32);
        b.ret(&[res]);

        let Ok(func) = b.finish_checked() else {
            panic!("synthetic switch prop CFG failed verification");
        };
        func
    }

    fn build_diamond_prop_cfg(depth: usize) -> Func<TestHeap> {
    let wave_allocator = blaze_own::Erased::new(TestHeap);
    let wave_alloc = wave_allocator.handle();
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::I1)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let cold = b.create_block(BlockKind::Normal);
        let mut heads = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(depth + 1) },
            move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
        );
        let mut lefts = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(depth) },
            move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
        );
        let mut rights = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(depth) },
            move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
        );
        for _ in 0..=depth {
            with alloc = wave_alloc { heads.push(b.create_block(BlockKind::Normal)) };
        }
        for _ in 0..depth {
            with alloc = wave_alloc { lefts.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc { rights.push(b.create_block(BlockKind::Normal)) };
        }

        b.begin(entry);
        let x = b.param(Ty::I32);
        let flag = b.param(Ty::I1);
        let c100 = b.iconst(Ty::I32, 100);
        let c1 = b.iconst(Ty::I32, 1);
        let c0 = b.iconst(Ty::I32, 0);
        let guard = b.icmp(IntCond::Ult, x, c100);
        let Some(&h0) = heads.first() else {
            panic!("missing head 0");
        };
        b.br(Flags::NONE, guard, (h0, &[x]), (cold, &[]));

        for i in 0..depth {
            let Some(&hi) = heads.get(i) else { panic!("missing head") };
            let Some(&li) = lefts.get(i) else { panic!("missing left") };
            let Some(&ri) = rights.get(i) else { panic!("missing right") };
            let Some(&hnext) = heads.get(i + 1) else { panic!("missing next head") };
            b.begin(hi);
            let acc = b.param(Ty::I32);
            b.br(Flags::NONE, flag, (li, &[]), (ri, &[]));

            b.begin(li);
            let lv = b.binary(Op::Xor, Flags::NONE, acc, c1);
            b.jump((hnext, &[lv]));

            b.begin(ri);
            let rv = b.binary(Op::Or, Flags::NONE, acc, c1);
            b.jump((hnext, &[rv]));
        }

        let Some(&hlast) = heads.get(depth) else {
            panic!("missing last head");
        };
        b.begin(hlast);
        let _acc = b.param(Ty::I32);
        let still_lt = b.icmp(IntCond::Ult, x, c100);
        let out = b.select(Flags::NONE, still_lt, c1, c0);
        b.ret(&[out]);

        b.begin(cold);
        b.ret(&[c0]);

        let Ok(func) = b.finish_checked() else {
            panic!("synthetic diamond prop CFG failed verification");
        };
        func
    }

    #[test]
    fn propagate_linear_work_on_256_way_switch_and_deep_diamond_cfg() {
        // 64-way vs 256-way switch through full `propagate`.
        let sw64 = build_switch_prop_cfg(64);
        let Ok((_, work_sw64)) = propagate_counted(sw64.view(), TestHeap) else {
            panic!("propagate failed on 64-way switch");
        };
        let sw256 = build_switch_prop_cfg(256);
        let Ok((out_sw256, work_sw256)) = propagate_counted(sw256.view(), TestHeap) else {
            panic!("propagate failed on 256-way switch");
        };
        // All 256 case `scrut == i` comparisons must fold to constants!
        let mut sw_remaining_icmps = 0usize;
        let out_sw_v = out_sw256.view();
        for inst in 0..out_sw_v.len() {
            if out_sw_v.op(inst) == Op::Icmp {
                sw_remaining_icmps += 1;
            }
        }
        assert_eq!(sw_remaining_icmps, 0, "all 256 switch-case icmps should fold to constants");
        assert!(
            work_sw256 <= work_sw64.saturating_mul(6),
            "prop 256-way switch grew superlinearly: work_sw64={work_sw64}, work_sw256={work_sw256}"
        );
        let sw256_insts = u64::try_from(sw256.view().len()).unwrap_or(1);
        assert!(
            work_sw256 <= sw256_insts.saturating_mul(64),
            "prop 256-way switch exceeded linear budget: work_sw256={work_sw256}, insts={sw256_insts}"
        );

        // 64-deep vs 256-deep diamond CFG through full `propagate`.
        let d64 = build_diamond_prop_cfg(64);
        let Ok((_, work_d64)) = propagate_counted(d64.view(), TestHeap) else {
            panic!("propagate failed on 64-deep diamond");
        };
        let d256 = build_diamond_prop_cfg(256);
        let Ok((out_d256, work_d256)) = propagate_counted(d256.view(), TestHeap) else {
            panic!("propagate failed on 256-deep diamond");
        };
        // At depth 256+, `x < 100` folds to constant `1`, folding the final `select` to `c1`!
        let mut folded_icmps = 0usize;
        let out_v = out_d256.view();
        for inst in 0..out_v.len() {
            if out_v.op(inst) == Op::Icmp {
                folded_icmps += 1;
            }
        }
        // Only the entry guard `icmp` should remain; the depth-256 `still_lt` folded to `Iconst`!
        assert_eq!(folded_icmps, 1, "depth-256 guarded icmp should have folded to iconst");
        assert!(
            work_d256 <= work_d64.saturating_mul(6),
            "prop deep diamond grew superlinearly: work_d64={work_d64}, work_d256={work_d256}"
        );
        let d256_insts = u64::try_from(d256.view().len()).unwrap_or(1);
        assert!(
            work_d256 <= d256_insts.saturating_mul(64),
            "prop deep diamond exceeded linear budget: work_d256={work_d256}, insts={d256_insts}"
        );
    }
}
