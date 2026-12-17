//! Whole-Program Escape Analysis and Heap-to-Stack Promotion (`blaze_lir::escape`).
//!
//! Identifies fixed-size heap allocations (`Op::Call` classified as [`AllocRole::Alloc`]) whose
//! returned pointer and all derived `Op::PtrAdd` pointers never escape the function (never
//! returned, never stored as a value into memory, never passed to an escaping call or indirect
//! call, never cast to an integer, and never carried across loop iterations).
//!
//! Each non-escaping allocation of constant size `1..=4096` bytes and power-of-two alignment
//! `1..=64` bytes (default 8) is promoted to a fresh local [`SlotRec`] (`Op::SlotAddr`), and every
//! matching [`AllocRole::Dealloc`] call on that promoted base pointer is elided. Downstream
//! [`super::sroa::scalar_replace`], [`super::propagate`], and [`super::dead`] then fold the
//! promoted slot completely into SSA registers.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;

use blaze_own::{Alloc, DropWith, Erased, LinearGuard};

use super::{
    SimplifyError,
    dce::{Item, NONE, constant_of, copy_remapped_checked, each, for_each_use, scratch_owners},
    at_u16, at_u32, to_idx, to_u32,
};
use crate::{
    Block, Flags, Func, Op, Ty, View,
    func::{SlotKind, SlotRec},
    verify,
};

/// Classification of a direct-call target (`RefId`) for escape analysis and heap-to-stack
/// promotion.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AllocRole {
    /// Heap allocation returning a fresh non-aliasing pointer (`Ty::PTR`).
    Alloc {
        /// Argument index of the byte size.
        size_arg: usize,
        /// Optional argument index of the byte alignment (defaults to 8 when `None`).
        align_arg: Option<usize>,
    },
    /// Heap deallocation freeing the pointer at `ptr_arg`.
    Dealloc { ptr_arg: usize },
    /// Callee proven not to capture, escape, or return aliases of its pointer arguments.
    NonEscapingCall,
    /// Unknown or escaping callee: conservatively captures every pointer argument.
    EscapingCall,
}

/// Per-function intraprocedural escape summary for interprocedural call-graph propagation.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct EscapeSummary {
    /// Bit `k` (`0 <= k < 64`) is set iff entry parameter `k` escapes to memory, a return value,
    /// an escaping call, or an integer/address cast.
    pub param_escapes: u64,
    /// Whether every return of this function provably returns a fresh non-aliasing allocation.
    pub returns_fresh_alloc: bool,
}

/// Telemetry returned by [`promote_heap_to_stack`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct EscapeStats {
    pub allocations_analyzed: u32,
    pub promoted_to_stack: u32,
    pub deallocs_elided: u32,
}

/// Output of [`promote_heap_to_stack`].
#[derive(Debug)]
pub struct EscapeOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: EscapeStats,
}

const MAX_STACK_PROMOTE_SIZE: u128 = 4096;
const MAX_STACK_PROMOTE_ALIGN: u128 = 64;
const DEFAULT_ALIGN_LOG2: u8 = 3; // 8 bytes

#[inline]
fn u128_to_u32(x: u128) -> u32 {
    u32::try_from(x).unwrap_or(u32::MAX)
}

#[inline]
fn u32_to_u8(x: u32) -> u8 {
    u8::try_from(x).unwrap_or(0)
}

#[inline]
fn at_u64(slice: &[u64], i: usize) -> u64 {
    slice.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_u8(slice: &[u8], i: usize) -> u8 {
    slice.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_bool(slice: &[bool], i: usize) -> bool {
    slice.get(i).copied().unwrap_or(false)
}

#[inline]
fn at_origin(slice: &[Origin], i: usize) -> Origin {
    slice.get(i).copied().unwrap_or(Origin::None)
}

#[inline]
fn set_at<T>(slice: &mut [T], i: usize, val: T) {
    if let Some(slot) = slice.get_mut(i) {
        *slot = val;
    }
}

/// Summarizes which entry parameters of `view` escape (stored as a value into memory, returned,
/// passed to an unknown call, cast to integer/exposed, etc.) versus remaining strictly local /
/// read-only.
///
/// Without a callee classifier, no single-function `Op::Call` is assumed to return a fresh
/// allocation, so `returns_fresh_alloc` is conservatively `false`.
pub fn summarize_escape<A: Allocator + Copy>(view: View<'_>, alloc: A) -> EscapeSummary {
    let blocks = view.blocks();
    let len = view.len();
    if blocks == 0 || len == 0 {
        return EscapeSummary::default();
    }

    let allocator = Erased::new(alloc);
    let sources = escape_sources(view, allocator.handle());
    EscapeSummary { param_escapes: sources.local | sources.calls, returns_fresh_alloc: false }
}

/// Direct calls can be refined by LTO. Keep their contribution separate even when the
/// same parameter also escapes locally, and retain the provenance needed to filter arguments.
pub(crate) struct EscapeSources<'a> {
    pub(crate) taint: crate::GuardedVec<'a, u64>,
    pub(crate) local: u64,
    pub(crate) calls: u64,
}

/// Index each provenance edge once. Only a changed value wakes its dependents.
/// Each taint bit can arrive once and an origin can only lose base precision or become mixed.
fn propagate<T: Copy + Eq>(
    view: &View<'_>,
    state: &mut [T],
    empty: T,
    wave_alloc: blaze_own::Alloc<'_>,
    mut join: impl FnMut(T, T, usize) -> T,
) -> Option<()> {
    let mut heads = super::scratch_filled(view.len(), usize::MAX, wave_alloc);
    let mut links = super::scratch_vec(0, wave_alloc);
    let mut complete = true;
    let mut link = |src: u32, dst: usize| {
        let Some(head) = heads.get_mut(to_idx(src)) else {
            complete = false;
            return;
        };
        links.push((dst, *head));
        *head = links.len() - 1;
    };
    for inst in 0..view.len() {
        let op = view.op(inst);
        let data = at_u32(view.data, inst);
        let at = to_idx(data);
        match op {
            Op::PtrAdd | Op::PtrWithAddr | Op::Extract | Op::Swizzle => link(at_u32(view.extra, at), inst),
            Op::Freeze | Op::Bitcast | Op::AddrSpaceCast | Op::Splat => link(data, inst),
            Op::Select | Op::Insert | Op::Shuffle => {
                let first = at + usize::from(op == Op::Select);
                link(at_u32(view.extra, first), inst);
                link(at_u32(view.extra, first + 1), inst);
            }
            // Inactive lanes retain the passthrough pointers.
            Op::MaskedLoad | Op::Gather => link(at_u32(view.extra, at + 2), inst),
            Op::Jump | Op::Br | Op::Switch => each(view, inst, |item| {
                if let Item::Edge(edge) = item {
                    if let Some((start, count)) = edge.args {
                        let first = view.block(Block(edge.block)).start;
                        for k in 0..count {
                            link(at_u32(view.extra, start + k), first + k);
                        }
                    }
                }
            }),
            Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
            | Op::Uninit | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem
            | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr
            | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin
            | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow
            | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt
            | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext
            | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Fadd | Op::Fsub
            | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
            | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
            | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume | Op::PtrAddr | Op::Expose
            | Op::FromExposed | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive
            | Op::SlotDead | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
            | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::ReduceAdd
            | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax
            | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
            | Op::ReduceFmax | Op::Bitmask | Op::MaskedStore | Op::Scatter | Op::Call | Op::CallIndirect
            | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress
            | Op::StackPointer | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
            | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend
            | Op::Cancelled | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard
            | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => {}
        }
    }
    if !complete { return None; }
    let mut queued = super::scratch_filled(state.len(), false, wave_alloc);
    let mut work = super::scratch_vec(0, wave_alloc);
    for (i, (&value, pending)) in state.iter().zip(queued.iter_mut()).enumerate() {
        if value != empty {
            work.push(i);
            *pending = true;
        }
    }
    while let Some(src) = work.pop() {
        *queued.get_mut(src)? = false;
        let mut edge = *heads.get(src)?;
        while edge != usize::MAX {
            let &(dst, next) = links.get(edge)?;
            let value = join(*state.get(dst)?, *state.get(src)?, dst);
            let current = state.get_mut(dst)?;
            if value != *current {
                *current = value;
                let pending = queued.get_mut(dst)?;
                if !*pending {
                    *pending = true;
                    work.push(dst);
                }
            }
            edge = next;
        }
    }
    Some(())
}

/// Compute once for a nonempty function, before consulting any callee summaries.
pub(crate) fn escape_sources<'a>(view: View<'_>, alloc: Alloc<'a>) -> EscapeSources<'a> {
    let len = view.len();
    // Per-SSA-value bitmask of entry parameters (0..64) from which this value may be derived.
    let mut taint = super::scratch_filled(len, 0u64, alloc);
    let entry_params = view.params(Block(0));
    for (k, inst) in entry_params.enumerate() {
        if k < 64 {
            set_at(&mut taint, inst, 1u64 << k);
        }
    }

    if propagate(&view, &mut taint, 0, alloc, |dst, src, _| dst | src).is_none() {
        taint.fill(u64::MAX);
        return EscapeSources { taint, local: u64::MAX, calls: u64::MAX };
    }

    // Phase 2: inspect every use of every tainted value and record escaping parameters.
    let mut param_escapes = 0u64;
    let mut call_escapes = 0u64;
    for inst in 0..len {
        let op = view.op(inst);
        // A volatile access observes the address itself. A callee using one
        // cannot authorize relocation of its caller's allocation.
        if matches!(op, Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset
            | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg)
            && view.flags(inst).contains(Flags::VOLATILE)
        {
            for_each_use(&view, inst, |v| param_escapes |= at_u64(&taint, to_idx(v)));
        }
        match op {
            // Pure reads/writes *through* a pointer address do not leak the pointer itself.
            Op::Load | Op::AtomicLoad | Op::MaskedLoad | Op::Gather => {}
            Op::Store | Op::AtomicStore | Op::MaskedStore => {
                // `extra[at]` is the stored value (escapes!), `extra[at + 1]` is the address.
                let val = to_idx(at_u32(view.extra, to_idx(at_u32(view.data, inst))));
                param_escapes |= at_u64(&taint, val);
            }
            Op::AtomicRmw => {
                // `[rmw, addr, operand]`: operand is stored to memory and escapes.
                let at = to_idx(at_u32(view.data, inst));
                param_escapes |= at_u64(&taint, to_idx(at_u32(view.extra, at + 2)));
            }
            Op::Cmpxchg => {
                // [addr, expected, new] compares pointer identity like Icmp even
                // when the exchange fails. Success also publishes the new value.
                let at = to_idx(at_u32(view.data, inst));
                let expected = to_idx(at_u32(view.extra, at + 1));
                if Ty(at_u16(view.tys, expected)).is_ptr() {
                    param_escapes |= at_u64(&taint, expected);
                }
                param_escapes |= at_u64(&taint, to_idx(at_u32(view.extra, at + 2)));
            }
            Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp => {}
            // Pointer propagation ops handled in Phase 1.
            Op::PtrAdd | Op::Freeze | Op::AddrSpaceCast | Op::Splat | Op::Extract | Op::Insert
            | Op::Shuffle | Op::Swizzle => {}
            Op::PtrWithAddr => {
                // Relocating the provenance does not relocate the absolute address.
                let ptr = at_u32(view.extra, to_idx(at_u32(view.data, inst)));
                param_escapes |= at_u64(&taint, to_idx(ptr));
            }
            Op::Select => {
                // `[cond, a, b]`: `a` and `b` propagated in Phase 1; `cond` is `i1`.
            }
            // LTO uses this summary to authorize allocation relocation. A callee can
            // observe the address (including allocation failure) without retaining it.
            Op::Icmp => {
                for_each_use(&view, inst, |v| {
                    if Ty(at_u16(view.tys, to_idx(v))).is_ptr() {
                        param_escapes |= at_u64(&taint, to_idx(v));
                    }
                });
            }
            Op::Fcmp | Op::Assume | Op::Jump | Op::Br | Op::Switch => {}
            // Pure scalar arithmetic/bitwise/conversion ops (excluding pointer-to-int casts).
            Op::Add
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
            | Op::Fmuladd => {}
            Op::Call | Op::TailCall | Op::Invoke => {
                for_each_use(&view, inst, |v| {
                    call_escapes |= at_u64(&taint, to_idx(v));
                });
            }
            // All other uses escape, including arguments of edges we did not propagate.
            Op::Param
            | Op::Iconst
            | Op::IconstWide
            | Op::Fconst
            | Op::FconstWide
            | Op::Vconst
            | Op::Null
            | Op::Uninit
            | Op::PtrAddr
            | Op::Expose
            | Op::FromExposed
            | Op::FuncAddr
            | Op::DataAddr
            | Op::TlsAddr
            | Op::SlotAddr
            | Op::SlotLive
            | Op::SlotDead
            | Op::Fence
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
            | Op::Scatter
            | Op::CallIndirect
            | Op::TargetIntrinsic
            | Op::Asm
            | Op::Project
            | Op::FrameAddress
            | Op::ReturnAddress
            | Op::StackPointer
            | Op::Return
            | Op::Unreachable
            | Op::Trap
            | Op::Resume
            | Op::InvokeIndirect
            | Op::TailCallIndirect
            | Op::AsmBr
            | Op::Suspend
            | Op::Cancelled
            | Op::GpuBarrier
            | Op::SubgroupOp
            | Op::GpuBuiltin
            | Op::GpuDiscard
            | Op::GpuDeriv
            | Op::TexSample
            | Op::RayQuery
            | Op::DynAlloca
            | Op::StackSave
            | Op::StackRestore => {
                for_each_use(&view, inst, |v| {
                    param_escapes |= at_u64(&taint, to_idx(v));
                });
            }
        }
    }

    EscapeSources { taint, local: param_escapes, calls: call_escapes }
}

/// Candidate fixed-size heap allocation discovered during scan.
#[derive(Clone, Copy, Debug)]
struct Candidate {
    inst: usize,
    block: u32,
    size: u32,
    align_log2: u8,
}

/// Points-to provenance lattice for candidate heap allocations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Origin {
    /// Not derived from any candidate allocation.
    None,
    /// Derived exclusively from candidate `id`. `is_base` is true iff zero byte offset from the
    /// allocation's base pointer (valid argument to `Dealloc`).
    Cand { id: u32, is_base: bool },
    /// Merged from two or more distinct candidates (all involved candidates are marked escaped).
    Mixed,
}

#[inline]
fn join_origin(dst: Origin, src: Origin, escaped: &mut [bool]) -> Origin {
    match (dst, src) {
        (Origin::None, other) => other,
        (other, Origin::None) => other,
        (Origin::Cand { id: a, is_base: ba }, Origin::Cand { id: b, is_base: bb }) if a == b => {
            Origin::Cand { id: a, is_base: ba && bb }
        }
        (Origin::Cand { id: a, .. }, Origin::Cand { id: b, .. }) => {
            set_at(escaped, to_idx(a), true);
            set_at(escaped, to_idx(b), true);
            Origin::Mixed
        }
        (Origin::Cand { id, .. }, Origin::Mixed) | (Origin::Mixed, Origin::Cand { id, .. }) => {
            set_at(escaped, to_idx(id), true);
            Origin::Mixed
        }
        (Origin::Mixed, Origin::Mixed) => Origin::Mixed,
    }
}

/// Promotes non-escaping fixed-size heap allocations (`AllocRole::Alloc`) in `view` to local
/// `Op::SlotAddr` stack slots and elides matching `AllocRole::Dealloc` calls.
///
/// The resulting function is verified with [`verify`] before being returned.
pub fn promote_heap_to_stack<A: Allocator + Copy>(
    view: View<'_>,
    classify_ref: impl Fn(u32) -> AllocRole,
    alloc: A,
) -> Result<EscapeOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    if blocks == 0 || len == 0 {
        return Ok(EscapeOutput {
            func: view.to_func_in(alloc),
            stats: EscapeStats::default(),
        });
    }

    let inst_block = scratch_owners(&view, wave_alloc);
    let mut stats = EscapeStats::default();
    let mut cands = LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<Candidate>| with alloc = wave_alloc { v.free() },
    );

    // Step 1: Discover candidate fixed-size `Op::Call` allocations.
    for inst in 0..len {
        if view.op(inst) != Op::Call {
            continue;
        }
        let at = to_idx(at_u32(view.data, inst));
        let ref_id = at_u32(view.extra, at);
        let AllocRole::Alloc { size_arg, align_arg } = classify_ref(ref_id) else {
            continue;
        };
        stats.allocations_analyzed += 1;
        if Ty(at_u16(view.tys, inst)) != Ty::PTR {
            continue;
        }
        let argc = to_idx(at_u32(view.extra, at + 2));
        if size_arg >= argc {
            continue;
        }
        let size_val = at_u32(view.extra, at + 3 + size_arg);
        let Some(sz) = constant_of(&view, size_val) else {
            continue;
        };
        if !(1..=MAX_STACK_PROMOTE_SIZE).contains(&sz) {
            continue;
        }
        let align_log2 = match align_arg {
            None => DEFAULT_ALIGN_LOG2,
            Some(ai) => {
                if ai >= argc {
                    continue;
                }
                let align_val = at_u32(view.extra, at + 3 + ai);
                let Some(al) = constant_of(&view, align_val) else {
                    continue;
                };
                if !(1..=MAX_STACK_PROMOTE_ALIGN).contains(&al) || !al.is_power_of_two() {
                    continue;
                }
                u32_to_u8(al.trailing_zeros())
            }
        };
        with alloc = wave_alloc { cands.push(Candidate {
            inst,
            block: at_u32(&inst_block, inst),
            size: u128_to_u32(sz),
            align_log2,
        }) };
    }

    if cands.is_empty() {
        return Ok(EscapeOutput { func: view.to_func_in(alloc), stats });
    }

    // A candidate reaching an edge already has a path to its destination.
    // The reverse path exists exactly when the two blocks share an SCC.
    let mut offsets = super::scratch_vec(0, wave_alloc);
    let mut successors = super::scratch_vec(0, wave_alloc);
    offsets.push(0);
    for b in 0..blocks {
        crate::cfg::for_each_succ(&view, to_u32(b), |dst| successors.push(dst));
        offsets.push(to_u32(successors.len()));
    }
    let components = LinearGuard::new(
        crate::lto::tarjan_sccs(blocks, &offsets, &successors, wave_alloc),
        |order| order.drop_with(wave_alloc),
    );
    let mut component = super::scratch_filled(blocks, NONE, wave_alloc);
    for k in 0..components.len() {
        for &b in components.component(k) {
            *component.get_mut(to_idx(b)).ok_or(SimplifyError::Refused {
                inst: 0, what: "invalid escape analysis component block",
            })? = to_u32(k);
        }
    }

    drop(components);

    // Step 2 (Phase A): Monotone fixed-point propagation of candidate pointer origins.
    let mut origin = super::scratch_filled(len, Origin::None, wave_alloc);
    let mut escaped = super::scratch_filled(cands.len(), false, wave_alloc);
    for (id, cand) in cands.iter().enumerate() {
        set_at(&mut origin, cand.inst, Origin::Cand { id: to_u32(id), is_base: true });
    }

    propagate(&view, &mut origin, Origin::None, wave_alloc, |dst, mut src, inst| {
        if view.op(inst) == Op::PtrAdd {
            let off = at_u32(view.extra, to_idx(at_u32(view.data, inst)) + 1);
            if let Origin::Cand { is_base, .. } = &mut src {
                *is_base &= constant_of(&view, off) == Some(0);
            }
        }
        join_origin(dst, src, &mut escaped)
    }).ok_or(SimplifyError::Refused { inst: 0, what: "invalid escape analysis provenance edge" })?;

    // Step 3 (Phase B): Sound escape verification and dealloc matching on stabilized origins.
    let mut dealloc_cand = super::scratch_filled(len, NONE, wave_alloc);
    let mark_escaped = |v: u32, origin: &[Origin], escaped: &mut [bool]| {
        if let Origin::Cand { id, .. } = at_origin(origin, to_idx(v)) {
            set_at(escaped, to_idx(id), true);
        }
    };

    for inst in 0..len {
        let op = view.op(inst);
        if matches!(op, Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset)
            && view.flags(inst).contains(Flags::VOLATILE)
        {
            for_each_use(&view, inst, |v| mark_escaped(v, &origin, &mut escaped));
            continue;
        }
        match op {
            Op::Load => {
                // Address operand is safe.
            }
            Op::Store => {
                // `extra[at]` is the stored value (escapes!), `extra[at + 1]` is the address.
                let val = at_u32(view.extra, to_idx(at_u32(view.data, inst)));
                mark_escaped(val, &origin, &mut escaped);
            }
            Op::PtrAdd => {
                let at = to_idx(at_u32(view.data, inst));
                let off = at_u32(view.extra, at + 1);
                mark_escaped(off, &origin, &mut escaped);
            }
            Op::Freeze => {}
            Op::Select => {
                let at = to_idx(at_u32(view.data, inst));
                let cond = at_u32(view.extra, at);
                let a = at_u32(view.extra, at + 1);
                let b = at_u32(view.extra, at + 2);
                mark_escaped(cond, &origin, &mut escaped);
                // If the select result is `Cand { id }`, BOTH arms must come from `id`; mixing
                // with a non-candidate (`Origin::None`) escapes `id`.
                if let Origin::Cand { id, .. } = at_origin(&origin, inst) {
                    let a_ok = matches!(at_origin(&origin, to_idx(a)), Origin::Cand { id: aid, .. } if aid == id);
                    let b_ok = matches!(at_origin(&origin, to_idx(b)), Origin::Cand { id: bid, .. } if bid == id);
                    if !a_ok || !b_ok {
                        set_at(&mut escaped, to_idx(id), true);
                    }
                }
            }
            Op::Memcpy | Op::Memmove => {
                let at = to_idx(at_u32(view.data, inst));
                mark_escaped(at_u32(view.extra, at + 2), &origin, &mut escaped);
            }
            Op::Memset => {
                let at = to_idx(at_u32(view.data, inst));
                mark_escaped(at_u32(view.extra, at + 1), &origin, &mut escaped);
                mark_escaped(at_u32(view.extra, at + 2), &origin, &mut escaped);
            }
            Op::Memcmp => {
                let at = to_idx(at_u32(view.data, inst));
                mark_escaped(at_u32(view.extra, at + 2), &origin, &mut escaped);
            }
            Op::Call => {
                let at = to_idx(at_u32(view.data, inst));
                let ref_id = at_u32(view.extra, at);
                let argc = to_idx(at_u32(view.extra, at + 2));
                match classify_ref(ref_id) {
                    AllocRole::Dealloc { ptr_arg } => {
                        for k in 0..argc {
                            let arg = at_u32(view.extra, at + 3 + k);
                            if k == ptr_arg {
                                if let Origin::Cand { id, is_base } = at_origin(&origin, to_idx(arg)) {
                                    if !is_base || !Ty(at_u16(view.tys, inst)).is_none() {
                                        set_at(&mut escaped, to_idx(id), true);
                                    } else {
                                        set_at(&mut dealloc_cand, inst, id);
                                    }
                                }
                            } else {
                                mark_escaped(arg, &origin, &mut escaped);
                            }
                        }
                    }
                    AllocRole::NonEscapingCall => {}
                    AllocRole::Alloc { .. } | AllocRole::EscapingCall => {
                        for k in 0..argc {
                            mark_escaped(at_u32(view.extra, at + 3 + k), &origin, &mut escaped);
                        }
                    }
                }
            }
            Op::Jump | Op::Br | Op::Switch => {
                each(&view, inst, |item| match item {
                    Item::Value(v) => mark_escaped(v, &origin, &mut escaped),
                    Item::Edge(edge) => {
                        if let Some((start, count)) = edge.args {
                            let tb = to_idx(edge.block);
                            let params = view.params(Block(edge.block));
                            for k in 0..count {
                                let arg = at_u32(view.extra, start + k);
                                let param = params.start + k;
                                if let Origin::Cand { id, .. } = at_origin(&origin, param) {
                                    let arg_same = matches!(
                                        at_origin(&origin, to_idx(arg)),
                                        Origin::Cand { id: aid, .. } if aid == id
                                    );
                                    let distinct = cands.get(to_idx(id))
                                        .and_then(|c| component.get(to_idx(c.block)))
                                        .zip(component.get(tb))
                                        .is_some_and(|(&a, &b)| a != NONE && b != NONE && a != b);
                                    if !arg_same || !distinct {
                                        set_at(&mut escaped, to_idx(id), true);
                                    }
                                }
                            }
                        }
                    }
                });
            }
            // Even equality against null can observe a failed allocation.
            Op::PtrWithAddr | Op::Extract | Op::Swizzle | Op::Bitcast | Op::AddrSpaceCast | Op::Splat
            | Op::Insert | Op::Shuffle | Op::MaskedLoad | Op::Gather | Op::Param | Op::Iconst | Op::IconstWide
            | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit | Op::Add | Op::Sub | Op::Mul
            | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not
            | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat
            | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
            | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
            | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp
            | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp
            | Op::SitoFp | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum
            | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor
            | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume
            | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::FuncAddr | Op::DataAddr | Op::TlsAddr
            | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw
            | Op::Cmpxchg | Op::Fence | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr
            | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd
            | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedStore | Op::Scatter
            | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress
            | Op::ReturnAddress | Op::StackPointer | Op::Return | Op::Unreachable | Op::Trap | Op::Resume
            | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend
            | Op::Cancelled | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv
            | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => {
                for_each_use(&view, inst, |v| mark_escaped(v, &origin, &mut escaped));
            }
        }
    }

    // Count promotable allocations.
    let mut promote_slot = super::scratch_filled(len, NONE, wave_alloc);
    let mut elided = super::scratch_filled(len, false, wave_alloc);
    let base_slot_count = to_u32(view.slots.len());
    let mut next_slot = base_slot_count;

    for (id, cand) in cands.iter().enumerate() {
        if !at_bool(&escaped, id) {
            set_at(&mut promote_slot, cand.inst, next_slot);
            next_slot += 1;
            stats.promoted_to_stack += 1;
        }
    }

    if stats.promoted_to_stack == 0 {
        return Ok(EscapeOutput { func: view.to_func_in(alloc), stats });
    }

    for inst in 0..len {
        let cid = at_u32(&dealloc_cand, inst);
        if cid != NONE && !at_bool(&escaped, to_idx(cid)) {
            set_at(&mut elided, inst, true);
            stats.deallocs_elided += 1;
        }
    }

    // Step 4: Rebuild the function with promoted `Op::SlotAddr`s and elided `Dealloc` calls.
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

    let temp_kind = SlotKind::Temp.to_byte();
    for (id, cand) in cands.iter().enumerate() {
        if !at_bool(&escaped, id) {
            func.slots.push(SlotRec {
                size: cand.size,
                align: cand.align_log2,
                kind: temp_kind,
                pad: [0; 2],
            });
        }
    }

    let mut val_map = super::scratch_filled(len, NONE, wave_alloc);
    let mut next_val = 0u32;
    for inst in 0..len {
        if !at_bool(&elided, inst) {
            set_at(&mut val_map, inst, next_val);
            next_val += 1;
        }
    }

    let slot_addr_op = Op::SlotAddr.to_byte();
    for b in 0..blocks {
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at_u8(view.block_kinds, b));
        for inst in view.block(Block(to_u32(b))) {
            if at_bool(&elided, inst) {
                continue;
            }
            let slot_id = at_u32(&promote_slot, inst);
            if slot_id != NONE {
                func.ops.push(slot_addr_op);
                func.flags.push(Flags::NONE.0);
                func.tys.push(Ty::PTR.0);
                func.data.push(slot_id);
                func.attrs.push(0);
                func.locs.push(at_u32(view.locs, inst));
            } else {
                copy_remapped_checked(&view, inst, &val_map, None, &mut func)?;
            }
        }
    }

    if u32::try_from(func.ops.len()).is_err() || u32::try_from(func.extra.len()).is_err() {
        return Err(SimplifyError::Refused { inst: 0, what: "an output past LIR's columns" });
    }
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(EscapeOutput { func, stats })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{AllocRole, Flags, Op, Ty, promote_heap_to_stack, summarize_escape};
    use crate::{
        tests::{must_ok, must_some},
        BlockKind,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Val},
        flags::Ordering,
        func::{Conv, RefKind},
    };

    #[test]
    fn promote_heap_to_stack_and_sroa_folds_to_pure_registers() {
        // fn(x: i64, y: i64) -> i64:
        //   p = alloc(16, 8)
        //   store x at p + 0
        //   store y at p + 8
        //   lx = load p + 0
        //   ly = load p + 8
        //   dealloc(p)
        //   return lx + ly
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let alloc_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::PTR)],
        );
        let dealloc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        let alloc_ref = b.reference(RefKind::Func, 0);
        let dealloc_ref = b.reference(RefKind::Func, 1);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let sz = b.iconst(Ty::I64, 16);
        let al = b.iconst(Ty::I64, 8);
        let p = b.call(Flags::NONE, alloc_ref, alloc_sig, &[sz, al]);
        b.store(Flags::NONE, x, p, 0, MemAttrs::default());
        let off8 = b.iconst(Ty::I64, 8);
        let p8 = b.ptr_add(Flags::NONE, p, off8);
        b.store(Flags::NONE, y, p8, 0, MemAttrs::default());
        let lx = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::default());
        let ly = b.load(Ty::I64, Flags::NONE, p8, 0, MemAttrs::default());
        let _ = b.call(Flags::NONE, dealloc_ref, dealloc_sig, &[p]);
        let sum = b.binary(Op::Add, Flags::NONE, lx, ly);
        b.ret(&[sum]);
        let func = must_ok(b.finish_checked());

        let classify = |r: u32| {
            if r == alloc_ref.0 {
                AllocRole::Alloc { size_arg: 0, align_arg: Some(1) }
            } else if r == dealloc_ref.0 {
                AllocRole::Dealloc { ptr_arg: 0 }
            } else {
                AllocRole::EscapingCall
            }
        };
        let promoted = must_ok(promote_heap_to_stack(func.view(), classify, TestHeap));
        assert_eq!(promoted.stats.allocations_analyzed, 1);
        assert_eq!(promoted.stats.promoted_to_stack, 1);
        assert_eq!(promoted.stats.deallocs_elided, 1);
        assert_eq!(promoted.func.slots.len(), 1);
        assert_eq!(promoted.func.slots[0].size, 16);
        assert_eq!(promoted.func.slots[0].align, 3); // 1 << 3 == 8

        let pv = promoted.func.view();
        assert_eq!((0..pv.len()).filter(|&i| pv.op(i) == Op::SlotAddr).count(), 1);
        assert_eq!((0..pv.len()).filter(|&i| pv.op(i) == Op::Call).count(), 0);

        // Chain SROA -> propagate -> dead to eliminate ALL memory ops and stack slots!
        let sroaed = must_ok(super::super::sroa::scalar_replace(promoted.func.view(), TestHeap));
        let proped = must_ok(super::super::propagate(sroaed.view(), TestHeap));
        let folded = must_ok(super::super::dead(proped.view(), TestHeap));
        assert!(folded.slots.is_empty(), "SROA should eliminate the promoted stack slot");
        let fv = folded.view();
        assert_eq!((0..fv.len()).filter(|&i| matches!(fv.op(i), Op::Load | Op::Store | Op::SlotAddr | Op::Call)).count(), 0);

        for &(a, c) in &[(0u128, 0u128), (7, 35), (123_456, 789_012), (u128::from(u64::MAX), 1)] {
            let Outcome::Returned(r_stack) =
                must_ok(eval::run_in(promoted.func.view(), &[Val::Int(a), Val::Int(c)], 10_000, TestHeap))
            else {
                panic!("promoted stack version did not return");
            };
            let Outcome::Returned(r_reg) =
                must_ok(eval::run_in(folded.view(), &[Val::Int(a), Val::Int(c)], 10_000, TestHeap))
            else {
                panic!("folded register version did not return");
            };
            let expected = a.wrapping_add(c) & u128::from(u64::MAX);
            assert_eq!(r_stack.as_slice(), &[Val::Int(expected)]);
            assert_eq!(r_reg.as_slice(), &[Val::Int(expected)]);
        }
    }

    #[test]
    fn escaping_allocations_are_not_promoted() {
        // Case 1: pointer returned directly from the function.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let alloc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::PTR)]);
        let alloc_ref = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let sz = b.iconst(Ty::I64, 32);
        let p = b.call(Flags::NONE, alloc_ref, alloc_sig, &[sz]);
        b.ret(&[p]);
        let func_ret = must_ok(b.finish_checked());

        let out_ret = must_ok(promote_heap_to_stack(
            func_ret.view(),
            |r| {
                if r == alloc_ref.0 {
                    AllocRole::Alloc { size_arg: 0, align_arg: None }
                } else {
                    AllocRole::EscapingCall
                }
            },
            TestHeap,
        ));
        assert_eq!(out_ret.stats.allocations_analyzed, 1);
        assert_eq!(out_ret.stats.promoted_to_stack, 0);
        assert_eq!(out_ret.stats.deallocs_elided, 0);
        assert!(out_ret.func.slots.is_empty());

        // Case 2: pointer stored as a value into a caller-provided pointer.
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let alloc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::PTR)]);
        let alloc_ref = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let out_slot = b.param(Ty::PTR);
        let sz = b.iconst(Ty::I64, 64);
        let p = b.call(Flags::NONE, alloc_ref, alloc_sig, &[sz]);
        b.store(Flags::NONE, p, out_slot, 0, MemAttrs::default());
        b.ret(&[]);
        let func_store = must_ok(b.finish_checked());

        let out_store = must_ok(promote_heap_to_stack(
            func_store.view(),
            |r| {
                if r == alloc_ref.0 {
                    AllocRole::Alloc { size_arg: 0, align_arg: None }
                } else {
                    AllocRole::EscapingCall
                }
            },
            TestHeap,
        ));
        assert_eq!(out_store.stats.allocations_analyzed, 1);
        assert_eq!(out_store.stats.promoted_to_stack, 0);
        assert!(out_store.func.slots.is_empty());
    }

    #[test]
    fn masked_load_passthrough_escapes_only_with_the_result() {
        let ptrs = must_some(Ty::vector(crate::Scalar::Ptr, 2));
        let mask_ty = ptrs.with_elem(crate::Scalar::I1);
        for returned in [false, true] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let args = [Param::of(ptrs), Param::of(Ty::PTR), Param::of(mask_ty)];
            let results = [Param::of(ptrs)];
            let sig = b.sig(Conv::C, Variadic::No, &args, if returned { &results } else { &[] });
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(ptrs);
            let addr = b.param(Ty::PTR);
            let mask = b.param(mask_ty);
            let ml = b.masked_load(Op::MaskedLoad, ptrs, addr, mask, p, MemAttrs::default());
            if returned {
                b.ret(&[ml]);
            } else {
                b.ret(&[]);
            }
            let f = must_ok(b.finish_checked());
            assert_eq!(summarize_escape(f.view(), TestHeap).param_escapes, u64::from(returned));
        }
    }

    #[test]
    fn summarize_escape_distinguishes_readonly_and_escaping_params() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[
                Param::of(Ty::PTR), // 0: read-only local -> does NOT escape
                Param::of(Ty::PTR), // 1: returned -> escapes
                Param::of(Ty::PTR), // 2: stored as value -> escapes
                Param::of(Ty::PTR), // 3: ptr_addr cast -> escapes
                Param::of(Ty::PTR), // 4: passed to unknown call -> escapes
                Param::of(Ty::PTR), // 5: store destination address -> does NOT escape
                Param::of(Ty::PTR), // 6: CAS expected pointer -> identity observed
                Param::of(Ty::PTR), // 7: CAS replacement -> escapes
            ],
            &[Param::of(Ty::PTR)],
        );
        b.set_signature(sig);
        let ext_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        let ext_ref = b.reference(RefKind::Func, 0);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ro = b.param(Ty::PTR);
        let ret_p = b.param(Ty::PTR);
        let stored_p = b.param(Ty::PTR);
        let cast_p = b.param(Ty::PTR);
        let called_p = b.param(Ty::PTR);
        let sink = b.param(Ty::PTR);
        let expected = b.param(Ty::PTR);
        let replacement = b.param(Ty::PTR);

        let off = b.iconst(Ty::I64, 8);
        let ro_off = b.ptr_add(Flags::NONE, ro, off);
        let _loaded = b.load(Ty::I64, Flags::NONE, ro_off, 0, MemAttrs::default());
        b.store(Flags::NONE, stored_p, sink, 0, MemAttrs::default());
        let flags = Flags::NONE.with_ordering(Ordering::SeqCst).with_failure(Ordering::SeqCst);
        let derived = b.ptr_add(Flags::NONE, expected, off);
        let _ = b.cmpxchg(flags, sink, derived, replacement, MemAttrs::aligned(3));
        let _addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, cast_p);
        let _ = b.call(Flags::NONE, ext_ref, ext_sig, &[called_p]);
        b.ret(&[ret_p]);
        let func = must_ok(b.finish_checked());

        let summary = summarize_escape(func.view(), TestHeap);
        assert_eq!(summary.param_escapes & (1 << 0), 0, "read-only param 0 must not escape");
        assert_ne!(summary.param_escapes & (1 << 1), 0, "returned param 1 must escape");
        assert_ne!(summary.param_escapes & (1 << 2), 0, "stored-value param 2 must escape");
        assert_ne!(summary.param_escapes & (1 << 3), 0, "ptr_addr param 3 must escape");
        assert_ne!(summary.param_escapes & (1 << 4), 0, "call-arg param 4 must escape");
        assert_eq!(summary.param_escapes & (1 << 5), 0, "store-dest param 5 must not escape");
        assert_ne!(summary.param_escapes & (1 << 6), 0, "CAS observes the expected address");
        assert_ne!(summary.param_escapes & (1 << 7), 0, "CAS can store the replacement");
        assert!(!summary.returns_fresh_alloc);
    }
}
