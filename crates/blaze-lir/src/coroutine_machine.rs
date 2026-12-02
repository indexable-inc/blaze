//! Zero-`Pin` sans-IO Machine ABI lowering and verification pass for one-shot lexical `.do`
//! coroutines (`docs/plan/design/sans-io-machines.md`).
//!
//! # Why this exists alongside [`crate::coroutine`]
//!
//! [`crate::coroutine`] lowers Rust `async fn` / `Future` bodies where stack slots whose address
//! was taken (`Op::SlotAddr`) may remain live across `Op::Suspend`, because `Future::poll` pins
//! `Pin<&mut State>` so self-referential addresses into the state remain valid across polls.
//!
//! One-shot lexical `.do` workflows forbid local borrows across suspension points so the compiled
//! machine state is **freely movable with zero `Pin`** (enabling cross-thread `TaskFrame`
//! migration without pinning). This module:
//!
//! 1. Verifies the input LIR body ([`crate::verify::verify_in`]).
//! 2. Enforces the zero-`Pin` invariant via an exact forward may-dataflow analysis over
//!    `Op::SlotAddr` and `Op::SlotDead` across every reachable `Op::Suspend` (plus an SSA
//!    crossing check for any `Op::SlotAddr` value used past a suspend), rejecting any escaping
//!    local slot address with [`MachineError::LocalSlotAddrAcrossSuspend`].
//! 3. Delegates SSA splitting, state layout, unwind poisoning, and output verification to
//!    [`crate::coroutine::split_planted_with`].
//! 4. Extracts an explicit [`MachineGraphSummary`] of state-to-state transitions (`Suspend`,
//!    `Return`, `Cancel`) via a bounded iterative CFG walk with no recursion.

use core::alloc::Allocator;
use core::fmt;

use blaze_own::Vec;

use crate::{
    Block, Func, Op, Scalar, Ty, Value, View,
    coroutine::{CoroutineError, Panics, Plant, Saved, Shape, StateLayout, SuspendPointId},
    func::{NONE, SlotId},
    op::{Field, Layout, Word, walk},
};

pub use crate::coroutine::SuspendPointId as DurableSuspendPointId;

/// Proof that a lowered `.do` coroutine [`StateLayout`] is safe to hibernate and resume across
/// process restarts / scale-to-zero (rule 74 `verify-once`):
///
/// 1. Zero pinned stack slots (`Saved::Slot`) in the state layout.
/// 2. Zero raw pointer (`Ty::PTR`, address-spaced pointers, or pointer vectors) or opaque GPU
///    resource handle SSA values live across any suspension point.
/// 3. Zero ephemeral `Handle<'io, K>` values crossing suspension boundaries.
/// 4. Every suspend point `0..points` carries a unique deterministic [`SuspendPointId`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DurableFrameProof {
    state_bytes: u32,
    points: u32,
    fields_checked: u32,
    layout_digest: blaze_ids::ContentId,
}

impl DurableFrameProof {
    /// Total serialized byte size of the suspended state frame.
    #[inline]
    pub const fn state_bytes(self) -> u32 {
        self.state_bytes
    }

    /// Number of verified suspend points in this state frame.
    #[inline]
    pub const fn points(self) -> u32 {
        self.points
    }

    /// Number of spilled state fields inspected.
    #[inline]
    pub const fn fields_checked(self) -> u32 {
        self.fields_checked
    }

    /// Deterministic BLAKE3 digest of the verified state layout.
    #[inline]
    pub const fn layout_digest(self) -> blaze_ids::ContentId {
        self.layout_digest
    }
}

/// Typed refusal returned by [`check_durable_frame`] when a suspended state layout cannot be
/// safely hibernated/relocated across restarts (rule 3 `no-fallback`, rule 19 `errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DurableViolation {
    /// A pinned stack slot (`Saved::Slot`) is present in the state layout (address escaped across
    /// `Op::Suspend`).
    PinnedSlotInState { slot: SlotId, offset: u32, size: u32 },
    /// A raw pointer-typed SSA value (`ptr` or `<n x ptr>`) is spilled across a suspend boundary.
    RawPointerAcrossSuspend { value: Value, offset: u32, ty: Ty },
    /// An opaque non-serializable resource handle (`tex2d`, `sampler`, `tlas`) crosses suspend.
    OpaqueHandleAcrossSuspend { value: Value, offset: u32, ty: Ty },
    /// One or more ephemeral `Handle<'io, K>` values cross a suspend boundary.
    EphemeralHandleAcrossSuspend { count: u32 },
    /// Suspend point `point` has no stamped deterministic [`SuspendPointId`].
    MissingSuspendPointId { point: u32 },
    /// Two suspend points share the same [`SuspendPointId`].
    DuplicateSuspendPointId { point: u32, id: SuspendPointId },
}

impl fmt::Display for DurableViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DurableViolation::PinnedSlotInState { slot, offset, size } => write!(
                f,
                "durable frame contains pinned stack slot {slot} at offset {offset} ({size} bytes): cannot relocate across scale-to-zero"
            ),
            DurableViolation::RawPointerAcrossSuspend { value, offset, ty } => write!(
                f,
                "durable frame spills raw pointer {value} ({ty}) at offset {offset} across suspend boundary"
            ),
            DurableViolation::OpaqueHandleAcrossSuspend { value, offset, ty } => write!(
                f,
                "durable frame spills non-serializable opaque handle {value} ({ty}) at offset {offset} across suspend boundary"
            ),
            DurableViolation::EphemeralHandleAcrossSuspend { count } => write!(
                f,
                "durable frame carries {count} ephemeral Handle<'io, K> value(s) across suspend boundary"
            ),
            DurableViolation::MissingSuspendPointId { point } => write!(
                f,
                "suspend point {point} is missing its deterministic SuspendPointId stamp"
            ),
            DurableViolation::DuplicateSuspendPointId { point, id } => write!(
                f,
                "suspend point {point} shares duplicate SuspendPointId {id}"
            ),
        }
    }
}

impl core::error::Error for DurableViolation {}

/// Verifies that `layout` contains zero pinned stack slots, zero raw/ephemeral pointer SSA
/// values, and unique deterministic [`SuspendPointId`] stamps for every suspend point `0..points`.
pub fn check_durable_frame<A: Allocator>(
    layout: &StateLayout<A>,
) -> Result<DurableFrameProof, DurableViolation> {
    check_durable_frame_with_handles(layout, 0)
}

/// [`check_durable_frame`] additionally enforcing that `ephemeral_handles_across_suspend == 0`
/// (from front-end `Handle<'io, K>` liveness analysis).
pub fn check_durable_frame_with_handles<A: Allocator>(
    layout: &StateLayout<A>,
    ephemeral_handles_across_suspend: u32,
) -> Result<DurableFrameProof, DurableViolation> {
    if ephemeral_handles_across_suspend != 0 {
        return Err(DurableViolation::EphemeralHandleAcrossSuspend {
            count: ephemeral_handles_across_suspend,
        });
    }
    for field in layout.fields.iter() {
        match field.what {
            Saved::Slot(slot) => {
                return Err(DurableViolation::PinnedSlotInState {
                    slot,
                    offset: field.offset,
                    size: field.size,
                });
            }
            Saved::Value(value) => {
                if field.ty.is_ptr() {
                    return Err(DurableViolation::RawPointerAcrossSuspend {
                        value,
                        offset: field.offset,
                        ty: field.ty,
                    });
                }
                if matches!(field.ty.elem(), Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas) {
                    return Err(DurableViolation::OpaqueHandleAcrossSuspend {
                        value,
                        offset: field.offset,
                        ty: field.ty,
                    });
                }
            }
        }
    }
    let points = layout.points as usize;
    if layout.suspend_point_ids.len() < points {
        return Err(DurableViolation::MissingSuspendPointId {
            point: u32::try_from(layout.suspend_point_ids.len()).unwrap_or(u32::MAX),
        });
    }
    for i in 0..points {
        let id = layout.suspend_point_ids[i];
        if layout.suspend_point_ids[..i].contains(&id) {
            return Err(DurableViolation::DuplicateSuspendPointId {
                point: u32::try_from(i).unwrap_or(u32::MAX),
                id,
            });
        }
    }
    Ok(DurableFrameProof {
        state_bytes: layout.size,
        points: layout.points,
        fields_checked: u32::try_from(layout.fields.len()).unwrap_or(u32::MAX),
        layout_digest: layout.layout_digest(),
    })
}

/// ABI metadata for lowering a one-shot lexical `.do` coroutine body into a zero-`Pin` machine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MachineShape {
    /// Which entry parameter is the state pointer (`ptr`).
    pub state_param: u32,
    /// Bytes at the front of the state holding captured inputs/upvars.
    pub prefix_size: u32,
    /// Log2 alignment of the prefix.
    pub prefix_align: u8,
    /// Block that cleans up an unresumed machine, ending in `Op::Cancelled`.
    pub unresumed: Block,
    /// Bounded cancellation grace budget (`GraceBudget`) associated with this machine.
    pub grace_max_steps: u32,
}

impl MachineShape {
    /// Converts this machine shape to the underlying [`Shape`] consumed by [`crate::coroutine`].
    pub const fn to_coroutine_shape(self) -> Shape {
        Shape {
            state_param: self.state_param,
            prefix_size: self.prefix_size,
            prefix_align: self.prefix_align,
            unresumed: self.unresumed,
        }
    }
}

/// Compile-time budget on a lowered machine's suspended state size (`#[blaze::max_state_bytes]`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct MachineBudget {
    /// Maximum allowed suspended state size in bytes, or `None` for unbounded.
    pub max_state_bytes: Option<u32>,
}

impl MachineBudget {
    /// No compile-time ceiling on the suspended state size.
    pub const UNBOUNDED: Self = Self { max_state_bytes: None };

    /// Enforces that the lowered suspended state fits within `n` bytes.
    pub const fn max_bytes(n: u32) -> Self {
        Self { max_state_bytes: Some(n) }
    }
}

/// Planted bug selectors for simulation and oracle controls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MachinePlant {
    None,
    /// Skip the zero-`Pin` `Op::SlotAddr` across `Op::Suspend` verification check.
    AllowEscapedSlotAddr,
    /// Omit storing the next state tag before returning on `Op::Suspend`.
    SkipTagStore,
    /// Dispatch resume tag `k` to the next suspend point's resume block.
    WrongResumeTarget,
    /// Skip the compile-time suspended state-size budget check (`#[blaze::max_state_bytes]`).
    SkipStateSizeCheck,
}

/// Why a one-shot `.do` coroutine body cannot be lowered to the zero-`Pin` Machine ABI.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MachineError {
    /// Ordinary LIR verification or coroutine-splitting error.
    Inner(CoroutineError),
    /// A stack slot's address (`Op::SlotAddr`) survived across an `Op::Suspend` without an
    /// intervening `Op::SlotDead`, violating the zero-`Pin` relocation invariant.
    LocalSlotAddrAcrossSuspend { slot: SlotId, point: u32, inst: u32 },
    /// A suspend point exists in the body whose resume block is unreachable from entry.
    UnreachableResume { point: u32 },
    /// Suspended state layout exceeds the machine's compile-time `#[blaze::max_state_bytes]` cap.
    StateSizeExceeded { actual: u32, max: u32, largest_field_size: u32 },
}

impl From<CoroutineError> for MachineError {
    fn from(err: CoroutineError) -> Self {
        MachineError::Inner(err)
    }
}

impl fmt::Display for MachineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MachineError::Inner(err) => fmt::Display::fmt(err, f),
            MachineError::LocalSlotAddrAcrossSuspend { slot, point, inst } => write!(
                f,
                "v{inst}: local slot {slot} has its address live across suspend point {point} (violates zero-Pin Machine ABI)"
            ),
            MachineError::UnreachableResume { point } => {
                write!(f, "suspend point {point} has an unreachable resume block")
            }
            MachineError::StateSizeExceeded { actual, max, largest_field_size } => write!(
                f,
                "suspended machine state is {actual} bytes, exceeding max_state_bytes budget of {max} bytes (largest spilled field: {largest_field_size} bytes; move large live values into Frame or DmaBuf)"
            ),
        }
    }
}

impl core::error::Error for MachineError {}

/// Kind of state transition in a lowered machine's CFG summary.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MachineEdgeKind {
    Suspend,
    Return,
    Cancel,
}

/// One transition edge in a lowered machine's state graph.
///
/// `from_point == None` denotes the entry (`Unresumed`) state; `Some(k)` denotes suspend point `k`.
/// `to_point == Some(j)` for `Suspend` edges and `None` for terminal `Return` / `Cancel` edges.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MachineEdge {
    pub from_point: Option<u32>,
    pub to_point: Option<u32>,
    pub kind: MachineEdgeKind,
}

/// Exact CFG/transition summary of the lowered zero-`Pin` machine states.
#[derive(Clone, Debug)]
pub struct MachineGraphSummary<A: Allocator> {
    pub points: u32,
    pub state_size: u32,
    pub state_align: u8,
    pub zero_pin_proven: bool,
    pub edges: Vec<MachineEdge, A>,
}

impl<A: Allocator> MachineGraphSummary<A> {
    /// Returns `true` if suspend point `point` has a reachable `Cancel` transition edge.
    pub fn has_cancel_edge(&self, point: u32) -> bool {
        self.edges
            .iter()
            .any(|e| e.from_point == Some(point) && e.kind == MachineEdgeKind::Cancel)
    }

    /// Returns `true` if any reachable state in the machine transitions to `Return`.
    pub fn reaches_return(&self) -> bool {
        self.edges.iter().any(|e| e.kind == MachineEdgeKind::Return)
    }
}

/// Lowered zero-`Pin` machine: its `step` and `on_cancel` functions, state layout, and graph
/// summary.
#[derive(Clone, Debug)]
pub struct MachineSplit<A: Allocator> {
    pub step: Func<A>,
    pub on_cancel: Func<A>,
    pub layout: StateLayout<A>,
    pub graph: MachineGraphSummary<A>,
}

/// Lowers `body` into a verified zero-`Pin` sans-IO machine (`step`, `on_cancel`, `layout`, and
/// `graph`), allocating all scratch and output buffers in `alloc`.
pub fn split_machine<A: Allocator + Copy>(
    body: View<'_>,
    shape: MachineShape,
    alloc: A,
) -> Result<MachineSplit<A>, MachineError> {
    split_machine_with_plant(body, shape, MachinePlant::None, alloc)
}

/// Lowers `body` into a verified zero-`Pin` sans-IO machine while enforcing `budget` on the
/// resulting suspended state layout (unless bypassed by [`MachinePlant::SkipStateSizeCheck`]).
pub fn split_machine_bounded<A: Allocator + Copy>(
    body: View<'_>,
    shape: MachineShape,
    budget: MachineBudget,
    plant: MachinePlant,
    alloc: A,
) -> Result<MachineSplit<A>, MachineError> {
    let split = split_machine_with_plant(body, shape, plant, alloc)?;
    let Some(max) = budget.max_state_bytes else {
        return Ok(split);
    };
    if split.layout.size > max && plant != MachinePlant::SkipStateSizeCheck {
        let largest_field_size = split
            .layout
            .fields
            .iter()
            .map(|f| f.size)
            .max()
            .unwrap_or(0)
            .max(shape.prefix_size);
        return Err(MachineError::StateSizeExceeded {
            actual: split.layout.size,
            max,
            largest_field_size,
        });
    }
    Ok(split)
}

/// Lowers `body` into a verified zero-`Pin` sans-IO machine while enforcing `budget` and stamping
/// deterministic [`SuspendPointId`]s from an explicit item-relative `fn_identity`.
pub fn split_machine_stamped<A: Allocator + Copy>(
    body: View<'_>,
    shape: MachineShape,
    budget: MachineBudget,
    fn_identity: blaze_ids::ContentId,
    plant: MachinePlant,
    alloc: A,
) -> Result<MachineSplit<A>, MachineError> {
    let mut split = split_machine_bounded(body, shape, budget, plant, alloc)?;
    split.layout.stamp_suspend_point_ids(fn_identity);
    Ok(split)
}

/// [`split_machine`] with an explicit [`MachinePlant`] bug-injection selector for tests and
/// simulation controls.
pub fn split_machine_with_plant<A: Allocator + Copy>(
    body: View<'_>,
    shape: MachineShape,
    plant: MachinePlant,
    alloc: A,
) -> Result<MachineSplit<A>, MachineError> {
    // 1. Verify the input LIR body before any analysis.
    crate::verify::verify_in(body, &alloc).map_err(|err| MachineError::Inner(CoroutineError::Verify(err)))?;

    let scratch = alloc;
    let in_poll = reach(&body, &[0], false, scratch);
    let suspends = collect_suspends(&body, &in_poll, scratch);

    // 2. Enforce the zero-Pin invariant: no local stack slot's address may survive across any
    //    Op::Suspend without an intervening Op::SlotDead.
    if plant != MachinePlant::AllowEscapedSlotAddr {
        check_no_slot_addr_across_suspend(&body, shape, &in_poll, &suspends, scratch)?;
    }

    // 3. Reuse coroutine.rs for SSA splitting, slot packing, unwind poisoning, and LIR output
    //    verification.
    let coro_plant = match plant {
        MachinePlant::None
        | MachinePlant::AllowEscapedSlotAddr
        | MachinePlant::SkipStateSizeCheck => Plant::None,
        MachinePlant::SkipTagStore => Plant::TagAfterReturn,
        MachinePlant::WrongResumeTarget => Plant::ResumeNext,
    };
    let split = crate::coroutine::split_planted_with(
        body,
        shape.to_coroutine_shape(),
        Panics::NONE,
        coro_plant,
        alloc,
    )?;

    // Reject any dead Op::Suspend whose resume block is unreachable from entry.
    let mut drop_roots = Vec::with_capacity_in(suspends.len() + 1, scratch);
    drop_roots.push(shape.unresumed.0);
    for s in suspends.iter() {
        drop_roots.push(s.cancel);
    }
    let in_drop = reach(&body, &drop_roots, true, scratch);
    for b in 0..body.blocks() {
        if in_poll.get(b).copied().unwrap_or(false) || in_drop.get(b).copied().unwrap_or(false) {
            continue;
        }
        let b_u32 = u32::try_from(b).map_err(|_| MachineError::Inner(CoroutineError::TooLarge))?;
        let term = body.terminator(Block(b_u32));
        if body.op(term) == Op::Suspend {
            let mut o = body.operands(term);
            let point = o.imm();
            return Err(MachineError::UnreachableResume { point });
        }
    }

    // 4. Extract exact state-to-state transition graph via bounded iterative CFG walks.
    let edges = extract_edges(&body, shape, &suspends, scratch, alloc);
    let graph = MachineGraphSummary {
        points: split.layout.points,
        state_size: split.layout.size,
        state_align: split.layout.align,
        zero_pin_proven: plant != MachinePlant::AllowEscapedSlotAddr,
        edges,
    };

    Ok(MachineSplit {
        step: split.poll,
        on_cancel: split.drop,
        layout: split.layout,
        graph,
    })
}

#[inline]
fn idx_u32(x: u32) -> usize {
    usize::try_from(x).unwrap_or(usize::MAX)
}

#[inline]
fn to_u32(x: usize) -> u32 {
    u32::try_from(x).unwrap_or(u32::MAX)
}

/// A reachable `Op::Suspend` in the body.
#[derive(Clone, Copy, Debug)]
struct SuspendAt {
    point: u32,
    inst: u32,
    block: u32,
    resume: u32,
    cancel: u32,
}

fn filled<T: Clone, S: Allocator + Copy>(len: usize, item: T, alloc: S) -> Vec<T, S> {
    let mut out = Vec::with_capacity_in(len, alloc);
    out.resize(len, item);
    out
}

/// Visits every successor block of terminator `at`, paired with whether the edge is a suspend's
/// cancel edge.
fn successors(view: &View<'_>, at: usize, mut f: impl FnMut(Block, bool)) {
    let mut o = view.operands(at);
    match view.op(at) {
        Op::Jump => f(o.target().block, false),
        Op::Br => {
            o.value();
            f(o.target().block, false);
            f(o.target().block, false);
        }
        Op::Switch => {
            let scrutinee = o.value();
            f(o.target().block, false);
            for (_, target) in o.cases(scrutinee) {
                f(target.block, false);
            }
        }
        Op::Suspend => {
            o.imm();
            f(o.block(), false);
            f(o.block(), true);
        }
        Op::Invoke | Op::InvokeIndirect => {
            o.word();
            o.sig();
            f(o.block(), false);
            f(o.block(), false);
        }
        Op::AsmBr => {
            o.asm();
            f(o.block(), false);
            for &lbl in o.blocks() {
                f(Block(lbl), false);
            }
        }
        _ => {}
    }
}

/// Visits every SSA value operand referenced by instruction `at`.
fn each_value(view: &View<'_>, at: usize, mut f: impl FnMut(u32)) {
    match view.op(at).info().layout {
        Layout::None => {}
        Layout::Data(field) => {
            if field == Field::Value
                && let Some(&word) = view.data.get(at)
            {
                f(word);
            }
        }
        Layout::Extra(fields) => {
            let Some(&start) = view.data.get(at) else {
                return;
            };
            let Some(words) = view.extra.get(idx_u32(start)..) else {
                return;
            };
            let Some(&ty_bits) = view.tys.get(at) else {
                return;
            };
            let mut visit = |word: Word| -> Result<(), ()> {
                if let Word::Value(value) = word {
                    f(value);
                }
                Ok(())
            };
            let walked = walk(words, fields, Ty(ty_bits), view.tys, &mut visit);
            debug_assert!(walked.is_ok(), "operands of a verified function walk");
        }
    }
}

/// Iterative reachability over `view`'s blocks from `roots`. Bounded to at most `view.blocks()`
/// worklist pops.
fn reach<S: Allocator + Copy>(view: &View<'_>, roots: &[u32], cancel_edges: bool, alloc: S) -> Vec<bool, S> {
    let blocks = view.blocks();
    let mut seen = filled(blocks, false, alloc);
    let mut work = Vec::with_capacity_in(blocks, alloc);
    for &root in roots {
        let idx = idx_u32(root);
        if let Some(slot) = seen.get_mut(idx)
            && !*slot
        {
            *slot = true;
            work.push(root);
        }
    }
    while let Some(b) = work.pop() {
        successors(view, view.terminator(Block(b)), |to, cancel| {
            let idx = to.index();
            if (cancel_edges || !cancel)
                && let Some(slot) = seen.get_mut(idx)
                && !*slot
            {
                *slot = true;
                work.push(to.0);
            }
        });
    }
    seen
}

/// Collects all `Op::Suspend` terminators in `in_poll`, sorted deterministically by `(point, inst)`.
fn collect_suspends<S: Allocator + Copy>(
    view: &View<'_>,
    in_poll: &[bool],
    alloc: S,
) -> Vec<SuspendAt, S> {
    let mut suspends = Vec::new_in(alloc);
    for (b, &reachable) in in_poll.iter().enumerate() {
        if !reachable {
            continue;
        }
        let b_u32 = to_u32(b);
        let term = view.terminator(Block(b_u32));
        if view.op(term) == Op::Suspend {
            let mut o = view.operands(term);
            let point = o.imm();
            let resume = o.block().0;
            let cancel = o.block().0;
            suspends.push(SuspendAt { point, inst: to_u32(term), block: b_u32, resume, cancel });
        }
    }
    suspends.sort_unstable_by_key(|s| (s.point, s.inst));
    suspends
}

/// Enforces the zero-`Pin` invariant on `view`:
///
/// 1. Exact forward may-dataflow over `in_poll` blocks tracking `Op::SlotAddr` (gen) and
///    `Op::SlotDead` (kill): if any slot bit is set at the end of a suspending block, its address
///    was taken without an intervening `Op::SlotDead` on some path reaching that `Op::Suspend`.
/// 2. Backward SSA-crossing check for `Op::SlotAddr` values: rejects any `Op::SlotAddr` value
///    whose SSA result is referenced in a block past a `Suspend` (even if `Op::SlotDead` was
///    emitted beforehand).
fn check_no_slot_addr_across_suspend<S: Allocator + Copy>(
    view: &View<'_>,
    shape: MachineShape,
    in_poll: &[bool],
    suspends: &[SuspendAt],
    alloc: S,
) -> Result<(), MachineError> {
    let slots = view.slots.len();
    if suspends.is_empty() || slots == 0 {
        return Ok(());
    }
    let blocks = view.blocks();
    let words = slots.div_ceil(64);

    // Per-block transfer functions: last SlotAddr/SlotDead per slot in the block.
    let mut gen_bits = filled(blocks * words, 0u64, alloc);
    let mut kill_bits = filled(blocks * words, 0u64, alloc);
    let mut at_start = filled(blocks * words, 0u64, alloc);
    let mut at_end = filled(blocks * words, 0u64, alloc);

    for (b, &reachable) in in_poll.iter().enumerate() {
        if !reachable {
            continue;
        }
        let b_u32 = u32::try_from(b).map_err(|_| MachineError::Inner(CoroutineError::TooLarge))?;
        for at in view.block(Block(b_u32)) {
            let op = view.op(at);
            if op != Op::SlotAddr && op != Op::SlotDead {
                continue;
            }
            let Some(&slot_raw) = view.data.get(at) else {
                continue;
            };
            let slot = idx_u32(slot_raw);
            let word = b * words + slot / 64;
            let bit = 1u64 << (slot % 64);
            if let (Some(g), Some(k)) = (gen_bits.get_mut(word), kill_bits.get_mut(word)) {
                if op == Op::SlotDead {
                    *g &= !bit;
                    *k |= bit;
                } else {
                    *g |= bit;
                    *k &= !bit;
                }
            }
        }
    }

    // Least fixed point via bounded iterative worklist (monotone bitset union).
    let mut queued = filled(blocks, false, alloc);
    let mut work = Vec::with_capacity_in(blocks, alloc);
    for b in (0..blocks).rev() {
        if in_poll.get(b).copied().unwrap_or(false)
            && let Some(q) = queued.get_mut(b)
        {
            *q = true;
            work.push(to_u32(b));
        }
    }
    while let Some(b) = work.pop() {
        let b_idx = idx_u32(b);
        if let Some(q) = queued.get_mut(b_idx) {
            *q = false;
        }
        let base = b_idx * words;
        for w in 0..words {
            let g = gen_bits.get(base + w).copied().unwrap_or(0);
            let s = at_start.get(base + w).copied().unwrap_or(0);
            let k = kill_bits.get(base + w).copied().unwrap_or(0);
            if let Some(end_w) = at_end.get_mut(base + w) {
                *end_w = g | (s & !k);
            }
        }
        successors(view, view.terminator(Block(b)), |to, cancel| {
            if cancel {
                return;
            }
            let to_idx = to.index();
            if !in_poll.get(to_idx).copied().unwrap_or(false) {
                return;
            }
            let to_base = to_idx * words;
            let mut grew = false;
            for w in 0..words {
                let out = at_end.get(base + w).copied().unwrap_or(0);
                if let Some(dst) = at_start.get_mut(to_base + w) {
                    grew |= (out & !*dst) != 0;
                    *dst |= out;
                }
            }
            if grew
                && let Some(q) = queued.get_mut(to_idx)
                && !*q
            {
                *q = true;
                work.push(to.0);
            }
        });
    }

    // Check every reachable suspend in deterministic `(point, inst)` order.
    for s in suspends.iter() {
        let base = idx_u32(s.block) * words;
        for w in 0..words {
            let live = at_end.get(base + w).copied().unwrap_or(0);
            if live != 0 {
                let slot = w * 64 + idx_u32(live.trailing_zeros());
                let slot_u32 = u32::try_from(slot).map_err(|_| MachineError::Inner(CoroutineError::TooLarge))?;
                return Err(MachineError::LocalSlotAddrAcrossSuspend {
                    slot: SlotId(slot_u32),
                    point: s.point,
                    inst: s.inst,
                });
            }
        }
    }

    // Also reject any Op::SlotAddr SSA value directly used across a suspend boundary (e.g. a
    // stale pointer value kept across a suspend even after Op::SlotDead).
    check_no_slot_addr_ssa_crossing(view, shape, in_poll, suspends, alloc)
}

/// Checks whether any `Op::SlotAddr` SSA value crosses into a suspend's `resume` or `cancel`
/// region, using a bounded iterative backward walk over CSR predecessors.
fn check_no_slot_addr_ssa_crossing<S: Allocator + Copy>(
    view: &View<'_>,
    shape: MachineShape,
    in_poll: &[bool],
    suspends: &[SuspendAt],
    alloc: S,
) -> Result<(), MachineError> {
    let blocks = view.blocks();
    let mut drop_roots = Vec::with_capacity_in(suspends.len() + 1, alloc);
    if shape.unresumed.index() < blocks {
        drop_roots.push(shape.unresumed.0);
    }
    for s in suspends.iter() {
        drop_roots.push(s.cancel);
    }
    let in_drop = reach(view, &drop_roots, true, alloc);

    let mut block_of = filled(view.len(), NONE, alloc);
    let mut has_slot_addr = false;
    for b in 0..blocks {
        let poll_b = in_poll.get(b).copied().unwrap_or(false);
        let drop_b = in_drop.get(b).copied().unwrap_or(false);
        if !(poll_b || drop_b) {
            continue;
        }
        let b_u32 = u32::try_from(b).map_err(|_| MachineError::Inner(CoroutineError::TooLarge))?;
        for at in view.block(Block(b_u32)) {
            if let Some(slot) = block_of.get_mut(at) {
                *slot = b_u32;
            }
            if poll_b && view.op(at) == Op::SlotAddr {
                has_slot_addr = true;
            }
        }
    }
    if !has_slot_addr {
        return Ok(());
    }

    // Mark every suspend's resume and cancel entry blocks with their index in `suspends`.
    let mut after = filled(blocks, NONE, alloc);
    for (idx, s) in suspends.iter().enumerate() {
        let idx = u32::try_from(idx).map_err(|_| MachineError::Inner(CoroutineError::TooLarge))?;
        if let Some(slot) = after.get_mut(idx_u32(s.resume))
            && *slot == NONE
        {
            *slot = idx;
        }
        if let Some(slot) = after.get_mut(idx_u32(s.cancel))
            && *slot == NONE
        {
            *slot = idx;
        }
    }

    // Build CSR predecessor table over held blocks.
    let mut starts = filled(blocks + 1, 0u32, alloc);
    for b in 0..blocks {
        if !(in_poll.get(b).copied().unwrap_or(false) || in_drop.get(b).copied().unwrap_or(false)) {
            continue;
        }
        let b_u32 = u32::try_from(b).map_err(|_| MachineError::Inner(CoroutineError::TooLarge))?;
        successors(view, view.terminator(Block(b_u32)), |to, _| {
            if let Some(slot) = starts.get_mut(to.index() + 1) {
                *slot += 1;
            }
        });
    }
    for b in 0..blocks {
        let prev = starts.get(b).copied().unwrap_or(0);
        if let Some(next) = starts.get_mut(b + 1) {
            *next += prev;
        }
    }
    let total_preds = idx_u32(starts.get(blocks).copied().unwrap_or(0));
    let mut preds = filled(total_preds, 0u32, alloc);
    let mut cursor = filled(blocks, 0u32, alloc);
    if let Some(prefix) = starts.get(..blocks) {
        cursor.copy_from_slice(prefix);
    }
    for b in 0..blocks {
        if !(in_poll.get(b).copied().unwrap_or(false) || in_drop.get(b).copied().unwrap_or(false)) {
            continue;
        }
        let b_u32 = u32::try_from(b).map_err(|_| MachineError::Inner(CoroutineError::TooLarge))?;
        successors(view, view.terminator(Block(b_u32)), |to, _| {
            let idx = to.index();
            if let Some(cur) = cursor.get_mut(idx) {
                let pos = idx_u32(*cur);
                if let Some(dst) = preds.get_mut(pos) {
                    *dst = b_u32;
                }
                *cur += 1;
            }
        });
    }

    // Collect cross-block uses of `Op::SlotAddr` values.
    let mut uses: Vec<(u32, u32), S> = Vec::new_in(alloc);
    for b in 0..blocks {
        if !(in_poll.get(b).copied().unwrap_or(false) || in_drop.get(b).copied().unwrap_or(false)) {
            continue;
        }
        let b_u32 = u32::try_from(b).map_err(|_| MachineError::Inner(CoroutineError::TooLarge))?;
        for at in view.block(Block(b_u32)) {
            each_value(view, at, |val| {
                let v_idx = idx_u32(val);
                if view.op(v_idx) == Op::SlotAddr
                    && block_of.get(v_idx).copied() != Some(b_u32)
                {
                    uses.push((val, b_u32));
                }
            });
        }
    }
    if uses.is_empty() {
        return Ok(());
    }
    uses.sort_unstable();
    uses.dedup();

    let mut passed = filled(blocks, NONE, alloc);
    let mut work = Vec::with_capacity_in(blocks, alloc);
    let mut i = 0;
    while let Some(&(val, _)) = uses.get(i) {
        let made_in = block_of.get(idx_u32(val)).copied().unwrap_or(NONE);
        work.clear();
        while let Some(&(u_val, use_b)) = uses.get(i) {
            if u_val != val {
                break;
            }
            i += 1;
            if let Some(p) = passed.get_mut(idx_u32(use_b))
                && *p != val
            {
                *p = val;
                work.push(use_b);
            }
        }
        while let Some(b) = work.pop() {
            let b_idx = idx_u32(b);
            let susp_idx = after.get(b_idx).copied().unwrap_or(NONE);
            if susp_idx != NONE
                && let Some(&s) = suspends.get(idx_u32(susp_idx))
            {
                let slot_raw = view.data.get(idx_u32(val)).copied().unwrap_or(0);
                return Err(MachineError::LocalSlotAddrAcrossSuspend {
                    slot: SlotId(slot_raw),
                    point: s.point,
                    inst: s.inst,
                });
            }
            let p_start = idx_u32(starts.get(b_idx).copied().unwrap_or(0));
            let p_end = idx_u32(starts.get(b_idx + 1).copied().unwrap_or(0));
            if let Some(slice) = preds.get(p_start..p_end) {
                for &pred in slice {
                    if pred != made_in
                        && let Some(p) = passed.get_mut(idx_u32(pred))
                        && *p != val
                    {
                        *p = val;
                        work.push(pred);
                    }
                }
            }
        }
    }

    Ok(())
}

/// Extracts all reachable state-to-state edges (`Suspend`, `Return`, `Cancel`) from entry (`None`)
/// and every suspend point (`Some(k)`) using a bounded iterative worklist (zero recursion).
fn extract_edges<S: Allocator + Copy, A: Allocator>(
    view: &View<'_>,
    shape: MachineShape,
    suspends: &[SuspendAt],
    scratch: S,
    out_alloc: A,
) -> Vec<MachineEdge, A> {
    let blocks = view.blocks();
    let mut seen = filled(blocks, false, scratch);
    let mut work = Vec::with_capacity_in(blocks, scratch);
    let mut edges = Vec::new_in(out_alloc);

    // Entry (`None`) step path and unresumed cancel path.
    walk_step_edges(view, 0, None, &mut seen, &mut work, &mut edges);
    walk_cancel_edges(view, shape.unresumed.0, None, &mut seen, &mut work, &mut edges);

    // Each suspend point's resume path and cancel path.
    for s in suspends.iter() {
        walk_step_edges(view, s.resume, Some(s.point), &mut seen, &mut work, &mut edges);
        walk_cancel_edges(view, s.cancel, Some(s.point), &mut seen, &mut work, &mut edges);
    }

    edges.sort_unstable();
    edges.dedup();
    edges
}

fn walk_step_edges<S: Allocator, A: Allocator>(
    view: &View<'_>,
    start_block: u32,
    from_point: Option<u32>,
    seen: &mut [bool],
    work: &mut Vec<u32, S>,
    edges: &mut Vec<MachineEdge, A>,
) {
    seen.fill(false);
    work.clear();
    let start_idx = idx_u32(start_block);
    if start_idx >= view.blocks() {
        return;
    }
    let Some(start_slot) = seen.get_mut(start_idx) else {
        return;
    };
    *start_slot = true;
    work.push(start_block);

    while let Some(b) = work.pop() {
        let term = view.terminator(Block(b));
        match view.op(term) {
            Op::Suspend => {
                let mut o = view.operands(term);
                let to_point = o.imm();
                edges.push(MachineEdge {
                    from_point,
                    to_point: Some(to_point),
                    kind: MachineEdgeKind::Suspend,
                });
            }
            Op::Return => {
                edges.push(MachineEdge {
                    from_point,
                    to_point: None,
                    kind: MachineEdgeKind::Return,
                });
            }
            _ => {
                successors(view, term, |to, cancel| {
                    let idx = to.index();
                    if !cancel
                        && let Some(slot) = seen.get_mut(idx)
                        && !*slot
                    {
                        *slot = true;
                        work.push(to.0);
                    }
                });
            }
        }
    }
}

fn walk_cancel_edges<S: Allocator, A: Allocator>(
    view: &View<'_>,
    start_block: u32,
    from_point: Option<u32>,
    seen: &mut [bool],
    work: &mut Vec<u32, S>,
    edges: &mut Vec<MachineEdge, A>,
) {
    seen.fill(false);
    work.clear();
    let start_idx = idx_u32(start_block);
    if start_idx >= view.blocks() {
        return;
    }
    let Some(start_slot) = seen.get_mut(start_idx) else {
        return;
    };
    *start_slot = true;
    work.push(start_block);

    while let Some(b) = work.pop() {
        let term = view.terminator(Block(b));
        match view.op(term) {
            Op::Cancelled => {
                edges.push(MachineEdge {
                    from_point,
                    to_point: None,
                    kind: MachineEdgeKind::Cancel,
                });
            }
            _ => {
                successors(view, term, |to, _| {
                    let idx = to.index();
                    if let Some(slot) = seen.get_mut(idx)
                        && !*slot
                    {
                        *slot = true;
                        work.push(to.0);
                    }
                });
            }
        }
    }
}

#[cfg(test)]
#[path = "coroutine_machine_tests.rs"]
mod tests;
