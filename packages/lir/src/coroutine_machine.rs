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

use blaze_own::{Alloc, DropWith, Erased, cap, replace_linear};
use crate::{GuardedVec, guard_vec};

use crate::{
    Block, Func, Op, Scalar, Ty, Value, View,
    coroutine::{CoroutineError, OwnedLayout, Panics, Plant, Saved, Shape, Split, StateLayout, SuspendPointId, index_word, reach, successors, try_filled, try_scratch_vec},
    func::{NONE, SlotId},
};

pub use crate::coroutine::SuspendPointId as DurableSuspendPointId;

/// Proof that a lowered `.do` coroutine [`StateLayout`] is safe to hibernate and resume across
/// process restarts / scale-to-zero (rule 74 `verify-once`):
///
/// 1. Zero pinned stack slots (`Saved::Slot`) in the state layout.
/// 2. Zero raw pointer (`Ty::PTR`, address-spaced pointers, or pointer vectors) or opaque GPU
///    resource handle SSA values live across any suspension point.
/// 3. Zero ephemeral `Handle<'io, K>` values crossing suspension boundaries.
/// 4. Every reachable suspend point carries exactly one unique [`SuspendPointId`].
///    Tenant certification also verifies the stamps against the attested function identity.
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
    /// No scratch storage was available to check for duplicate IDs.
    StampAllocation(blaze_own::AllocFailure),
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
    /// A stamp exists beyond the last reachable suspend point.
    ExtraSuspendPointId { point: u32 },
    /// The stamp does not match the function identity, ordinal and current layout.
    MismatchedSuspendPointId { point: u32, expected: SuspendPointId, actual: SuspendPointId },
    /// Two suspend points share the same [`SuspendPointId`].
    DuplicateSuspendPointId { point: u32, id: SuspendPointId },
}

impl fmt::Display for DurableViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DurableViolation::StampAllocation(error) => write!(f, "checking suspend point IDs: {error}"),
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
            DurableViolation::ExtraSuspendPointId { point } => write!(
                f,
                "unexpected SuspendPointId stamp at ordinal {point}"
            ),
            DurableViolation::MismatchedSuspendPointId { point, expected, actual } => write!(
                f,
                "suspend point {point} has stamp {actual}, expected {expected}"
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
/// values, and unique [`SuspendPointId`] stamps for every reachable suspend point.
pub fn check_durable_frame(
    layout: &StateLayout,
    alloc: Alloc<'_>,
) -> Result<DurableFrameProof, DurableViolation> {
    check_durable_frame_with_handles(layout, 0, alloc)
}

/// [`check_durable_frame`] additionally enforcing that `ephemeral_handles_across_suspend == 0`
/// (from front-end `Handle<'io, K>` liveness analysis).
pub fn check_durable_frame_with_handles(
    layout: &StateLayout,
    ephemeral_handles_across_suspend: u32,
    alloc: Alloc<'_>,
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
    // Keep the layout in dense point order. Sorting a scratch copy by (id, point)
    // puts equal stamps together and preserves the earliest duplicate diagnostic.
    let ids = &layout.suspend_point_ids;
    let points = crate::index(layout.points);
    if ids.len() < points {
        return Err(DurableViolation::MissingSuspendPointId { point: to_u32(ids.len()) });
    }
    if ids.len() > points {
        return Err(DurableViolation::ExtraSuspendPointId { point: layout.points });
    }
    let mut stamps = guard_vec(cap::Vec::new(), alloc);
    stamps.try_reserve_exact(points).map_err(DurableViolation::StampAllocation)?;
    for (point, &id) in (0..layout.points).zip(ids.iter()) {
        stamps.push((id, point));
    }
    stamps.sort_unstable();
    if let Some((id, point)) = stamps
        .iter()
        .zip(stamps.iter().skip(1))
        .filter_map(|(a, b)| (a.0 == b.0).then_some(*b))
        .min_by_key(|&(_, point)| point)
    {
        return Err(DurableViolation::DuplicateSuspendPointId { point, id });
    }
    Ok(DurableFrameProof {
        state_bytes: layout.size,
        points: layout.points,
        fields_checked: u32::try_from(layout.fields.len()).unwrap_or(u32::MAX),
        layout_digest: layout.layout_digest(),
    })
}

/// Check frame safety and bind every stamp to the attested function and current layout.
pub(crate) fn check_durable_frame_for_fn(
    layout: &StateLayout,
    fn_identity: blaze_ids::ContentId,
    ephemeral_handles_across_suspend: u32,
    alloc: Alloc<'_>,
) -> Result<DurableFrameProof, DurableViolation> {
    let proof = check_durable_frame_with_handles(layout, ephemeral_handles_across_suspend, alloc)?;
    for (point, &actual) in (0..layout.points).zip(layout.suspend_point_ids.iter()) {
        let expected = SuspendPointId::derive(fn_identity, point, proof.layout_digest());
        if actual != expected {
            return Err(DurableViolation::MismatchedSuspendPointId { point, expected, actual });
        }
    }
    Ok(proof)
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
/// Point numbers are dense ranks in increasing source ordinal order, as in [`StateLayout`].
/// `from_point == None` denotes the entry (`Unresumed`) state; `Some(k)` denotes suspend point `k`.
/// `to_point == Some(j)` for `Suspend` edges and `None` for terminal `Return` / `Cancel` edges.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MachineEdge {
    pub from_point: Option<u32>,
    pub to_point: Option<u32>,
    pub kind: MachineEdgeKind,
}

/// Exact CFG/transition summary of the lowered zero-`Pin` machine states.
#[derive(Debug)]
pub struct MachineGraphSummary {
    pub points: u32,
    pub state_size: u32,
    pub state_align: u8,
    pub zero_pin_proven: bool,
    pub edges: cap::Vec<MachineEdge>,
}

impl DropWith<Alloc<'_>> for MachineGraphSummary {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.edges.drop_with(alloc);
    }
}

impl MachineGraphSummary {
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
#[derive(Debug)]
pub struct MachineSplit<A: Allocator> {
    split: Split<A>,
    graph: MachineGraphSummary,
}

impl<A: Allocator> MachineSplit<A> {
    pub fn step(&self) -> &Func<A> {
        self.split.poll()
    }

    pub fn on_cancel(&self) -> &Func<A> {
        self.split.drop_fn()
    }

    pub fn layout(&self) -> &StateLayout {
        self.split.layout()
    }

    pub fn graph(&self) -> &MachineGraphSummary {
        &self.graph
    }

    pub fn into_parts(mut self) -> (Func<A>, Func<A>, OwnedLayout<A>)
    where
        A: Copy,
    {
        self.free_graph();
        self.split.take_parts()
    }

    fn free_graph(&mut self) {
        let arena = Erased::new(self.split.poll().allocator());
        let empty = MachineGraphSummary {
            points: self.graph.points,
            state_size: self.graph.state_size,
            state_align: self.graph.state_align,
            zero_pin_proven: self.graph.zero_pin_proven,
            edges: cap::Vec::new(),
        };
        replace_linear(&mut self.graph, empty).drop_with(arena.handle());
    }
}

impl<A: Allocator> Drop for MachineSplit<A> {
    fn drop(&mut self) {
        self.free_graph();
    }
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
    if split.layout().size > max && plant != MachinePlant::SkipStateSizeCheck {
        let largest_field_size = split
            .layout()
            .fields
            .iter()
            .map(|f| f.size)
            .max()
            .unwrap_or(0)
            .max(shape.prefix_size);
        return Err(MachineError::StateSizeExceeded {
            actual: split.layout().size,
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
    split.split.restamp(fn_identity)?;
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

    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let in_poll = reach(&body, &[0], false, scratch)?;
    let suspends = collect_suspends(&body, &in_poll, scratch)?;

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
    let roots = suspends.len().checked_add(1).ok_or(CoroutineError::TooLarge)?;
    let mut drop_roots = try_scratch_vec(roots, scratch)?;
    drop_roots.push(shape.unresumed.0);
    for s in suspends.iter() {
        drop_roots.push(s.cancel);
    }
    let in_drop = reach(&body, &drop_roots, true, scratch)?;
    for b in 0..body.blocks() {
        if *in_poll.get(b).ok_or(CoroutineError::TooLarge)? || *in_drop.get(b).ok_or(CoroutineError::TooLarge)? {
            continue;
        }
        let b_u32 = index_word(b)?;
        let term = body.terminator(Block(b_u32));
        if body.op(term) == Op::Suspend {
            let mut o = body.operands(term);
            let point = o.imm();
            return Err(MachineError::UnreachableResume { point });
        }
    }

    // 4. Extract exact state-to-state transition graph via bounded iterative CFG walks.
    let graph_arena = Erased::new(split.poll().allocator());
    let edges = extract_edges(&body, shape, &suspends, graph_arena.handle())?;
    let graph = MachineGraphSummary {
        points: split.layout().points,
        state_size: split.layout().size,
        state_align: split.layout().align,
        zero_pin_proven: plant != MachinePlant::AllowEscapedSlotAddr,
        edges,
    };

    Ok(MachineSplit { split, graph })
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

/// Collects all `Op::Suspend` terminators in `in_poll`, sorted deterministically by `(point, inst)`.
fn collect_suspends<'s>(
    view: &View<'_>,
    in_poll: &[bool],
    alloc: Alloc<'s>,
) -> Result<GuardedVec<'s, SuspendAt>, CoroutineError> {
    let mut suspends = guard_vec(cap::Vec::new(), alloc);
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
            let suspend = SuspendAt { point, inst: to_u32(term), block: b_u32, resume, cancel };
            suspends.try_push(suspend).map_err(|e| CoroutineError::Allocation(e.why))?;
        }
    }
    suspends.sort_unstable_by_key(|s| (s.point, s.inst));
    Ok(suspends)
}

/// Enforces the zero-`Pin` invariant on `view`:
///
/// 1. Exact forward may-dataflow over `in_poll` blocks tracking `Op::SlotAddr` (gen) and
///    `Op::SlotDead` (kill): if any slot bit is set at the end of a suspending block, its address
///    was taken without an intervening `Op::SlotDead` on some path reaching that `Op::Suspend`.
/// 2. Backward SSA-crossing check for `Op::SlotAddr` values: rejects any `Op::SlotAddr` value
///    whose SSA result is referenced in a block past a `Suspend` (even if `Op::SlotDead` was
///    emitted beforehand).
fn check_no_slot_addr_across_suspend<'s>(
    view: &View<'_>,
    shape: MachineShape,
    in_poll: &[bool],
    suspends: &[SuspendAt],
    alloc: Alloc<'s>,
) -> Result<(), MachineError> {
    let slots = view.slots.len();
    if suspends.is_empty() || slots == 0 {
        return Ok(());
    }
    let blocks = view.blocks();
    let words = crate::arith::ceil_div_usize(slots, 64);

    // Use the same per-matrix byte limit as coroutine slot overlap analysis.
    let cells = crate::coroutine::matrix_words(blocks, words)?;

    // Per-block transfer functions: last SlotAddr/SlotDead per slot in the block.
    let mut gen_bits = try_filled(cells, 0u64, alloc)?;
    let mut kill_bits = try_filled(cells, 0u64, alloc)?;
    let mut at_start = try_filled(cells, 0u64, alloc)?;
    let mut at_end = try_filled(cells, 0u64, alloc)?;

    for (b, &reachable) in in_poll.iter().enumerate() {
        if !reachable {
            continue;
        }
        let b_u32 = index_word(b)?;
        for at in view.block(Block(b_u32)) {
            let op = view.op(at);
            if op != Op::SlotAddr && op != Op::SlotDead {
                continue;
            }
            let slot_raw = *view.data.get(at).ok_or(CoroutineError::TooLarge)?;
            let slot = crate::index(slot_raw);
            if slot >= slots {
                return Err(CoroutineError::SlotName { slot: slot_raw }.into());
            }
            let word = b * words + slot / 64;
            let bit = 1u64 << (slot % 64);
            let g = gen_bits.get_mut(word).ok_or(CoroutineError::TooLarge)?;
            let k = kill_bits.get_mut(word).ok_or(CoroutineError::TooLarge)?;
            if op == Op::SlotDead {
                *g &= !bit;
                *k |= bit;
            } else {
                *g |= bit;
                *k &= !bit;
            }
        }
    }

    // Least fixed point via bounded iterative worklist (monotone bitset union).
    let mut queued = try_filled(blocks, false, alloc)?;
    let mut work = try_scratch_vec(blocks, alloc)?;
    for (b, &reachable) in in_poll.iter().enumerate().rev() {
        if reachable {
            *queued.get_mut(b).ok_or(CoroutineError::TooLarge)? = true;
            work.push(to_u32(b));
        }
    }
    while let Some(b) = work.pop() {
        let b_idx = crate::index(b);
        *queued.get_mut(b_idx).ok_or(CoroutineError::TooLarge)? = false;
        let base = b_idx * words;
        for w in 0..words {
            let g = *gen_bits.get(base + w).ok_or(CoroutineError::TooLarge)?;
            let s = *at_start.get(base + w).ok_or(CoroutineError::TooLarge)?;
            let k = *kill_bits.get(base + w).ok_or(CoroutineError::TooLarge)?;
            *at_end.get_mut(base + w).ok_or(CoroutineError::TooLarge)? = g | (s & !k);
        }
        let output = at_end.get(base..base + words).ok_or(CoroutineError::TooLarge)?;
        let mut valid = Some(());
        successors(view, view.terminator(Block(b)), |to, cancel| {
            if cancel {
                return;
            }
            valid = valid.and_then(|()| {
                let to_idx = to.index();
                if !*in_poll.get(to_idx)? {
                    return Some(());
                }
                let queued = queued.get_mut(to_idx)?;
                let to_base = to_idx * words;
                let input = at_start.get_mut(to_base..to_base + words)?;
                let mut grew = false;
                for (dst, &out) in input.iter_mut().zip(output) {
                    grew |= (out & !*dst) != 0;
                    *dst |= out;
                }
                if grew && !*queued {
                    *queued = true;
                    work.push(to.0);
                }
                Some(())
            });
        })?;
        valid.ok_or(CoroutineError::TooLarge)?;
    }

    // Check every reachable suspend in deterministic `(point, inst)` order.
    for s in suspends.iter() {
        let base = crate::index(s.block) * words;
        for w in 0..words {
            let live = *at_end.get(base + w).ok_or(CoroutineError::TooLarge)?;
            if live != 0 {
                let slot = w * 64 + crate::index(live.trailing_zeros());
                let slot_u32 = index_word(slot)?;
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
fn check_no_slot_addr_ssa_crossing<'s>(
    view: &View<'_>,
    shape: MachineShape,
    in_poll: &[bool],
    suspends: &[SuspendAt],
    alloc: Alloc<'s>,
) -> Result<(), MachineError> {
    let blocks = view.blocks();
    let roots = suspends.len().checked_add(1).ok_or(CoroutineError::TooLarge)?;
    let mut drop_roots = try_scratch_vec(roots, alloc)?;
    if shape.unresumed.index() < blocks {
        drop_roots.push(shape.unresumed.0);
    }
    for s in suspends.iter() {
        drop_roots.push(s.cancel);
    }
    let in_drop = reach(view, &drop_roots, true, alloc)?;

    let mut block_of = try_filled(view.len(), NONE, alloc)?;
    let mut has_slot_addr = false;
    for b in 0..blocks {
        let poll_b = *in_poll.get(b).ok_or(CoroutineError::TooLarge)?;
        let drop_b = *in_drop.get(b).ok_or(CoroutineError::TooLarge)?;
        if !(poll_b || drop_b) {
            continue;
        }
        let b_u32 = index_word(b)?;
        for at in view.block(Block(b_u32)) {
            *block_of.get_mut(at).ok_or(CoroutineError::TooLarge)? = b_u32;
            if poll_b && view.op(at) == Op::SlotAddr {
                has_slot_addr = true;
            }
        }
    }
    if !has_slot_addr {
        return Ok(());
    }

    // Associate shared resume and cancel entries with their first suspension.
    let mut after = try_filled(blocks, None::<&SuspendAt>, alloc)?;
    for s in suspends {
        for block in [s.resume, s.cancel] {
            let _ = after.get_mut(crate::index(block)).ok_or(CoroutineError::TooLarge)?.get_or_insert(s);
        }
    }

    // Build CSR predecessor table over held blocks.
    let mut starts = try_filled(blocks.checked_add(1).ok_or(CoroutineError::TooLarge)?, 0u32, alloc)?;
    for b in 0..blocks {
        if !(*in_poll.get(b).ok_or(CoroutineError::TooLarge)? || *in_drop.get(b).ok_or(CoroutineError::TooLarge)?) {
            continue;
        }
        let b_u32 = index_word(b)?;
        let mut valid = Some(());
        successors(view, view.terminator(Block(b_u32)), |to, _| {
            valid = valid.and_then(|()| {
                let slot = starts.get_mut(to.index().checked_add(1)?)?;
                *slot = slot.checked_add(1)?;
                Some(())
            });
        })?;
        valid.ok_or(CoroutineError::TooLarge)?;
    }
    let mut total = 0u32;
    for count in starts.iter_mut() {
        total = total.checked_add(*count).ok_or(CoroutineError::TooLarge)?;
        *count = total;
    }
    let total_preds = crate::index(total);
    let mut preds = try_filled(total_preds, 0u32, alloc)?;
    let mut cursor = try_filled(blocks, 0u32, alloc)?;
    cursor.copy_from_slice(starts.get(..blocks).ok_or(CoroutineError::TooLarge)?);
    for b in 0..blocks {
        if !(*in_poll.get(b).ok_or(CoroutineError::TooLarge)? || *in_drop.get(b).ok_or(CoroutineError::TooLarge)?) {
            continue;
        }
        let b_u32 = index_word(b)?;
        let mut valid = Some(());
        successors(view, view.terminator(Block(b_u32)), |to, _| {
            valid = valid.and_then(|()| {
                let cur = cursor.get_mut(to.index())?;
                *preds.get_mut(crate::index(*cur))? = b_u32;
                *cur = cur.checked_add(1)?;
                Some(())
            });
        })?;
        valid.ok_or(CoroutineError::TooLarge)?;
    }

    // Collect cross-block uses of `Op::SlotAddr` values.
    let mut uses: GuardedVec<'s, (u32, u32)> = guard_vec(cap::Vec::new(), alloc);
    for b in 0..blocks {
        if !(*in_poll.get(b).ok_or(CoroutineError::TooLarge)? || *in_drop.get(b).ok_or(CoroutineError::TooLarge)?) {
            continue;
        }
        let b_u32 = index_word(b)?;
        for at in view.block(Block(b_u32)) {
            let mut result = Ok(());
            view.try_each_value(at, |val| {
                let v_idx = crate::index(val);
                if result.is_ok() && view.op(v_idx) == Op::SlotAddr
                    && block_of.get(v_idx).copied() != Some(b_u32)
                {
                    result = uses.try_push((val, b_u32)).map_err(|e| CoroutineError::Allocation(e.why));
                }
            }).ok_or(CoroutineError::TooLarge)?;
            result?;
        }
    }
    if uses.is_empty() {
        return Ok(());
    }
    uses.sort_unstable();
    uses.dedup();

    let mut passed = try_filled(blocks, NONE, alloc)?;
    let mut work = try_scratch_vec(blocks, alloc)?;
    let mut i = 0;
    while let Some(&(val, _)) = uses.get(i) {
        let made_in = *block_of.get(crate::index(val)).ok_or(CoroutineError::TooLarge)?;
        work.clear();
        while let Some(&(u_val, use_b)) = uses.get(i) {
            if u_val != val {
                break;
            }
            i += 1;
            let mark = passed.get_mut(crate::index(use_b)).ok_or(CoroutineError::TooLarge)?;
            if *mark != val {
                *mark = val;
                work.push(use_b);
            }
        }
        while let Some(b) = work.pop() {
            let b_idx = crate::index(b);
            if let Some(s) = *after.get(b_idx).ok_or(CoroutineError::TooLarge)? {
                let slot_raw = *view.data.get(crate::index(val)).ok_or(CoroutineError::TooLarge)?;
                return Err(MachineError::LocalSlotAddrAcrossSuspend {
                    slot: SlotId(slot_raw),
                    point: s.point,
                    inst: s.inst,
                });
            }
            let p_start = crate::index(*starts.get(b_idx).ok_or(CoroutineError::TooLarge)?);
            let p_end = crate::index(*starts.get(b_idx + 1).ok_or(CoroutineError::TooLarge)?);
            for &pred in preds.get(p_start..p_end).ok_or(CoroutineError::TooLarge)? {
                let mark = passed.get_mut(crate::index(pred)).ok_or(CoroutineError::TooLarge)?;
                if pred != made_in && *mark != val {
                    *mark = val;
                    work.push(pred);
                }
            }
        }
    }

    Ok(())
}

/// Extracts all reachable state-to-state edges (`Suspend`, `Return`, `Cancel`) from entry (`None`)
/// and every suspend point (`Some(k)`) using a bounded iterative worklist (zero recursion).
fn extract_edges(
    view: &View<'_>,
    shape: MachineShape,
    suspends: &[SuspendAt],
    scratch: Alloc<'_>,
) -> Result<cap::Vec<MachineEdge>, CoroutineError> {
    let blocks = view.blocks();
    let mut seen = try_filled(blocks, false, scratch)?;
    let mut work = try_scratch_vec(blocks, scratch)?;
    let mut edges = guard_vec(cap::Vec::new(), scratch);

    // A suspend's point number is its rank in the sorted list. Resolve it once per block,
    // including when several states can step to the same suspension.
    // A representable count keeps every zero-based rank strictly below NONE.
    index_word(suspends.len())?;
    let mut point_at = try_filled(blocks, NONE, scratch)?;
    for (rank, s) in suspends.iter().enumerate() {
        *point_at.get_mut(crate::index(s.block)).ok_or(CoroutineError::TooLarge)? = index_word(rank)?;
    }
    let mut visit = |from, resume, cancel| {
        walk_edges(view, resume, from, Path::Step(&point_at), &mut seen, &mut work, &mut edges)?;
        walk_edges(view, cancel, from, Path::Cancel, &mut seen, &mut work, &mut edges)
    };
    visit(None, 0, shape.unresumed.0)?;
    for (rank, s) in suspends.iter().enumerate() {
        visit(Some(index_word(rank)?), s.resume, s.cancel)?;
    }

    edges.sort_unstable();
    edges.dedup();
    Ok(edges.into_inner())
}

#[derive(Clone, Copy)]
enum Path<'a> {
    Step(&'a [u32]),
    Cancel,
}

fn walk_edges(
    view: &View<'_>,
    start_block: u32,
    from_point: Option<u32>,
    path: Path<'_>,
    seen: &mut [bool],
    work: &mut GuardedVec<'_, u32>,
    edges: &mut GuardedVec<'_, MachineEdge>,
) -> Result<(), CoroutineError> {
    // All roots and successors have already passed verification. Keep the visited
    // blocks in the queue so reset work is proportional to this state's walk.
    *seen.get_mut(crate::index(start_block)).ok_or(CoroutineError::TooLarge)? = true;
    work.push(start_block);
    let mut cursor = 0;
    while let Some(&b) = work.get(cursor) {
        cursor += 1;
        let term = view.terminator(Block(b));
        let edge = match path {
            Path::Step(point_at) => {
                let point = *point_at.get(crate::index(b)).ok_or(CoroutineError::TooLarge)?;
                if point != NONE {
                    Some((MachineEdgeKind::Suspend, Some(point)))
                } else if view.op(term) == Op::Return {
                    Some((MachineEdgeKind::Return, None))
                } else {
                    None
                }
            }
            Path::Cancel => {
                (view.op(term) == Op::Cancelled).then_some((MachineEdgeKind::Cancel, None))
            }
        };
        if let Some((kind, to_point)) = edge {
            edges.try_push(MachineEdge { from_point, to_point, kind }).map_err(|e| CoroutineError::Allocation(e.why))?;
        } else {
            let mut valid = true;
            successors(view, term, |to, cancel| {
                if cancel && matches!(path, Path::Step(_)) {
                    return;
                }
                let Some(mark) = seen.get_mut(to.index()) else {
                    valid = false;
                    return;
                };
                if !*mark {
                    *mark = true;
                    work.push(to.0);
                }
            })?;
            if !valid {
                return Err(CoroutineError::TooLarge);
            }
        }
    }
    for &block in work.iter() {
        *seen.get_mut(crate::index(block)).ok_or(CoroutineError::TooLarge)? = false;
    }
    work.clear();
    Ok(())
}

#[cfg(test)]
#[path = "coroutine_machine_tests.rs"]
mod tests;
