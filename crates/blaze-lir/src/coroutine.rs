//! The coroutine pass (decision D73; docs/plan/design/coroutines.md): one body with
//! `suspend`s in, the state's layout and two ordinary functions out.
//!
//! # In
//!
//! The builder builds an `async` body as an ordinary function. Its entry parameters are what
//! every poll passes (the return pointer if there is one, the pinned state pointer, the task
//! context), its returns are `Poll<T>`'s, and each `.await` ends a block in
//! [`Op::Suspend`]: the point's number, the block the next poll goes on at, the block the
//! state's drop goes on at, and the `Poll::Pending` this poll returns. A cancel path ends in
//! [`Op::Cancelled`]. The upvars are not slots: they are the first [`Shape::prefix_size`] bytes
//! of the state, read through the state pointer as a closure reads its environment, and
//! [`Shape::unresumed`] is the block that drops them (the cancel path of a state never
//! polled).
//!
//! # What is kept in the state
//!
//! - **A stack slot** is kept when, at some `suspend`, its address may have been taken and its
//!   storage not ended: a forward may-analysis whose facts are made by `slot_addr` and
//!   `slot_live` and ended by `slot_dead`. It is sound because a slot's bytes are reached only
//!   through an address made by `slot_addr`: if no such address was made since the slot's last
//!   `slot_dead` on any path to a suspend, nothing made before the suspend can read or write
//!   the slot after it without touching dead storage, and an address made after it is of the
//!   new poll's frame, whose bytes that poll writes before it reads. It is coarse (an address
//!   taken once keeps the slot to its `slot_dead`, and the builder writes none today); exact
//!   liveness of the bytes can only keep fewer.
//! - **A kept slot's home never changes** (the design's D3): every `slot_addr` of it is the
//!   state pointer plus the slot's offset, from its first write, so a pointer into it made
//!   before a suspend is good after it. That needs the state not to move once polled: what
//!   `Pin<&mut State>` promises.
//! - **A value** is kept when it is live into the resume or the cancel block of some
//!   `suspend`. It is stored to its field once, where it is made, and loaded where it is used
//!   in any block but the one that makes it. So no value is carried in a register across a
//!   poll, no block needs a new parameter, and the ordinary dominance rule holds in both
//!   outputs. A constant, a function's or a datum's address and the address of a kept slot are
//!   made again at the use instead of stored. A value of the entry block's parameters is never
//!   kept: each poll passes its own (the task context is "the current task context" of each
//!   poll).
//!
//! # Out
//!
//! The state ([`StateLayout`]): the upvars' bytes first, then the kept slots, two of them
//! sharing bytes when no point of the body has both storage-live (coroutine_overlap.rs; the
//! design's D8), then the kept values, two of them sharing bytes when their spill-to-reload
//! live ranges do not interfere (`simplify::coro_opt::pack_coroutine_frame_colored_for`),
//! then the tag. Number reachable suspends densely in sorted source-point order.
//! `Unresumed` is 0, `Returned` 1, `Panicked` 2, and point `k` is `3 + k`, in the
//! narrowest of `i8`, `i16`, `i32`.
//!
//! `poll`, of the body's signature: its entry block loads the tag and switches: 0 to the body's
//! start, `3 + k` to point `k`'s resume block, anything else to a trap (the library's "`async
//! fn` resumed after completion"). A `suspend` is "store the tag, return its values"; a
//! `return` is "store `Returned`, return".
//!
//! `drop`, taking the state pointer alone: a switch on the tag: 0 to [`Shape::unresumed`],
//! `3 + k` to point `k`'s cancel block, 1 and 2 to a return, anything else to a trap. A
//! `cancelled` is its return.
//!
//! Both are checked by the ordinary verifier: there is no "pass done" flag.
//!
//! # Refused by name
//!
//! A `catch` landing block (`catch_unwind`), `asm_br` and tail calls in a coroutine body; a
//! suspend in a cleanup path (coroutine_unwind.rs: unwinding through a poll, the `Panicked`
//! tag stored before each `resume`); a cancel path that suspends, returns, or uses a poll's
//! parameter other than the
//! state; a resume path that reaches `cancelled`; a compound, scalable or bit-vector value
//! live across a suspend.
//!
//! Owed: debug rows of kept slots (a `VarRec` names a slot; a kept local needs "the state
//! plus an offset"), so the outputs drop them.

use blaze_own::{Alloc, DropWith, Erased, LinearGuard, cap, replace_linear};
use crate::{GuardedVec, guard_vec};
use core::alloc::Allocator;
use core::fmt;

use crate::{
    Block, Func, Op, Ty, Value, View,
    func::{BlockKind, Ext, NONE, ParamKind, ParamRec, SigRec, SlotId},
    op::{CallKind, ConstKind, Field, Layout, RewriteSink, rewrite_fields},
    ty::Form,
    VerifyError, verify,
};

#[path = "coroutine_unwind.rs"]
mod unwind;
pub use unwind::{Panics, split_with};

#[path = "coroutine_overlap.rs"]
mod overlap;

#[path = "coroutine_region.rs"]
mod region;
pub use region::{Region, SlotName, split_in};

/// The tag of a state never polled.
pub const UNRESUMED: u32 = 0;
/// The tag of a state whose body returned.
pub const RETURNED: u32 = 1;
/// The tag of a state whose poll unwound: stored before every `resume` (coroutine_unwind.rs).
pub const PANICKED: u32 = 2;
/// The tag of point 0; point `k` is `FIRST_POINT + k`.
pub const FIRST_POINT: u32 = 3;

/// `poll`'s trap code for a state that is `Returned` or `Panicked`: the library's
/// `panic_const_async_fn_resumed`, "`async fn` resumed after completion", until the builder
/// passes the panic's block in.
pub const RESUMED_TRAP: u32 = 0xfe10;
/// The trap code of a tag that names no state, in `poll` and in `drop`.
pub const TAG_TRAP: u32 = 0xfe11;

/// What the builder says of a body beside its LIR.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shape {
    /// Which entry parameter is the state pointer, a `ptr`.
    pub state_param: u32,
    /// The bytes the state starts with: the upvars, laid out by the builder.
    pub prefix_size: u32,
    /// The log2 of their alignment.
    pub prefix_align: u8,
    /// The block that drops the upvars, ending in `cancelled`: where the state's drop goes
    /// when the state was never polled. No edge of the body leads to it.
    pub unresumed: Block,
}

/// Deterministic identity of one durable coroutine suspension point, hashed via BLAKE3 from
/// item-relative function identity + suspend ordinal + field layout (never memory addresses;
/// rules 21 & 25).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
#[repr(transparent)]
pub struct SuspendPointId(pub u64);

// The canonical digest uses the low four little-endian bytes of each column length.
fn length_bytes(len: usize) -> [u8; 4] {
    crate::low32(len).to_le_bytes()
}

pub(super) fn index_word(index: usize) -> Result<u32, CoroutineError> {
    match u32::try_from(index) {
        Ok(word) => Ok(word),
        Err(_) => Err(CoroutineError::TooLarge),
    }
}

impl SuspendPointId {
    /// Derives a deterministic `SuspendPointId` from `fn_identity`, suspend `ordinal`, and
    /// `layout_digest` under the domain `"blaze serverless suspend point v1"`.
    pub fn derive(
        fn_identity: blaze_ids::ContentId,
        ordinal: u32,
        layout_digest: blaze_ids::ContentId,
    ) -> Self {
        let mut hasher = blaze_ids::Hasher::new("blaze serverless suspend point v1");
        hasher.id(&fn_identity);
        hasher.update(&ordinal.to_le_bytes());
        hasher.id(&layout_digest);
        let digest = hasher.finish();
        let [a, b, c, d, e, f, g, h, ..] = digest.0;
        Self(u64::from_le_bytes([a, b, c, d, e, f, g, h]))
    }
}

impl fmt::Display for SuspendPointId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "sp#{:016x}", self.0)
    }
}

/// What a field of the state holds, by its name in the body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Saved {
    Slot(SlotId),
    Value(Value),
}

/// A field of the state past the upvars.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StateField {
    pub what: Saved,
    pub offset: u32,
    pub size: u32,
    /// The log2 of its alignment.
    pub align: u8,
    /// The LIR type of a saved SSA value (`Ty::NONE` for an untyped `Saved::Slot`).
    pub ty: Ty,
}

/// The state's layout: what the seam's `LayoutFacts::coroutine` answers from.
#[derive(Debug)]
pub struct StateLayout {
    pub size: u32,
    /// The log2 of its alignment.
    pub align: u8,
    pub tag_offset: u32,
    /// `i8`, `i16` or `i32`.
    pub tag_ty: Ty,
    /// Number of reachable suspends. Their dense ordinals are ranks in source-point order.
    pub points: u32,
    /// The kept slots and values, in offset order.
    pub fields: cap::Vec<StateField>,
    /// Deterministic `SuspendPointId(u64)` stamped for each suspend ordinal `0..points`.
    pub suspend_point_ids: cap::Vec<SuspendPointId>,
}

impl DropWith<Alloc<'_>> for StateLayout {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.suspend_point_ids.drop_with(alloc);
        self.fields.drop_with(alloc);
    }
}

impl StateLayout {
    fn empty(&self) -> Self {
        Self {
            size: self.size,
            align: self.align,
            tag_offset: self.tag_offset,
            tag_ty: self.tag_ty,
            points: self.points,
            fields: cap::Vec::new(),
            suspend_point_ids: cap::Vec::new(),
        }
    }

    /// Deterministic BLAKE3 digest of this layout's structural shape and field types (item-relative,
    /// independent of host memory addresses).
    pub fn layout_digest(&self) -> blaze_ids::ContentId {
        let mut h = blaze_ids::Hasher::new("blaze serverless state layout v1");
        h.update(&self.size.to_le_bytes());
        h.update(&[self.align]);
        h.update(&self.tag_offset.to_le_bytes());
        h.update(&self.tag_ty.0.to_le_bytes());
        h.update(&self.points.to_le_bytes());
        h.update(&length_bytes(self.fields.len()));
        for f in self.fields.iter() {
            let kind_tag: u8 = match f.what {
                Saved::Slot(_) => 0,
                Saved::Value(_) => 1,
            };
            h.update(&[kind_tag]);
            h.update(&f.offset.to_le_bytes());
            h.update(&f.size.to_le_bytes());
            h.update(&[f.align]);
            h.update(&f.ty.0.to_le_bytes());
        }
        h.finish()
    }

    /// Deterministically stamps `suspend_point_ids` for all ordinals `0..self.points` from
    /// `fn_identity` and this layout's structural digest.
    /// Refuse tables exceeding 64 MiB or the allocator's capacity.
    pub(crate) fn stamp_suspend_point_ids(
        &mut self,
        fn_identity: blaze_ids::ContentId,
        alloc: Alloc<'_>,
    ) -> Result<(), CoroutineError> {
        self.suspend_point_ids.clear();
        let points = crate::index(self.points);
        if points > MAX_TABLE_BYTES / core::mem::size_of::<SuspendPointId>() {
            return Err(CoroutineError::StampStorage { points: self.points });
        }
        with alloc = alloc {
            self.suspend_point_ids.try_reserve_exact(points).map_err(CoroutineError::Allocation)?;
        }
        let layout_digest = self.layout_digest();
        with alloc = alloc {
            for ordinal in 0..self.points {
                self.suspend_point_ids.push(SuspendPointId::derive(fn_identity, ordinal, layout_digest));
            }
        }
        Ok(())
    }

    /// Returns the stamped [`SuspendPointId`] for suspend ordinal `ordinal`, if present.
    #[inline]
    pub fn suspend_point_id(&self, ordinal: u32) -> Option<SuspendPointId> {
        self.suspend_point_ids.get(crate::index(ordinal)).copied()
    }
}

/// Deterministic, item-relative BLAKE3 digest over a LIR [`View`]'s semantic columns.
/// Excludes debug locations and host paths. Item-relative position fixups belong to the
/// data image because placement writes their results into program-visible bytes.
/// Shared by `coroutine` and `tenant_cert`.
pub(crate) fn canonical_view_digest(view: &View<'_>) -> blaze_ids::ContentId {
    let mut h = blaze_ids::Hasher::new("blaze serverless lir code v2");
    h.update(&crate::VERSION.to_le_bytes());
    h.update(&view.head.ptr_bits.to_le_bytes());
    h.update(&view.head.sig.to_le_bytes());
    h.update(&view.head.attrs.to_le_bytes());

    h.part(view.ops);
    h.part(view.flags);
    h.update(&length_bytes(view.tys.len()));
    for &t in view.tys {
        h.update(&t.to_le_bytes());
    }
    h.update(&length_bytes(view.data.len()));
    for &d in view.data {
        h.update(&d.to_le_bytes());
    }
    h.update(&length_bytes(view.extra.len()));
    for &e in view.extra {
        h.update(&e.to_le_bytes());
    }
    h.update(&length_bytes(view.attrs.len()));
    for &a in view.attrs {
        h.update(&a.to_le_bytes());
    }
    h.update(&length_bytes(view.block_starts.len()));
    for &bs in view.block_starts {
        h.update(&bs.to_le_bytes());
    }
    h.part(view.block_kinds);
    h.update(&length_bytes(view.compounds.len()));
    for c in view.compounds {
        h.update(&c.first.to_le_bytes());
        h.update(&c.len.to_le_bytes());
    }
    h.update(&length_bytes(view.compound_tys.len()));
    for &t in view.compound_tys {
        h.update(&t.to_le_bytes());
    }
    h.update(&length_bytes(view.sigs.len()));
    for s in view.sigs {
        h.update(&s.first.to_le_bytes());
        h.update(&s.params.to_le_bytes());
        h.update(&s.rets.to_le_bytes());
        h.update(&[s.conv, s.bits]);
    }
    h.update(&length_bytes(view.sig_params.len()));
    for p in view.sig_params {
        h.update(&p.facts.to_le_bytes());
        h.update(&p.ty.to_le_bytes());
        h.update(&[p.ext, p.kind]);
    }
    h.update(&length_bytes(view.param_facts.len()));
    for p in view.param_facts {
        h.update(&p.deref.to_le_bytes());
        h.update(&p.size.to_le_bytes());
        h.update(&p.range.to_le_bytes());
        h.update(&[p.align, p.bits]);
    }
    h.update(&length_bytes(view.mem_attrs.len()));
    for m in view.mem_attrs {
        h.update(&m.range.to_le_bytes());
        h.update(&[m.align, m.src_align, m.pointee_align, m.bits]);
    }
    h.update(&length_bytes(view.ranges.len()));
    for r in view.ranges {
        h.update(&r.start.to_le_bytes());
        h.update(&r.end.to_le_bytes());
    }
    h.update(&length_bytes(view.refs.len()));
    for r in view.refs {
        h.update(&r.place.to_le_bytes());
        h.update(&r.kind.to_le_bytes());
    }
    h.update(&length_bytes(view.datas.len()));
    for d in view.datas {
        h.update(&d.bytes_first.to_le_bytes());
        h.update(&d.bytes_len.to_le_bytes());
        h.update(&d.relocs_first.to_le_bytes());
        h.update(&d.relocs_len.to_le_bytes());
        h.update(&d.align.to_le_bytes());
        h.update(&d.positions_first.to_le_bytes());
        h.update(&d.positions_len.to_le_bytes());
    }
    h.part(view.data_bytes);
    h.update(&length_bytes(view.data_relocs.len()));
    for r in view.data_relocs {
        h.update(&r.addend.to_le_bytes());
        h.update(&r.offset.to_le_bytes());
        h.update(&r.target.to_le_bytes());
    }
    h.update(&length_bytes(view.data_positions.len()));
    for p in view.data_positions {
        h.update(&p.item);
        h.update(&p.offset.to_le_bytes());
        h.update(&p.site.to_le_bytes());
        h.update(&p.field.to_le_bytes());
    }
    h.update(&length_bytes(view.intrinsics.len()));
    for i in view.intrinsics {
        h.update(&i.name_first.to_le_bytes());
        h.update(&i.name_len.to_le_bytes());
        h.update(&i.sig.to_le_bytes());
    }
    h.update(&length_bytes(view.slots.len()));
    for s in view.slots {
        h.update(&s.size.to_le_bytes());
        h.update(&[s.align, s.kind]);
    }
    h.update(&length_bytes(view.asms.len()));
    for a in view.asms {
        h.update(&a.pieces_first.to_le_bytes());
        h.update(&a.pieces_len.to_le_bytes());
        h.update(&a.operands_first.to_le_bytes());
        h.update(&a.operands_len.to_le_bytes());
        h.update(&a.options.to_le_bytes());
        h.update(&a.clobbers_first.to_le_bytes());
        h.update(&a.clobbers_len.to_le_bytes());
    }
    h.update(&length_bytes(view.asm_pieces.len()));
    for p in view.asm_pieces {
        h.update(&p.kind.to_le_bytes());
        h.update(&p.a.to_le_bytes());
        h.update(&p.b.to_le_bytes());
    }
    h.update(&length_bytes(view.asm_operands.len()));
    for o in view.asm_operands {
        h.update(&o.reg_first.to_le_bytes());
        h.update(&o.reg_len.to_le_bytes());
        h.update(&o.aux.to_le_bytes());
        h.update(&[o.kind, o.class]);
    }
    h.part(view.names);
    h.part(view.asm_text);
    h.part(view.features);
    h.finish()
}

/// What [`split`] makes of a body.
pub struct Split<A: Allocator> {
    poll: Func<A>,
    drop: Func<A>,
    layout: OwnedLayout<A>,
}

impl<A: Allocator> fmt::Debug for Split<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Split")
            .field("poll", &self.poll.view())
            .field("drop", &self.drop.view())
            .field("layout", &self.layout)
            .finish()
    }
}

/// Keeps the layout paired with its allocator when verification consumes both functions.
pub struct OwnedLayout<A: Allocator> {
    layout: StateLayout,
    alloc: A,
}

impl<A: Allocator> fmt::Debug for OwnedLayout<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.layout, f)
    }
}

impl<A: Allocator> OwnedLayout<A> {
    pub fn layout(&self) -> &StateLayout {
        &self.layout
    }
}

impl<A: Allocator> Drop for OwnedLayout<A> {
    fn drop(&mut self) {
        let arena = Erased::new(&self.alloc);
        let empty = self.layout.empty();
        replace_linear(&mut self.layout, empty).drop_with(arena.handle());
    }
}

impl<A: Allocator> Split<A> {
    pub fn poll(&self) -> &Func<A> {
        &self.poll
    }

    pub fn drop_fn(&self) -> &Func<A> {
        &self.drop
    }

    pub fn layout(&self) -> &StateLayout {
        self.layout.layout()
    }

    pub fn restamp(&mut self, identity: blaze_ids::ContentId) -> Result<(), CoroutineError> {
        let arena = Erased::new(&self.layout.alloc);
        self.layout.layout.stamp_suspend_point_ids(identity, arena.handle())
    }

    #[cfg(test)]
    pub(super) fn test_layout_mut(&mut self) -> &mut StateLayout {
        &mut self.layout.layout
    }

    pub fn into_parts(self) -> (Func<A>, Func<A>, OwnedLayout<A>) {
        (self.poll, self.drop, self.layout)
    }
}

impl<A: Allocator + Copy> Split<A> {
    pub(super) fn take_parts(&mut self) -> (Func<A>, Func<A>, OwnedLayout<A>) {
        let empty = Self {
            poll: Func::new_in(self.poll.head, *self.poll.allocator()),
            drop: Func::new_in(self.drop.head, *self.drop.allocator()),
            layout: OwnedLayout { layout: self.layout.layout.empty(), alloc: self.layout.alloc },
        };
        core::mem::replace(self, empty).into_parts()
    }
}

/// Which of the two functions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Which {
    Poll,
    Drop,
}

/// A planted bug, for the simulation's controls. Only test builds act on one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// The first kept slot stays on the stack.
    SlotLeftOut,
    /// On a cancel path a kept value is not loaded from the state.
    NoReloadOnCancel,
    /// A suspend returns without its tag stored (the store put after the return).
    TagAfterReturn,
    /// The tag of a point resumes at the next point's block.
    ResumeNext,
    /// A `resume` without `Panicked` stored at the tag first.
    NoPoisonOnUnwind,
    /// Every pair of kept slots and cross-suspend values taken as conflicting: no two share bytes
    /// (overlap off).
    NoOverlap,
    /// No pair of kept slots taken as conflicting: every one at the first offset.
    OverlapConflicting,
}

/// Why a body is not split.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CoroutineError {
    /// Allocation failed for scratch storage or suspend point IDs.
    Allocation(blaze_own::AllocFailure),
    /// The suspend point table exceeds its storage budget.
    StampStorage { points: u32 },
    /// The frame coloring pass could not place the saved values.
    FramePacking { inst: usize, what: &'static str },
    /// The body is not LIR.
    Verify(VerifyError),
    /// An output is not LIR: a bug of the pass, found in debug builds.
    Output(Which, VerifyError),
    /// [`Shape::state_param`] is no entry parameter, or not a `ptr`.
    State { param: u32 },
    /// [`Shape::unresumed`] is no block, or the entry block; or the prefix's alignment is
    /// no alignment.
    Shape { unresumed: u32 },
    /// An operation or block a coroutine body may not hold.
    Refused { inst: u32, op: Op, why: &'static str },
    /// Two suspends of one point.
    PointTwice { point: u32, inst: u32 },
    /// A point whose tag does not fit 32 bits.
    PointRange { point: u32, inst: u32 },
    /// A resume path reaches `cancelled` (the design's D7).
    CancelledOnResume { block: u32 },
    /// A cancel path suspends (D7: no async drop).
    SuspendOnCancel { block: u32 },
    /// A cancel path returns a value (D7).
    ReturnOnCancel { block: u32 },
    /// A value live across a suspend of a type the state cannot hold.
    Spill { value: u32, ty: Ty },
    /// A value used in `function` that nothing there makes and no suspend carries: a cancel
    /// path using a poll's parameter other than the state, or the unresumed block using a
    /// value of the body.
    NotCarried { value: u32, function: Which },
    /// The state, or an output, is past what a 32-bit offset or row names.
    TooLarge,
    /// In a state laid out from types ([`Region`]): the kept slots end at `needed`, past the
    /// region's `end`.
    PastRegion { needed: u32, end: u32 },
    /// In a state laid out from types: a value live across a suspend (or into a cleanup path)
    /// that is not made again after it. Only flow-level locals cross a suspension; the builder
    /// writes each into its slot (main's ruling, 2026-11-16; coroutine_region.rs).
    ValueAcrossSuspend { value: u32 },
    /// In a state laid out from types: its tag has the wrong width or lies outside the space after the fields.
    RegionTag { points: u32 },
    /// In a state laid out from types: a kept slot asks alignment `2^needed`, past its `2^align`.
    RegionAlign { needed: u8, align: u8 },
    /// In a state laid out from types: slot `slot` is kept across a suspend by the pass's rule,
    /// code after a suspension reaches it, and the builder named it as no flow local
    /// ([`SlotName`]). The builder maps the slot to the expression that made it.
    UnnamedAcrossSuspend { slot: u32 },
    /// A [`SlotName`] of no slot of the body, or a slot named twice.
    SlotName { slot: u32 },
    /// A [`SlotName`] outside the region, or at an offset misaligned for its slot.
    NameOutside { slot: u32, offset: u32 },
    /// Two named slots sharing bytes.
    NamesOverlap { a: u32, b: u32 },
    /// A block of [`Panics`] that is no block, the entry, or a landing block.
    Panics { block: u32 },
}

impl fmt::Display for CoroutineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CoroutineError::Verify(error) => write!(f, "the coroutine body is not LIR: {error}"),
            CoroutineError::Output(which, error) => {
                write!(f, "the coroutine pass's {which:?} output is not LIR: {error}")
            }
            CoroutineError::State { param } => {
                write!(f, "entry parameter {param} is not the state pointer: no such parameter, or not a `ptr`")
            }
            CoroutineError::Shape { unresumed } => write!(
                f,
                "block{unresumed} cannot be the unresumed block (no such block, or the entry), or the prefix's alignment is none"
            ),
            CoroutineError::Refused { inst, op, why } => {
                write!(f, "v{inst} = {} in a coroutine body: {why}", op.name())
            }
            CoroutineError::PointTwice { point, inst } => write!(f, "v{inst}: a second suspend of point {point}"),
            CoroutineError::PointRange { point, inst } => {
                write!(f, "v{inst}: point {point} has no tag in 32 bits")
            }
            CoroutineError::CancelledOnResume { block } => {
                write!(f, "block{block}: a resume path that reaches `cancelled`")
            }
            CoroutineError::SuspendOnCancel { block } => write!(f, "block{block}: a cancel path that suspends"),
            CoroutineError::ReturnOnCancel { block } => write!(f, "block{block}: a cancel path that returns"),
            CoroutineError::Spill { value, ty } => {
                write!(f, "v{value}: a value of type {ty} live across a suspend, which the state cannot hold")
            }
            CoroutineError::NotCarried { value, function } => {
                write!(f, "v{value} is used in {function:?}, where nothing makes it and no suspend carries it")
            }
            CoroutineError::Allocation(error) => write!(f, "coroutine allocation: {error}"),
            CoroutineError::StampStorage { points } => write!(f, "cannot reserve {points} coroutine suspend point IDs"),
            CoroutineError::FramePacking { inst, what } => write!(f, "packing the coroutine frame at instruction {inst}: {what}"),
            CoroutineError::TooLarge => f.write_str("the coroutine's state or an output is past 32-bit offsets"),
            CoroutineError::PastRegion { needed, end } => write!(
                f,
                "the kept slots end at byte {needed}, past the {end} the state laid from types gives them"
            ),
            CoroutineError::ValueAcrossSuspend { value } => write!(
                f,
                "v{value} is live across a suspend and is no saved local's slot: only flow-level locals cross a suspension (the builder writes each into its slot)"
            ),
            CoroutineError::RegionTag { points } => {
                write!(f, "invalid tag width or placement in the state laid from types for {points} suspend points")
            }
            CoroutineError::RegionAlign { needed, align } => {
                write!(f, "a kept slot asks alignment 2^{needed}, past the 2^{align} of the state laid from types")
            }
            CoroutineError::UnnamedAcrossSuspend { slot } => write!(
                f,
                "slot {slot} is read after a suspension and names no saved flow local: only flow locals cross a suspension"
            ),
            CoroutineError::SlotName { slot } => write!(f, "a state name of slot {slot}, which the body has not, or names twice"),
            CoroutineError::NameOutside { slot, offset } => write!(
                f,
                "slot {slot} named at state byte {offset}: outside the saved region, or misaligned for the slot"
            ),
            CoroutineError::NamesOverlap { a, b } => write!(f, "named slots {a} and {b} share bytes of the state"),
            CoroutineError::Panics { block } => write!(
                f,
                "block{block} cannot be where `poll` goes on a finished state: no such block, the entry, or a landing block"
            ),
        }
    }
}

impl core::error::Error for CoroutineError {}

/// Splits the coroutine body `view` into its `poll`, its state's `drop` and the state's
/// layout, every buffer in `alloc`.
pub fn split<A: Allocator + Clone>(view: View<'_>, shape: Shape, alloc: A) -> Result<Split<A>, CoroutineError> {
    split_with(view, shape, Panics::NONE, alloc)
}

/// [`split`] with a planted bug, which only test builds act on.
pub fn split_planted<A: Allocator + Clone>(
    view: View<'_>,
    shape: Shape,
    plant: Plant,
    alloc: A,
) -> Result<Split<A>, CoroutineError> {
    split_planted_with(view, shape, Panics::NONE, plant, alloc)
}

/// [`split_with`] with a planted bug, which only test builds act on.
pub fn split_planted_with<A: Allocator + Clone>(
    view: View<'_>,
    shape: Shape,
    panics: Panics,
    plant: Plant,
    alloc: A,
) -> Result<Split<A>, CoroutineError> {
    split_inner(view, shape, panics, plant, None, alloc)
}

/// The one split: [`split_planted_with`] (the pass lays the state), and with `region`
/// [`split_in`] (the caller laid it from types and named the slots that are saved locals;
/// coroutine_region.rs).
fn split_inner<A: Allocator + Clone>(
    view: View<'_>,
    shape: Shape,
    panics: Panics,
    plant: Plant,
    region: Option<(Region, &[SlotName])>,
    alloc: A,
) -> Result<Split<A>, CoroutineError> {
    verify::verify_in(view, &alloc).map_err(CoroutineError::Verify)?;
    let (poll, drop, layout) = {
        let arena = Erased::new(&alloc);
        let scratch = arena.handle();
        let body = read(view, shape, panics, scratch)?;
        let live = overlap::addressed(&body, scratch)?;
        let lir_kept = kept_slots(&body, &live, plant, scratch)?;
        // In a laid state the names decide what is kept, and an unnamed slot the pass would keep
        // that code after a suspension reaches is refused (coroutine_region.rs `kept_by_name`).
        let (kept, at, conflicts) = match region {
            Some((r, names)) => {
                let (kept, at, conflicts) = region::kept_by_name(&body, &live, &lir_kept, r, names, plant, scratch)?;
                (kept, Some((r, at)), conflicts)
            }
            None => {
                let conflicts = overlap::conflicts(&body, &live, &lir_kept, plant, scratch)?;
                (lir_kept, None, conflicts)
            }
        };
        let crossing = crossing_values(&body, scratch)?;
        let plan = plan(
            &body,
            &kept,
            &conflicts,
            &crossing,
            at.as_ref().map(|(r, at)| (*r, at.as_slice())),
            plant,
            scratch,
        )?;
        let mut plan = LinearGuard::new(plan, move |plan: Plan<'_>| plan.layout.drop_with(scratch));
        plan.layout.stamp_suspend_point_ids(canonical_view_digest(&body.view), scratch)?;
        let poll = emit(&body, &plan, Which::Poll, plant, scratch, alloc.clone())?;
        let drop = emit(&body, &plan, Which::Drop, plant, scratch, alloc.clone())?;
        (poll, drop, LinearGuard::dismiss(plan).layout)
    };
    Ok(Split { poll, drop, layout: OwnedLayout { layout, alloc } })
}

/// A reachable suspend.
#[derive(Clone, Copy, Debug)]
struct SuspendAt {
    point: u32,
    inst: u32,
    block: u32,
    resume: u32,
    cancel: u32,
}

/// A body, read: which blocks each output takes and where it suspends.
struct Body<'a, 's> {
    view: View<'a>,
    shape: Shape,
    /// How many entry parameters: the values `0..entry_params`.
    entry_params: usize,
    /// Per instruction, the block its value is defined in: its own, or for an `invoke` its
    /// normal block (the verifier's rule).
    block_of: GuardedVec<'s, u32>,
    /// Per block, whether `poll` holds it: reached from the entry by any edge but a
    /// suspend's cancel edge.
    in_poll: GuardedVec<'s, bool>,
    /// Per block, whether `drop` holds it: reached from the unresumed block or a cancel
    /// block.
    in_drop: GuardedVec<'s, bool>,
    /// The suspends `poll` holds, by point.
    suspends: GuardedVec<'s, SuspendAt>,
    /// Where `poll` goes on a finished state.
    panics: Panics,
    /// Per block: the `invoke` whose normal block it is, [`NONE`] for another.
    invoked: GuardedVec<'s, u32>,
}

const MAX_TABLE_BYTES: usize = 64 << 20;

// Bound each dense work matrix independently of the product of two input counts.
pub(crate) fn matrix_words(len: usize, width: usize) -> Result<usize, CoroutineError> {
    len.checked_mul(width)
        .filter(|&n| n <= MAX_TABLE_BYTES / core::mem::size_of::<u64>())
        .ok_or(CoroutineError::TooLarge)
}

pub(super) fn try_scratch_vec<'s, T>(len: usize, alloc: Alloc<'s>) -> Result<GuardedVec<'s, T>, CoroutineError> {
    let buffer = (with alloc = alloc { cap::Vec::try_with_capacity(len) }).map_err(CoroutineError::Allocation)?;
    Ok(guard_vec(buffer, alloc))
}

fn zero_words<'s>(len: usize, width: usize, alloc: Alloc<'s>) -> Result<GuardedVec<'s, u64>, CoroutineError> {
    try_filled(matrix_words(len, width)?, 0, alloc)
}

pub(super) fn try_filled<'s, T: Clone>(
    len: usize,
    item: T,
    alloc: Alloc<'s>,
) -> Result<GuardedVec<'s, T>, CoroutineError> {
    let buffer = (with alloc = alloc { cap::Vec::try_from_elem(item, len) }).map_err(CoroutineError::Allocation)?;
    Ok(guard_vec(buffer, alloc))
}

/// Calls `f` with each block the terminator `at` leads to, and whether the edge is a
/// suspend's cancel edge. Machine analysis also visits `asm_br` before [`read`] rejects it.
pub(crate) fn successors(view: &View<'_>, at: usize, mut f: impl FnMut(Block, bool)) -> Result<(), CoroutineError> {
    let op = view.op(at);
    let mut o = view.operands(at);
    if op == Op::Suspend {
        let _ = o.imm();
        f(o.block(), false);
        f(o.block(), true);
    } else if matches!(op.call_kind(), CallKind::DirectInvoke | CallKind::IndirectInvoke) {
        let _ = o.word();
        let _ = o.sig();
        f(o.block(), false);
        f(o.block(), false);
    } else if op == Op::AsmBr {
        let _ = o.asm();
        f(o.block(), false);
        for &lbl in o.blocks() {
            f(Block(lbl), false);
        }
    } else if !view.each_plain_target(at, |target| f(target.block, false)) {
        return Err(CoroutineError::Verify(verify::inst(view, at, "invalid plain branch layout")));
    }
    Ok(())
}

/// The blocks reached from `roots`, with or without suspends' cancel edges.
pub(crate) fn reach<'s>(
    view: &View<'_>,
    roots: &[u32],
    cancel_edges: bool,
    alloc: Alloc<'s>,
) -> Result<GuardedVec<'s, bool>, CoroutineError> {
    let mut seen = try_filled(view.blocks(), false, alloc)?;
    let mut work = try_scratch_vec(view.blocks(), alloc)?;
    for &root in roots {
        let idx = Block(root).index();
        if let Some(slot) = seen.get_mut(idx).filter(|slot| !**slot) {
            *slot = true;
            work.push(root);
        }
    }
    while let Some(b) = work.pop() {
        successors(view, view.terminator(Block(b)), |to, cancel| {
            let idx = to.index();
            if cancel && !cancel_edges {
                return;
            }
            if let Some(slot) = seen.get_mut(idx).filter(|slot| !**slot) {
                *slot = true;
                work.push(to.0);
            }
        })?;
    }
    Ok(seen)
}

fn read<'a, 's>(
    view: View<'a>,
    shape: Shape,
    panics: Panics,
    alloc: Alloc<'s>,
) -> Result<Body<'a, 's>, CoroutineError> {
    let blocks = view.blocks();
    let entry_params = view.params(Block(0)).len();
    if crate::index(shape.state_param) >= entry_params || view.ty(Value(shape.state_param)) != Ty::PTR {
        return Err(CoroutineError::State { param: shape.state_param });
    }
    if shape.unresumed.index() >= blocks || shape.unresumed.0 == 0 || shape.prefix_align >= 32 {
        return Err(CoroutineError::Shape { unresumed: shape.unresumed.0 });
    }
    unwind::check_panics(&view, panics)?;
    let mut block_of = try_filled(view.len(), 0u32, alloc)?;
    for b in 0..blocks {
        for at in view.block(Block(index_word(b)?)) {
            *block_of.get_mut(at).ok_or(CoroutineError::TooLarge)? = index_word(b)?;
            let op = view.op(at);
            let why = if op == Op::AsmBr {
                "an `asm!` block with labels is not built"
            } else if matches!(op.call_kind(), CallKind::DirectTailCall | CallKind::IndirectTailCall) {
                "a tail call would return without the `Returned` tag stored"
            } else {
                continue;
            };
            return Err(CoroutineError::Refused { inst: index_word(at)?, op, why });
        }
    }
    // After every instruction's block is set: an invoke's value is defined in its normal
    // block. Every block reached from a landing block is a cleanup block, which may not
    // suspend.
    let unwind::Unwinds { landings, invoked } = unwind::unwinds(&view, &mut block_of, alloc)?;
    let cleanup = reach(&view, &landings, true, alloc)?;
    unwind::no_suspend_in_cleanup(&view, &cleanup)?;
    // `poll` holds what the entry and the finished-state blocks reach.
    let (roots, n) = unwind::poll_roots(panics);
    let in_poll = reach(&view, roots.get(..n).ok_or(CoroutineError::TooLarge)?, false, alloc)?;
    let mut suspends = guard_vec(cap::Vec::new(), alloc);
    for b in 0..blocks {
        if !*in_poll.get(b).ok_or(CoroutineError::TooLarge)? {
            continue;
        }
        let at = view.terminator(Block(index_word(b)?));
        let op = view.op(at);
        if op == Op::Suspend {
            let mut o = view.operands(at);
            let point = o.imm();
            let (resume, cancel) = (o.block().0, o.block().0);
            suspends.try_push(SuspendAt { point, inst: index_word(at)?, block: index_word(b)?, resume, cancel }).map_err(|e| CoroutineError::Allocation(e.why))?;
        } else if op == Op::Cancelled {
            return Err(CoroutineError::CancelledOnResume { block: index_word(b)? });
        }
    }
    suspends.sort_unstable_by_key(|it| (it.point, it.inst));
    for (a, b) in suspends.iter().zip(suspends.iter().skip(1)) {
        if a.point == b.point {
            return Err(CoroutineError::PointTwice { point: b.point, inst: b.inst });
        }
    }
    let count = suspends.len().checked_add(1).ok_or(CoroutineError::TooLarge)?;
    let mut roots = try_scratch_vec(count, alloc)?;
    roots.push(shape.unresumed.0);
    roots.extend_from_iter(suspends.iter().map(|it| it.cancel));
    let in_drop = reach(&view, &roots, true, alloc)?;
    for b in 0..blocks {
        if !*in_drop.get(b).ok_or(CoroutineError::TooLarge)? {
            continue;
        }
        let op = view.op(view.terminator(Block(index_word(b)?)));
        if op == Op::Suspend {
            return Err(CoroutineError::SuspendOnCancel { block: index_word(b)? });
        }
        if op == Op::Return {
            return Err(CoroutineError::ReturnOnCancel { block: index_word(b)? });
        }
    }
    Ok(Body { view, shape, entry_params, block_of, in_poll, in_drop, suspends, panics, invoked })
}

/// Per slot, whether the state keeps it: whether at some suspend its address may have been
/// taken and its storage not ended (the module's first rule; `live` is that analysis,
/// coroutine_overlap.rs `addressed`).
fn kept_slots<'s>(
    body: &Body<'_, 's>,
    live: &overlap::Addressed<'s>,
    plant: Plant,
    alloc: Alloc<'s>,
) -> Result<GuardedVec<'s, bool>, CoroutineError> {
    let (slots, words) = (body.view.slots.len(), live.words);
    let mut kept = try_filled(slots, false, alloc)?;
    for suspend in body.suspends.iter() {
        for (slot, keep) in kept.iter_mut().enumerate() {
            *keep |= *live.at_end.get(crate::index(suspend.block) * words + slot / 64).ok_or(CoroutineError::TooLarge)? & (1u64 << (slot % 64)) != 0;
        }
    }
    // Planted (test builds only): the first kept slot stays on the stack.
    if cfg!(test) && plant == Plant::SlotLeftOut {
        if let Some(first) = kept.iter_mut().find(|it| **it) {
            *first = false;
        }
    }
    Ok(kept)
}

/// Per value, whether it is live into the resume or the cancel block of some suspend. Each
/// value is walked back from the blocks that use it to the block that makes it; the blocks
/// passed are those it is live into.
fn crossing_values<'s>(body: &Body<'_, 's>, alloc: Alloc<'s>) -> Result<GuardedVec<'s, bool>, CoroutineError> {
    let view = &body.view;
    let blocks = view.blocks();
    let held = |b: usize| body.in_poll.get(b) == Some(&true) || body.in_drop.get(b) == Some(&true);
    let mut after = try_filled(blocks, false, alloc)?;
    for suspend in body.suspends.iter() {
        *after.get_mut(crate::index(suspend.resume)).ok_or(CoroutineError::TooLarge)? = true;
        *after.get_mut(crate::index(suspend.cancel)).ok_or(CoroutineError::TooLarge)? = true;
    }
    // A cleanup path's entry is NOT a resume/cancel boundary of its own: a landing block is
    // entered only from an `invoke`'s unwind edge (which `preds` already carries). If that
    // `invoke` lies after some suspend without passing through `made_in`, the backward walk
    // through `preds` reaches that suspend's `resume` or `cancel` block (both in `after`) and
    // marks the value crossing; if the `invoke` lies on the same side of every suspend as
    // `made_in` (or the body has no suspends), `made_in` still strictly dominates the landing
    // block in `poll`, so the value does not cross a suspension.
    // Predecessors, in CSR.
    let mut starts = try_filled(blocks.checked_add(1).ok_or(CoroutineError::TooLarge)?, 0u32, alloc)?;
    for b in (0..blocks).filter(|&b| held(b)) {
        let mut overflow = false;
        successors(view, view.terminator(Block(index_word(b)?)), |to, _| {
            if let Some(count) = starts.get_mut(to.index() + 1).filter(|c| **c < u32::MAX) {
                *count += 1;
            } else {
                overflow = true;
            }
        })?;
        if overflow {
            return Err(CoroutineError::TooLarge);
        }
    }
    let mut total = 0u32;
    for start in starts.iter_mut() {
        total = total.checked_add(*start).ok_or(CoroutineError::TooLarge)?;
        *start = total;
    }
    let mut preds = try_filled(crate::index(total), 0u32, alloc)?;
    let mut next = try_filled(blocks, 0u32, alloc)?;
    next.copy_from_slice(starts.get(..blocks).ok_or(CoroutineError::TooLarge)?);
    for b in (0..blocks).filter(|&b| held(b)) {
        let block = index_word(b)?;
        let mut invalid = false;
        successors(view, view.terminator(Block(block)), |to, _| {
            if let Some(cursor) = next.get_mut(to.index()) {
                if let Some(pred) = preds.get_mut(crate::index(*cursor)) {
                    *pred = block;
                    *cursor += 1;
                    return;
                }
            }
            invalid = true;
        })?;
        if invalid {
            return Err(CoroutineError::TooLarge);
        }
    }
    let predecessors = |b: usize| {
        let lo = crate::index(*starts.get(b).ok_or(CoroutineError::TooLarge)?);
        let hi = crate::index(*starts.get(b + 1).ok_or(CoroutineError::TooLarge)?);
        preds.get(lo..hi).ok_or(CoroutineError::TooLarge)
    };
    // Each use of a value in another block than the one that makes it, once per block. An
    // entry parameter is each poll's own and is never kept.
    let mut uses: GuardedVec<'s, (u32, u32)> = guard_vec(cap::Vec::new(), alloc);
    for b in (0..blocks).filter(|&b| held(b)) {
        let block = index_word(b)?;
        for at in view.block(Block(block)) {
            let mut result = Ok(());
            view.try_each_value(at, |value| {
                if result.is_ok() && crate::index(value) >= body.entry_params && body.block_of.get(crate::index(value)) != Some(&block) {
                    result = uses.try_push((value, block)).map_err(|e| CoroutineError::Allocation(e.why));
                }
            }).ok_or(CoroutineError::TooLarge)?;
            result?;
        }
    }
    uses.sort_unstable();
    uses.dedup();
    let mut crossing = try_filled(view.len(), false, alloc)?;
    // Per block, the last value whose walk passed it.
    let mut passed = try_filled(blocks, NONE, alloc)?;
    let mut work = try_scratch_vec(blocks, alloc)?;
    let mut i = 0;
    while let Some(&(value, _)) = uses.get(i) {
        let made_in = *body.block_of.get(crate::index(value)).ok_or(CoroutineError::TooLarge)?;
        work.clear();
        while let Some(&(v, b)) = uses.get(i) {
            if v != value {
                break;
            }
            i += 1;
            if *passed.get(crate::index(b)).ok_or(CoroutineError::TooLarge)? != value {
                *passed.get_mut(crate::index(b)).ok_or(CoroutineError::TooLarge)? = value;
                work.push(b);
            }
        }
        while let Some(b) = work.pop() {
            if *after.get(crate::index(b)).ok_or(CoroutineError::TooLarge)? {
                *crossing.get_mut(crate::index(value)).ok_or(CoroutineError::TooLarge)? = true;
                break;
            }
            for &pred in predecessors(crate::index(b))? {
                if pred != made_in && *passed.get(crate::index(pred)).ok_or(CoroutineError::TooLarge)? != value {
                    *passed.get_mut(crate::index(pred)).ok_or(CoroutineError::TooLarge)? = value;
                    work.push(pred);
                }
            }
        }
    }
    check_poll_stack(body, &crossing, predecessors, alloc)?;
    Ok(crossing)
}

/// A poll's dynamic storage and stack snapshots expire at suspension. A pointer
/// can outlive the poll through memory even when its SSA lifetime ends early.
fn check_poll_stack<'p, 's>(
    body: &Body<'_, 's>,
    crossing: &[bool],
    predecessors: impl Fn(usize) -> Result<&'p [u32], CoroutineError>,
    alloc: Alloc<'s>,
) -> Result<(), CoroutineError> {
    let view = &body.view;
    if body.suspends.is_empty() || !view.ops.iter().any(|&op| {
        op == Op::DynAlloca.to_byte() || op == Op::StackSave.to_byte()
    }) {
        return Ok(());
    }
    // Suspend is a terminator. Every instruction in its block or a transitive
    // predecessor can therefore be followed by suspension, including via a loop.
    let mut may_suspend = try_filled(view.blocks(), false, alloc)?;
    let mut blocks = try_scratch_vec(body.suspends.len(), alloc)?;
    blocks.extend_from_iter(body.suspends.iter().map(|s| s.block));
    while let Some(b) = blocks.pop() {
        if !core::mem::replace(may_suspend.get_mut(crate::index(b)).ok_or(CoroutineError::TooLarge)?, true) {
            let preds = predecessors(crate::index(b))?;
            blocks.try_reserve(preds.len()).map_err(CoroutineError::Allocation)?;
            blocks.extend_from_slice(preds);
        }
    }

    // Index forwarding edges by source, including loop-carried arguments.
    let mut heads = try_filled(view.len(), usize::MAX, alloc)?;
    let mut links = guard_vec(cap::Vec::new(), alloc);
    let mut linked = Ok(());
    let mut link = |src: usize, dst: usize| {
        if linked.is_err() {
            return;
        }
        if let Some(head) = heads.get_mut(src) {
            match links.try_push((dst, *head)) {
                Ok(()) => *head = links.len() - 1,
                Err(error) => linked = Err(CoroutineError::Allocation(error.why)),
            }
        } else {
            linked = Err(CoroutineError::TooLarge);
        }
    };
    let mut escapes = try_filled(view.len(), false, alloc)?;
    let mut work = guard_vec(cap::Vec::new(), alloc);
    for b in 0..view.blocks() {
        if !*may_suspend.get(b).ok_or(CoroutineError::TooLarge)? {
            continue;
        }
        let block = Block(index_word(b)?);
        let term = view.terminator(block);
        if !view.each_plain_target(term, |target| {
            let first = view.block(target.block).start;
            for (i, arg) in target.args.iter().enumerate() {
                link(arg.index(), first + i);
            }
        }) {
            return Err(CoroutineError::Verify(verify::inst(view, term, "invalid plain branch layout")));
        }
        for at in view.block(block) {
            let op = view.op(at);
            if matches!(op, Op::DynAlloca | Op::StackSave) {
                work.try_push((at, at)).map_err(|e| CoroutineError::Allocation(e.why))?;
            } else if matches!(op, Op::PtrAdd | Op::PtrWithAddr | Op::Freeze | Op::AddrSpaceCast
                | Op::Bitcast | Op::Select | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle)
            {
                view.try_each_value(at, |src| link(crate::index(src), at)).ok_or(CoroutineError::TooLarge)?;
            } else if matches!(op, Op::MaskedLoad | Op::Gather) {
                // Only the passthrough lanes, never the load address.
                let mut o = view.operands(at);
                let _ = o.value();
                let _ = o.value();
                link(o.value().index(), at);
            } else if matches!(op, Op::Store | Op::AtomicStore | Op::MaskedStore | Op::Scatter) {
                *escapes.get_mut(view.operands(at).value().index()).ok_or(CoroutineError::TooLarge)? = true;
            } else if matches!(op, Op::AtomicRmw | Op::Cmpxchg) {
                let mut o = view.operands(at);
                if op == Op::AtomicRmw {
                    let _ = o.rmw();
                }
                let _ = o.value(); // address
                *escapes.get_mut(o.value().index()).ok_or(CoroutineError::TooLarge)? = true;
                if op == Op::Cmpxchg {
                    *escapes.get_mut(o.value().index()).ok_or(CoroutineError::TooLarge)? = true;
                }
            } else if op.call_kind() != CallKind::None
                || matches!(op, Op::Asm | Op::AsmBr | Op::TargetIntrinsic | Op::Expose | Op::PtrAddr | Op::Suspend)
            {
                let mut invalid = false;
                view.try_each_value(at, |v| match escapes.get_mut(crate::index(v)) {
                    Some(flag) => *flag = true,
                    None => invalid = true,
                }).ok_or(CoroutineError::TooLarge)?;
                if invalid {
                    return Err(CoroutineError::TooLarge);
                }
            }
        }
    }
    linked?;
    let mut seen = try_filled(view.len(), false, alloc)?;
    while let Some((at, root)) = work.pop() {
        if core::mem::replace(seen.get_mut(at).ok_or(CoroutineError::TooLarge)?, true) {
            continue;
        }
        if *crossing.get(at).ok_or(CoroutineError::TooLarge)? || *escapes.get(at).ok_or(CoroutineError::TooLarge)? {
            return Err(CoroutineError::Refused {
                inst: index_word(root)?,
                op: view.op(root),
                why: "a poll's stack address or stack snapshot cannot survive suspension",
            });
        }
        let mut edge = *heads.get(at).ok_or(CoroutineError::TooLarge)?;
        while edge != usize::MAX {
            let (dst, next) = *links.get(edge).ok_or(CoroutineError::TooLarge)?;
            work.try_push((dst, root)).map_err(|e| CoroutineError::Allocation(e.why))?;
            edge = next;
        }
    }
    Ok(())
}

/// A value's home: used as it is made.
const DIRECT: u32 = NONE;
/// A value's home: made again where it is used (a constant, an address).
const REMADE: u32 = NONE - 1;

/// Where everything lives.
struct Plan<'s> {
    /// Per slot of the body: its offset in the state, [`NONE`] for a slot that stays.
    slot_offset: GuardedVec<'s, u32>,
    /// Per slot of the body: its row in the outputs' `slots`, [`NONE`] for a kept one.
    slot_row: GuardedVec<'s, u32>,
    /// Per value of the body: [`DIRECT`], [`REMADE`], or its field's offset.
    home: GuardedVec<'s, u32>,
    layout: StateLayout,
}

/// The bytes a kept value of `ty` takes, if the state can hold one. An `i1` is kept as a
/// byte.
fn spill_bytes(ty: Ty, ptr_bits: u32) -> Option<u32> {
    if ty == Ty::I1 {
        return Some(1);
    }
    match ty.form() {
        Form::Scalar | Form::Vector => {
            let bits = ty.bits(ptr_bits);
            (bits != 0 && bits % 8 == 0).then_some(bits / 8)
        }
        Form::Scalable | Form::Compound => None,
    }
}

fn align_up(at: u64, align: u8) -> u64 {
    let mask = (1u64 << align) - 1;
    (at + mask) & !mask
}

/// Maximum DAG depth and expanded node count for rematerializing a pure/address SSA value across a
/// suspend.
const MAX_REMAT_DEPTH: u8 = 16;
const MAX_REMAT_NODES: usize = 64;

/// Whether SSA value `value` can be rematerialized at its uses across a suspend with zero state
/// bytes: any constant, symbol address, kept slot's address, `state_param`, or pure non-trapping
/// DAG over them (bounded to `depth` levels and [`MAX_REMAT_NODES`] expanded nodes).
fn can_remat(view: &View<'_>, state_param: u32, kept: &[bool], value: usize, depth: u8) -> bool {
    let state_ix = crate::index(state_param);
    let mut stack = [(0usize, 0u8); MAX_REMAT_NODES];
    let Some(first) = stack.get_mut(0) else { return false };
    *first = (value, depth);
    let mut len = 1usize;
    let mut visited = 0usize;
    while len > 0 {
        len -= 1;
        let Some(&(cur, rem)) = stack.get(len) else { return false };
        if cur == state_ix {
            continue;
        }
        visited += 1;
        if rem == 0 || visited > MAX_REMAT_NODES {
            return false;
        }
        let op = view.op(cur);
        match op.constant_kind() {
            ConstKind::SlotAddr => {
                let is_kept = view
                    .data
                    .get(cur)
                    .copied()
                    .map(crate::index)
                    .and_then(|s| kept.get(s).copied())
                    .unwrap_or(false);
                if !is_kept {
                    return false;
                }
            }
            ConstKind::Int | ConstKind::WideInt | ConstKind::Float | ConstKind::WideFloat
            | ConstKind::Vector | ConstKind::Null | ConstKind::Uninit | ConstKind::FuncAddr
            | ConstKind::DataAddr => {}
            ConstKind::TlsAddr => return false,
            ConstKind::None => {
                if !matches!(op,
                    Op::PtrAdd
                    | Op::PtrAddr
                    | Op::Expose
                    | Op::FromExposed
                    | Op::PtrWithAddr
                    | Op::Zext
                    | Op::Sext
                    | Op::Trunc
                    | Op::Bitcast
                    | Op::Fpext
                    | Op::Fptrunc
                    | Op::UitoFp
                    | Op::SitoFp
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
                    | Op::Umin
                    | Op::Umax
                    | Op::Smin
                    | Op::Smax
                    | Op::UaddSat
                    | Op::SaddSat
                    | Op::UsubSat
                    | Op::SsubSat
                    | Op::Clz
                    | Op::Ctz
                    | Op::Popcnt
                    | Op::Bswap
                    | Op::Bitrev
                    | Op::Icmp
                    | Op::Fcmp
                    | Op::Select
                ) {
                    return false;
                }
                let mut ok = true;
                let walk = view.try_each_value(cur, |op_v| {
                    let op_ix = crate::index(op_v);
                    if let Some(dst) = stack.get_mut(len) {
                        *dst = (op_ix, rem - 1);
                        len += 1;
                    } else {
                        ok = false;
                    }
                });
                if walk.is_none() || !ok {
                    return false;
                }
            }
        }
    }
    true
}

fn plan<'s>(
    body: &Body<'_, 's>,
    kept: &[bool],
    conflicts: &[u64],
    crossing: &[bool],
    region: Option<(Region, &[u32])>,
    plant: Plant,
    alloc: Alloc<'s>,
) -> Result<Plan<'s>, CoroutineError> {
    let view = &body.view;
    let ptr_bits = view.head.ptr_bits;
    let mut slot_offset = try_filled(kept.len(), NONE, alloc)?;
    let mut slot_row = try_filled(kept.len(), NONE, alloc)?;
    let mut home = try_filled(view.len(), DIRECT, alloc)?;
    let mut fields = guard_vec(cap::Vec::new(), alloc);
    let mut sizes = guard_vec(cap::Vec::new(), alloc);
    let mut rows = 0u32;
    for (slot, &keep) in kept.iter().enumerate() {
        let rec = *view.slots.get(slot).ok_or(CoroutineError::TooLarge)?;
        if keep {
            if rec.align >= 32 {
                return Err(CoroutineError::TooLarge);
            }
            sizes.try_push((rec.size, rec.align)).map_err(|e| CoroutineError::Allocation(e.why))?;
            fields.try_push(StateField {
                what: Saved::Slot(SlotId(index_word(slot)?)),
                offset: 0,
                size: rec.size,
                align: rec.align,
                ty: Ty::NONE,
            }).map_err(|e| CoroutineError::Allocation(e.why))?;
        } else {
            *slot_row.get_mut(slot).ok_or(CoroutineError::TooLarge)? = rows;
            rows = rows.checked_add(1).ok_or(CoroutineError::TooLarge)?;
        }
    }
    // The kept slots, in slot order as `conflicts` numbers them: two share bytes when no
    // point has both storage-live (coroutine_overlap.rs; the design's D8).
    // In a laid state each kept slot is at its name's offset (coroutine_region.rs).
    let placed = match region {
        Some((_, at)) => region::placed(kept, at, alloc)?,
        None => overlap::offsets(&sizes, conflicts, body.shape.prefix_size, alloc)?,
    };
    let mut at = u64::from(body.shape.prefix_size);
    let mut align = body.shape.prefix_align;
    for (field, &offset) in fields.iter_mut().zip(placed.iter()) {
        field.offset = offset;
        at = at.max(u64::from(offset) + u64::from(field.size));
        align = align.max(field.align);
        if let Saved::Slot(slot) = field.what {
            *slot_offset.get_mut(slot.index()).ok_or(CoroutineError::TooLarge)? = offset;
        }
    }
    let slots = fields.len();
    // In a state laid from types the kept slots end inside its region.
    if let Some((r, _)) = region {
        if at > u64::from(r.end) {
            return Err(CoroutineError::PastRegion { needed: u32::try_from(at).unwrap_or(u32::MAX), end: r.end });
        }
        if align > r.align {
            return Err(CoroutineError::RegionAlign { needed: align, align: r.align });
        }
    }
    for (value, _) in crossing.iter().enumerate().filter(|it| *it.1) {
        if can_remat(view, body.shape.state_param, kept, value, MAX_REMAT_DEPTH) {
            *home.get_mut(value).ok_or(CoroutineError::TooLarge)? = REMADE;
            continue;
        }
        // Only flow-level locals cross a suspension (main's ruling): in a laid state a value
        // crossing that is not made again has no field.
        if region.is_some() {
            return Err(CoroutineError::ValueAcrossSuspend { value: index_word(value)? });
        }
        let ty = Ty(*view.tys.get(value).ok_or(CoroutineError::TooLarge)?);
        let Some(size) = spill_bytes(ty, ptr_bits) else {
            return Err(CoroutineError::Spill { value: index_word(value)?, ty });
        };
        // A scalar is aligned to its size; a vector to at most 16, since the state's own
        // accesses claim no alignment.
        let rounded = size.checked_next_power_of_two().ok_or(CoroutineError::TooLarge)?;
        let Ok(align) = u8::try_from(rounded.trailing_zeros().min(4)) else { return Err(CoroutineError::TooLarge); };
        fields.try_push(StateField {
            what: Saved::Value(Value(index_word(value)?)),
            offset: 0,
            size,
            align,
            ty,
        }).map_err(|e| CoroutineError::Allocation(e.why))?;
    }
    let value_fields = fields.len() - slots;
    if region.is_none() && value_fields > 1 && !(cfg!(test) && plant == Plant::NoOverlap) {
        // Graph-color non-interfering cross-suspend SSA values so values with disjoint
        // spill-to-reload live ranges reuse the same physical state bytes while preserving
        // exact alignment and `StateLayout` invariants.
        let mut saved_insts = try_scratch_vec(value_fields, alloc)?;
        for field in fields.iter().skip(slots) {
            if let Saved::Value(value) = field.what {
                saved_insts.push(value.0);
            }
        }
        let Ok(start_at) = u32::try_from(at) else { return Err(CoroutineError::TooLarge); };
        let start_align = 1u32 << align;
        let colored = crate::simplify::coro_opt::pack_coroutine_frame_colored_for(
            *view,
            &saved_insts,
            start_at,
            start_align,
            alloc,
        )?;
        for slot in colored.slots() {
            if u64::from(slot.offset) + u64::from(slot.size) > u64::from(i32::MAX.unsigned_abs()) {
                return Err(CoroutineError::TooLarge);
            }
            *home.get_mut(crate::index(slot.inst)).ok_or(CoroutineError::TooLarge)? = slot.offset;
        }
        for field in fields.iter_mut().skip(slots) {
            if let Saved::Value(value) = field.what {
                let offset = *home.get(value.index()).ok_or(CoroutineError::TooLarge)?;
                let alignment = 1u32.checked_shl(u32::from(field.align)).ok_or(CoroutineError::TooLarge)?;
                if offset == DIRECT || offset == REMADE || offset < start_at || offset % alignment != 0 {
                    return Err(CoroutineError::Refused {
                        inst: value.0,
                        op: view.op(value.index()),
                        why: "invalid colored spill offset",
                    });
                }
                field.offset = offset;
                at = at.max(u64::from(offset) + u64::from(field.size));
                align = align.max(field.align);
            }
        }
    } else {
        // Zero or one value field (or `Plant::NoOverlap` in tests): sequential placement by
        // falling alignment then value id. The key is total, so the order is the same on any
        // machine.
        fields.get_mut(slots..).ok_or(CoroutineError::TooLarge)?.sort_unstable_by_key(|it| {
            let id = match it.what {
                Saved::Slot(slot) => slot.0,
                Saved::Value(value) => value.0,
            };
            (u8::MAX - it.align, id)
        });
        for field in fields.iter_mut().skip(slots) {
            at = align_up(at, field.align);
            field.offset = match u32::try_from(at) { Ok(value) => value, Err(_) => return Err(CoroutineError::TooLarge) };
            at += u64::from(field.size);
            align = align.max(field.align);
            if let Saved::Value(value) = field.what {
                *home.get_mut(value.index()).ok_or(CoroutineError::TooLarge)? = field.offset;
            }
        }
    }
    // `StateLayout::fields` is in offset order; slots sharing an offset, then a slot before a
    // value, each by its id: a total key.
    fields.sort_unstable_by_key(|it| {
        let (kind, id) = match it.what {
            Saved::Slot(slot) => (0u8, slot.0),
            Saved::Value(value) => (1u8, value.0),
        };
        (it.offset, kind, id)
    });
    let points = index_word(body.suspends.len())?;
    if points > u32::MAX - FIRST_POINT {
        let s = body.suspends.get(crate::index(u32::MAX - FIRST_POINT)).ok_or(CoroutineError::TooLarge)?;
        return Err(CoroutineError::PointRange { point: s.point, inst: s.inst });
    }
    // One past the highest tag, also the number of drop switch cases.
    let top = u64::from(FIRST_POINT) + u64::from(points);
    let (tag_ty, tag_align) = if top <= 1 << 8 {
        (Ty::I8, 0u8)
    } else if top <= 1 << 16 {
        (Ty::I16, 1)
    } else {
        (Ty::I32, 2)
    };
    let (size, align, tag_offset) = match region {
        // The caller's layout: the tag where it says, of the width these points need.
        Some((r, _)) => {
            r.validate_tag(body.shape.prefix_size, tag_ty, tag_align, points)?;
            (u64::from(r.size), r.align, u64::from(r.tag_offset))
        }
        None => {
            let tag_offset = align_up(at, tag_align);
            let align = align.max(tag_align);
            (align_up(tag_offset + (1u64 << tag_align), align), align, tag_offset)
        }
    };
    // Every offset is an `i32` of a load or store.
    if size > u64::from(i32::MAX.unsigned_abs()) {
        return Err(CoroutineError::TooLarge);
    }
    let layout = StateLayout {
        size: match u32::try_from(size) { Ok(value) => value, Err(_) => return Err(CoroutineError::TooLarge) },
        align,
        tag_offset: match u32::try_from(tag_offset) { Ok(value) => value, Err(_) => return Err(CoroutineError::TooLarge) },
        tag_ty,
        points,
        fields: fields.into_inner(),
        suspend_point_ids: cap::Vec::new(),
    };
    Ok(Plan { slot_offset, slot_row, home, layout })
}

/// One output being made.
struct Emit<'p, 'a, 's, A: Allocator> {
    body: &'p Body<'a, 's>,
    plan: &'p Plan<'s>,
    which: Which,
    plant: Plant,
    func: Func<A>,
    /// Per value of the body: its value here, [`NONE`] if nothing here makes it.
    map: GuardedVec<'s, u32>,
    /// Per block of the body: its block here, [`NONE`] if this output has it not.
    block_map: GuardedVec<'s, u32>,
    /// The state pointer here.
    state: u32,
    /// The body's block being copied.
    current: u32,
    /// Per value of the body: what stands for it in the block `fetched_in` names (a load
    /// from the state, or the value made again).
    fetched: GuardedVec<'s, u32>,
    fetched_in: GuardedVec<'s, u32>,
    /// The places that hold a value of the body, to be its value here once every block is
    /// copied (a use may come before its value in layout order): an index of `data` if the
    /// flag is set, else of `extra`.
    fixups: GuardedVec<'s, (u32, bool)>,
    ptr_int: Ty,
}

impl<A: Allocator> Emit<'_, '_, '_, A> {
    fn begin(&mut self, kind: BlockKind) -> Result<(), CoroutineError> {
        self.func.block_starts.push(index_word(self.func.ops.len())?);
        self.func.block_kinds.push(kind.to_byte());
        Ok(())
    }

    /// Appends an instruction with the columns given.
    fn raw(&mut self, op: Op, flags: u8, ty: Ty, data: u32, attrs: u32, loc: u32) -> Result<u32, CoroutineError> {
        let at = index_word(self.func.ops.len())?;
        self.func.ops.push(op.to_byte());
        self.func.flags.push(flags);
        self.func.tys.push(ty.0);
        self.func.data.push(data);
        self.func.attrs.push(attrs);
        self.func.locs.push(loc);
        Ok(at)
    }

    fn param(&mut self, at: usize) -> Result<(), CoroutineError> {
        let view = self.body.view;
        let made = self.raw(
            Op::Param,
            *view.flags.get(at).ok_or(CoroutineError::TooLarge)?,
            Ty(*view.tys.get(at).ok_or(CoroutineError::TooLarge)?),
            0,
            *view.attrs.get(at).ok_or(CoroutineError::TooLarge)?,
            *view.locs.get(at).ok_or(CoroutineError::TooLarge)?,
        )?;
        *self.map.get_mut(at).ok_or(CoroutineError::TooLarge)? = made;
        Ok(())
    }

    /// Appends an instruction of the pass's own: no flags, no memory promise (an access of
    /// alignment 1), its operands `words` as its layout has them.
    fn push(&mut self, op: Op, ty: Ty, words: &[u32], loc: u32) -> Result<u32, CoroutineError> {
        let data = match op.info().layout {
            Layout::None => 0,
            Layout::Data(_) => *words.first().ok_or(CoroutineError::TooLarge)?,
            Layout::Extra(_) => {
                let start = index_word(self.func.extra.len())?;
                self.func.extra.extend_from_slice(words);
                start
            }
        };
        self.raw(op, 0, ty, data, 0, loc)
    }

    /// The address `offset` bytes into the state.
    fn state_ptr(&mut self, offset: u32, loc: u32) -> Result<u32, CoroutineError> {
        if offset == 0 {
            return Ok(self.state);
        }
        let by = self.push(Op::Iconst, self.ptr_int, &[offset], loc)?;
        let state = self.state;
        self.push(Op::PtrAdd, Ty::PTR, &[state, by], loc)
    }

    fn store_tag(&mut self, tag: u32, loc: u32) -> Result<(), CoroutineError> {
        let (ty, offset, state) = (self.plan.layout.tag_ty, self.plan.layout.tag_offset, self.state);
        let tag = self.push(Op::Iconst, ty, &[tag], loc)?;
        let _ = self.push(Op::Store, Ty::NONE, &[tag, state, offset], loc)?;
        Ok(())
    }

    /// Rematerializes a `can_remat` SSA value (and any of its non-local operands) into the
    /// current block, caching each remade value once per block in `self.fetched`.
    fn fetch_remade(&mut self, root: u32, loc: u32) -> Result<(), CoroutineError> {
        let mut stack = [(0u32, false); 2 * MAX_REMAT_NODES];
        *stack.first_mut().ok_or(CoroutineError::TooLarge)? = (root, false);
        let mut len = 1usize;
        let view = self.body.view;
        while len > 0 {
            len -= 1;
            let &(value, ready) = stack.get(len).ok_or(CoroutineError::TooLarge)?;
            if value == self.body.shape.state_param {
                continue;
            }
            let at = crate::index(value);
            if self.body.block_of.get(at).copied() == Some(self.current)
                || self.fetched_in.get(at).copied() == Some(self.current)
            {
                continue;
            }
            let new = if matches!(view.op(at), Op::SlotAddr) {
                let slot = *view.data.get(at).ok_or(CoroutineError::TooLarge)?;
                let off = *self.plan.slot_offset.get(crate::index(slot)).ok_or(CoroutineError::TooLarge)?;
                self.state_ptr(off, loc)?
            } else if ready {
                self.copy(at)?
            } else {
                *stack.get_mut(len).ok_or(CoroutineError::TooLarge)? = (value, true);
                len += 1;
                let mut overflow = false;
                view.try_each_value(at, |op_v| {
                    if op_v == self.body.shape.state_param {
                        return;
                    }
                    let op_at = crate::index(op_v);
                    if self.body.block_of.get(op_at).copied() == Some(self.current)
                        || self.fetched_in.get(op_at).copied() == Some(self.current)
                    {
                        return;
                    }
                    if let Some(dst) = stack.get_mut(len) {
                        *dst = (op_v, false);
                        len += 1;
                    } else {
                        overflow = true;
                    }
                }).ok_or(CoroutineError::TooLarge)?;
                if overflow {
                    return Err(CoroutineError::TooLarge);
                }
                continue;
            };
            *self.fetched.get_mut(at).ok_or(CoroutineError::TooLarge)? = new;
            *self.fetched_in.get_mut(at).ok_or(CoroutineError::TooLarge)? = self.current;
        }
        Ok(())
    }

    /// Makes the body's `value` usable in the current block: nothing for a value used as it
    /// is made, else a load from its field or the value made again, once per block.
    fn fetch(&mut self, value: u32, loc: u32) -> Result<(), CoroutineError> {
        let at = crate::index(value);
        if at < self.body.entry_params {
            return Ok(());
        }
        let home = *self.plan.home.get(at).ok_or(CoroutineError::TooLarge)?;
        if home == DIRECT
            || *self.body.block_of.get(at).ok_or(CoroutineError::TooLarge)? == self.current
            || *self.fetched_in.get(at).ok_or(CoroutineError::TooLarge)? == self.current
        {
            return Ok(());
        }
        if home == REMADE {
            return self.fetch_remade(value, loc);
        }
        let view = self.body.view;
        let ty = Ty(*view.tys.get(at).ok_or(CoroutineError::TooLarge)?);
        let state = self.state;
        let new = if cfg!(test) && self.plant == Plant::NoReloadOnCancel && self.which == Which::Drop {
            // Planted (test builds only): a cancel path's value is not loaded.
            self.push(Op::Uninit, ty, &[], loc)?
        } else if ty == Ty::I1 {
            let byte = self.push(Op::Load, Ty::I8, &[state, home], loc)?;
            self.push(Op::Trunc, Ty::I1, &[byte], loc)?
        } else {
            self.push(Op::Load, ty, &[state, home], loc)?
        };
        *self.fetched.get_mut(at).ok_or(CoroutineError::TooLarge)? = new;
        *self.fetched_in.get_mut(at).ok_or(CoroutineError::TooLarge)? = self.current;
        Ok(())
    }

    /// Stores the body's value `at`, just made here, to its field, if it has one.
    fn spill(&mut self, at: usize) -> Result<(), CoroutineError> {
        let home = *self.plan.home.get(at).ok_or(CoroutineError::TooLarge)?;
        if home == DIRECT || home == REMADE {
            return Ok(());
        }
        let view = self.body.view;
        let (loc, state, made) = (*view.locs.get(at).ok_or(CoroutineError::TooLarge)?, self.state, *self.map.get(at).ok_or(CoroutineError::TooLarge)?);
        let stored = match Ty(*view.tys.get(at).ok_or(CoroutineError::TooLarge)?) == Ty::I1 {
            true => self.push(Op::Zext, Ty::I8, &[made], loc)?,
            false => made,
        };
        let _ = self.push(Op::Store, Ty::NONE, &[stored, state, home], loc)?;
        Ok(())
    }

    /// Copies the body's instruction `at`, its operands as this output names them.
    fn copy(&mut self, at: usize) -> Result<u32, CoroutineError> {
        let view = self.body.view;
        let op = view.op(at);
        let inst = index_word(at)?;
        let ty = Ty(*view.tys.get(at).ok_or(CoroutineError::TooLarge)?);
        let new = index_word(self.func.ops.len())?;
        let data = match op.info().layout {
            Layout::None => 0,
            Layout::Data(field) => {
                let word = *view.data.get(at).ok_or(CoroutineError::TooLarge)?;
                match field {
                    Field::Value if *self.fetched_in.get(crate::index(word)).ok_or(CoroutineError::TooLarge)? == self.current => {
                        *self.fetched.get(crate::index(word)).ok_or(CoroutineError::TooLarge)?
                    }
                    Field::Value => {
                        self.fixups.try_push((new, true)).map_err(|e| CoroutineError::Allocation(e.why))?;
                        word
                    }
                    Field::Slot => *self.plan.slot_row.get(crate::index(word)).ok_or(CoroutineError::TooLarge)?,
                    Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
                    | Field::Ref | Field::Sig | Field::Intrinsic | Field::Asm | Field::Block
                    | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const
                    | Field::Cases => word,
                }
            }
            Layout::Extra(fields) => {
                let start = index_word(self.func.extra.len())?;
                let words = view.extra.get(crate::index(*view.data.get(at).ok_or(CoroutineError::TooLarge)?)..).ok_or(CoroutineError::TooLarge)?;
                rewrite_fields(words, fields, ty, view.tys, self)
                    .map_err(|error| error.at(inst, op))?;
                start
            }
        };
        self.raw(
            op,
            *view.flags.get(at).ok_or(CoroutineError::TooLarge)?,
            ty,
            data,
            *view.attrs.get(at).ok_or(CoroutineError::TooLarge)?,
            *view.locs.get(at).ok_or(CoroutineError::TooLarge)?,
        )
    }

    /// The body's instruction `at`, not a parameter, as this output has it.
    fn inst(&mut self, at: usize) -> Result<(), CoroutineError> {
        let view = self.body.view;
        let op = view.op(at);
        let inst = index_word(at)?;
        let loc = *view.locs.get(at).ok_or(CoroutineError::TooLarge)?;
        if matches!(op, Op::SlotAddr | Op::SlotLive | Op::SlotDead) {
            let offset = *self.plan.slot_offset.get(crate::index(*view.data.get(at).ok_or(CoroutineError::TooLarge)?)).ok_or(CoroutineError::TooLarge)?;
            if offset != NONE {
                // A kept slot is a field: its address is the state's plus its offset,
                // and its storage is the state's.
                if op == Op::SlotAddr {
                    *self.map.get_mut(at).ok_or(CoroutineError::TooLarge)? = self.state_ptr(offset, loc)?;
                }
                return Ok(());
            }
        } else if op == Op::Suspend {
            let mut o = view.operands(at);
            let point = o.imm();
            let _ = o.block();
            let _ = o.block();
            let pending = o.values();
            for value in pending.iter() {
                self.fetch(value.0, loc)?;
            }
            // Planted (test builds only): the tag is not stored before the return.
            if !(cfg!(test) && self.plant == Plant::TagAfterReturn) {
                let rank = self.body.suspends.partition_point(|s| s.point < point);
                self.store_tag(FIRST_POINT + index_word(rank)?, loc)?;
            }
            let start = index_word(self.func.extra.len())?;
            self.func.extra.push(index_word(pending.len())?);
            for value in pending.iter() {
                self.put_value(value.0).map_err(|error| error.at(inst, op))?;
            }
            let _ = self.raw(Op::Return, 0, Ty::NONE, start, 0, loc)?;
            return Ok(());
        } else if op == Op::Cancelled {
            let _ = self.push(Op::Return, Ty::NONE, &[0], loc)?;
            return Ok(());
        }
        let mut fetched = Ok(());
        view.try_each_value(at, |value| {
            if fetched.is_ok() {
                fetched = self.fetch(value, loc);
            }
        }).ok_or(CoroutineError::TooLarge)?;
        fetched?;
        if op == Op::Return {
            self.store_tag(RETURNED, loc)?;
        }
        // An unwind out of a poll leaves the state `Panicked` (coroutine_unwind.rs). Planted
        // (test builds only): the store left out.
        if op == Op::Resume && !(cfg!(test) && self.plant == Plant::NoPoisonOnUnwind) {
            self.store_tag(PANICKED, loc)?;
        }
        *self.map.get_mut(at).ok_or(CoroutineError::TooLarge)? = self.copy(at)?;
        // An invoke's value is defined in its normal block and stored there
        // (`spill_invoked`): a store here would follow the terminator.
        if !matches!(op, Op::Invoke | Op::InvokeIndirect) {
            self.spill(at)?;
        }
        Ok(())
    }
}

enum RewriteError {
    Invalid(&'static str),
    Coroutine(CoroutineError),
}

impl RewriteError {
    fn at(self, inst: u32, op: Op) -> CoroutineError {
        match self {
            Self::Invalid(why) => CoroutineError::Refused { inst, op, why },
            Self::Coroutine(error) => error,
        }
    }
}

impl<A: Allocator> RewriteSink for Emit<'_, '_, '_, A> {
    type Error = RewriteError;

    /// Appends, to `extra`, the word that stands for the body's `value` in the current block.
    fn put_value(&mut self, value: u32) -> Result<(), Self::Error> {
        if *self.fetched_in.get(crate::index(value)).ok_or(RewriteError::Invalid("invalid operand index"))? == self.current {
            self.func.extra.push(*self.fetched.get(crate::index(value)).ok_or(RewriteError::Invalid("invalid operand index"))?);
        } else {
            let place = index_word(self.func.extra.len()).map_err(RewriteError::Coroutine)?;
            self.fixups.try_push((place, false))
                .map_err(|error| RewriteError::Coroutine(CoroutineError::Allocation(error.why)))?;
            self.func.extra.push(value);
        }
        Ok(())
    }

    fn put_block(&mut self, block: u32) -> Result<(), Self::Error> {
        let to = self.block_map.get(crate::index(block)).copied().filter(|&to| to != NONE)
            .ok_or(RewriteError::Invalid("edge leads outside the blocks held by this output"))?;
        self.func.extra.push(to);
        Ok(())
    }

    fn put_slot(&mut self, slot: u32) -> Result<(), Self::Error> {
        self.func.extra.push(*self.plan.slot_row.get(crate::index(slot)).ok_or(RewriteError::Invalid("invalid operand index"))?);
        Ok(())
    }

    fn push_word(&mut self, word: u32) {
        self.func.extra.push(word);
    }

    fn push_words(&mut self, words: &[u32]) {
        self.func.extra.extend_from_slice(words);
    }
}

/// Makes `which` of the two functions.
fn emit<'s, A: Allocator + Clone>(
    body: &Body<'_, 's>,
    plan: &Plan<'s>,
    which: Which,
    plant: Plant,
    alloc: Alloc<'s>,
    out_alloc: A,
) -> Result<Func<A>, CoroutineError> {
    let view = body.view;
    let blocks = view.blocks();
    // The body's tables; the instructions and blocks are made below.
    let mut func = view.to_func_in(out_alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();
    func.slots.clear();
    func.variables.clear();
    for (slot, rec) in view.slots.iter().enumerate() {
        if *plan.slot_row.get(slot).ok_or(CoroutineError::TooLarge)? != NONE {
            func.slots.push(*rec);
        }
    }
    // Owed: a kept local's debug row (the module's "Owed").
    for var in view.variables {
        let row = *plan.slot_row.get(crate::index(var.slot)).ok_or(CoroutineError::TooLarge)?;
        if row != NONE {
            let mut var = *var;
            var.slot = row;
            func.variables.push(var);
        }
    }
    if which == Which::Drop {
        // `(ptr)`, of the body's convention: the body's own row if it has one.
        let own = view.sigs.get(crate::index(view.head.sig)).ok_or(CoroutineError::TooLarge)?;
        let param = ParamRec { facts: 0, ty: Ty::PTR.0, ext: Ext::None.to_byte(), kind: ParamKind::Value.to_byte() };
        let found = view.sigs.iter().position(|rec| {
            rec.params == 1 && rec.rets == 0 && rec.conv == own.conv && rec.bits == 0 && view.sig_params.get(crate::index(rec.first)) == Some(&param)
        });
        func.head.sig = match found {
            Some(row) => index_word(row)?,
            None => {
                let row = index_word(func.sigs.len())?;
                let first = index_word(func.sig_params.len())?;
                func.sigs.push(SigRec { first, params: 1, rets: 0, conv: own.conv, bits: 0, pad: [0; 2] });
                func.sig_params.push(param);
                row
            }
        };
    }
    // Block 0 is the head; then the body's blocks this output holds, in the body's order;
    // then the blocks of the pass's own.
    let held = match which {
        Which::Poll => &body.in_poll,
        Which::Drop => &body.in_drop,
    };
    let mut block_map = try_filled(blocks, NONE, alloc)?;
    let mut tail = 1u32;
    for b in (0..blocks).filter(|&b| held.get(b) == Some(&true)) {
        *block_map.get_mut(b).ok_or(CoroutineError::TooLarge)? = tail;
        tail = tail.checked_add(1).ok_or(CoroutineError::TooLarge)?;
    }
    let ptr_int = Ty::int(view.head.ptr_bits).unwrap_or(Ty::I64);
    let mut e = Emit {
        body,
        plan,
        which,
        plant,
        func,
        map: try_filled(view.len(), NONE, alloc)?,
        block_map,
        state: NONE,
        current: NONE,
        fetched: try_filled(view.len(), NONE, alloc)?,
        fetched_in: try_filled(view.len(), NONE, alloc)?,
        fixups: guard_vec(cap::Vec::new(), alloc),
        ptr_int,
    };
    // The head: the parameters, the tag, the switch.
    e.begin(BlockKind::Normal)?;
    let state_in_body = crate::index(body.shape.state_param);
    match which {
        Which::Poll => {
            for at in view.params(Block(0)) {
                e.param(at)?;
            }
        }
        Which::Drop => *e.map.get_mut(state_in_body).ok_or(CoroutineError::TooLarge)? = e.push(Op::Param, Ty::PTR, &[], 0)?,
    }
    e.state = *e.map.get(state_in_body).ok_or(CoroutineError::TooLarge)?;
    let (tag_ty, tag_offset, state) = (plan.layout.tag_ty, plan.layout.tag_offset, e.state);
    let tag = e.push(Op::Load, tag_ty, &[state, tag_offset], 0)?;
    // The switch's words: the scrutinee, the default target, the cases by rising tag.
    let word_count = body.suspends.len().checked_mul(3).and_then(|n| n.checked_add(13)).ok_or(CoroutineError::TooLarge)?;
    let mut words = try_scratch_vec(word_count, alloc)?;
    let case = |words: &mut GuardedVec<'s, u32>, tag: u32, to: u32| words.extend_from_slice(&[tag, to, 0]);
    match which {
        Which::Poll => {
            // A finished state goes to its block of `Panics` when the builder passed one; it
            // without one, and any tag that names no state, to the trap.
            let finished = body.panics.by_tag();
            let given = index_word(finished.iter().filter(|it| it.1.is_some()).count())?;
            words.extend_from_slice(&[tag, tail, 0, 1 + given + plan.layout.points]);
            case(&mut words, UNRESUMED, *e.block_map.get(0).ok_or(CoroutineError::TooLarge)?);
            for (code, block) in finished {
                if let Some(block) = block {
                    case(&mut words, code, *e.block_map.get(block.index()).ok_or(CoroutineError::TooLarge)?);
                }
            }
            for (i, suspend) in body.suspends.iter().enumerate() {
                // Planted (test builds only): tag `k` resumes at the next point's block.
                let from = match cfg!(test) && plant == Plant::ResumeNext {
                    true => body.suspends.get((i + 1) % body.suspends.len()).ok_or(CoroutineError::TooLarge)?,
                    false => suspend,
                };
                case(&mut words, FIRST_POINT + index_word(i)?, *e.block_map.get(crate::index(from.resume)).ok_or(CoroutineError::TooLarge)?);
            }
        }
        Which::Drop => {
            // `tail` returns; `tail + 1` traps on a tag that names no state.
            words.extend_from_slice(&[tag, tail.checked_add(1).ok_or(CoroutineError::TooLarge)?, 0, 3 + plan.layout.points]);
            case(&mut words, UNRESUMED, *e.block_map.get(body.shape.unresumed.index()).ok_or(CoroutineError::TooLarge)?);
            case(&mut words, RETURNED, tail);
            case(&mut words, PANICKED, tail);
            for (i, suspend) in body.suspends.iter().enumerate() {
                case(&mut words, FIRST_POINT + index_word(i)?, *e.block_map.get(crate::index(suspend.cancel)).ok_or(CoroutineError::TooLarge)?);
            }
        }
    }
    let _ = e.push(Op::Switch, Ty::NONE, &words, 0)?;
    // The body's blocks.
    for b in (0..blocks).filter(|&b| held.get(b) == Some(&true)) {
        e.begin(view.block_kind(Block(index_word(b)?)))?;
        e.current = index_word(b)?;
        let params = view.params(Block(index_word(b)?));
        // The entry's parameters are the head's.
        if b != 0 {
            for at in params.start..params.end {
                e.param(at)?;
            }
            for at in params.start..params.end {
                e.spill(at)?;
            }
        }
        if *body.invoked.get(b).ok_or(CoroutineError::TooLarge)? != NONE {
            e.spill_invoked(crate::index(*body.invoked.get(b).ok_or(CoroutineError::TooLarge)?))?;
        }
        for at in params.end..view.block(Block(index_word(b)?)).end {
            e.inst(at)?;
        }
    }
    // The pass's own blocks.
    match which {
        Which::Poll => {
            e.begin(BlockKind::Cold)?;
            let _ = e.push(Op::Trap, Ty::NONE, &[RESUMED_TRAP], 0)?;
        }
        Which::Drop => {
            e.begin(BlockKind::Normal)?;
            let _ = e.push(Op::Return, Ty::NONE, &[0], 0)?;
            e.begin(BlockKind::Cold)?;
            let _ = e.push(Op::Trap, Ty::NONE, &[TAG_TRAP], 0)?;
        }
    }
    // Every value of the body named in a copied operand becomes its value here.
    let Emit { mut func, map, fixups, .. } = e;
    for &(place, in_data) in fixups.iter() {
        let word = match in_data {
            true => func.data.get_mut(crate::index(place)).ok_or(CoroutineError::TooLarge)?,
            false => func.extra.get_mut(crate::index(place)).ok_or(CoroutineError::TooLarge)?,
        };
        let to = *map.get(crate::index(*word)).ok_or(CoroutineError::TooLarge)?;
        if to == NONE {
            return Err(CoroutineError::NotCarried { value: *word, function: which });
        }
        *word = to;
    }
    if u32::try_from(func.ops.len()).is_err() || u32::try_from(func.extra.len()).is_err() {
        return Err(CoroutineError::TooLarge);
    }
    // As the builder does: the output is checked in debug builds.
    if cfg!(debug_assertions) {
        verify::verify_in(func.view(), func.allocator()).map_err(|error| CoroutineError::Output(which, error))?;
    }
    Ok(func)
}

#[cfg(test)]
mod frame_tests {
    use super::{
        Block, BlockKind, CoroutineError, Erased, Func, Op, Panics, Region, Shape, Ty,
        canonical_view_digest, split, split_in,
    };
    use crate::tests::must_ok_msg;
    use blaze_own::testing::TestHeap;
    use crate::{Builder, Flags, Full, builder::{MemAttrs, Param, Variadic}, func::Conv};

    const SHAPE: Shape = Shape { state_param: 0, prefix_size: 0, prefix_align: 0, unresumed: Block(3) };

    fn body(carry: Option<Op>) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let [entry, resume, cancel, unresumed] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let _state = b.param(Ty::PTR);
        let saved = b.stack_save();
        let eight = b.iconst(Ty::I64, 8);
        let addr = b.dyn_alloca(eight, eight);
        if carry.is_none() {
            b.store(Flags::NONE, eight, addr, 0, MemAttrs::default());
            let _read = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::default());
            b.stack_restore(saved);
        }
        b.suspend(u32::MAX, resume, cancel, &[]);
        b.begin(resume);
        if carry == Some(Op::DynAlloca) {
            b.store(Flags::NONE, eight, addr, 0, MemAttrs::default());
        }
        b.ret(&[]);
        b.begin(cancel);
        if carry == Some(Op::StackSave) {
            b.stack_restore(saved);
        }
        b.cancelled();
        b.begin(unresumed);
        b.cancelled();
        must_ok_msg(b.finish_checked(), "valid coroutine input")
    }

    #[test]
    fn poll_stack_cannot_cross_resume_or_cancel() {
        for expected in [Op::DynAlloca, Op::StackSave] {
            let func = body(Some(expected));
            assert!(matches!(
                split(func.view(), SHAPE, TestHeap),
                Err(CoroutineError::Refused { op, .. }) if op == expected
            ));
        }
    }

    #[test]
    fn poll_stack_cannot_escape_through_a_store_before_suspend() {
        for expected in [Op::DynAlloca, Op::StackSave] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let [entry, store, pending, resume, cancel, unresumed] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let state = b.param(Ty::PTR);
            let ptr = if expected == Op::DynAlloca {
                let eight = b.iconst(Ty::I64, 8);
                b.dyn_alloca(eight, eight)
            } else {
                b.stack_save()
            };
            let frozen = b.unary(Op::Freeze, Flags::NONE, ptr);
            b.jump((store, &[frozen]));
            b.begin(store);
            let arg = b.param(Ty::PTR);
            b.store(Flags::NONE, arg, state, 0, MemAttrs::default());
            b.jump((pending, &[]));
            b.begin(pending);
            b.suspend(0, resume, cancel, &[]);
            b.begin(resume);
            let _reloaded = b.load(Ty::PTR, Flags::NONE, state, 0, MemAttrs::default());
            b.ret(&[]);
            b.begin(cancel);
            b.cancelled();
            b.begin(unresumed);
            b.cancelled();
            let func = must_ok_msg(b.finish_checked(), "valid coroutine input");
            let shape = Shape { unresumed, prefix_size: 8, ..SHAPE };
            assert!(matches!(
                split(func.view(), shape, TestHeap),
                Err(CoroutineError::Refused { op, .. }) if op == expected
            ));
        }
    }

    #[test]
    fn refused_stamp_growth_clears_stale_ids_and_releases_storage() {
        use blaze_own::testing::{Counting, FailAt};

        let func = body(None);
        let counts = Counting::new(TestHeap);
        let failures = FailAt::never(&counts);
        let arena = Erased::new(&failures);
        {
            let mut owner = must_ok_msg(split(func.view(), SHAPE, arena.handle()), "local stack use");
            assert_eq!(owner.layout().suspend_point_ids.len(), 1);
            owner.test_layout_mut().points = 1024;
            failures.fail_at(failures.seen());
            assert!(matches!(
                owner.restamp(canonical_view_digest(&func.view())),
                Err(CoroutineError::Allocation(blaze_own::AllocFailure::Refused { .. }))
            ));
            assert!(owner.layout().suspend_point_ids.is_empty());
        }
        must_ok_msg(counts.check(), "failed restamp releases layout storage");
    }

    #[test]
    fn oversized_stamp_table_reports_refusal_and_clears_stale_ids() {
        let func = body(None);
        let mut owner = must_ok_msg(split(func.view(), SHAPE, TestHeap), "local stack use");
        owner.test_layout_mut().points = u32::MAX;
        assert_eq!(
            owner.restamp(canonical_view_digest(&func.view())),
            Err(CoroutineError::StampStorage { points: u32::MAX })
        );
        assert!(owner.layout().suspend_point_ids.is_empty());
    }

    #[test]
    fn sparse_point_uses_one_tag_and_local_stack_dies_before_suspend() {
        let func = body(None);
        let owner = must_ok_msg(split(func.view(), SHAPE, TestHeap), "local stack use");
        let layout = owner.layout();
        assert_eq!((layout.points, layout.tag_ty, layout.suspend_point_ids.len()), (1, Ty::I8, 1));
        let region = Region { start: 0, end: 8, tag_offset: 8, tag_ty: Ty::I8, size: 9, align: 0 };
        for tag_offset in [7, 9, u32::MAX] {
            let bad = Region { tag_offset, ..region };
            assert!(matches!(
                split_in(func.view(), SHAPE, Panics::NONE, bad, &[], TestHeap),
                Err(CoroutineError::RegionTag { points: 1 })
            ));
        }
    }
}
