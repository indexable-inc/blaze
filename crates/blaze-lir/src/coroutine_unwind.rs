//! A panic inside a poll (ASYNC.md D-A5; a child of [`super`], the coroutine pass, so it
//! reads the pass's own tables).
//!
//! The Reference, "Panic": with `unwind`, "live objects in those frames that implement Drop
//! will have their drop methods called". The builder writes those drops as it writes them in
//! any function: a call that may unwind with something to drop is an `invoke` whose landing
//! block (a `cleanup` block) drops it and ends in `resume`. The split takes such bodies:
//!
//! - **Cleanup blocks.** An `invoke`'s landing block and every block reached from it is a
//!   cleanup block. It is copied into whichever output holds it like any block; a value live
//!   across a suspension into one is loaded from the state as on a cancel path (the `invoke`'s
//!   unwind edge carries the backward liveness walk to the suspend's resume or cancel block),
//!   while a value defined on the same side of every suspension still dominates the landing
//!   block directly. A cleanup path may not suspend, as a cancel path may not: refused by
//!   name, "a suspension in a cleanup path".
//! - **Poisoning.** Every `resume` is preceded by a store of [`PANICKED`] at the tag, so a
//!   state whose poll unwound is `Panicked`: the split's `drop` at `Panicked` returns at once
//!   (the cleanup already dropped what was live), and `poll` at `Panicked` goes to
//!   [`Panics::panicked`].
//! - **An invoke's value** is defined at the head of its normal block (the verifier's rule),
//!   so it is kept, when it is kept, by a store at the head of that block.
//! - **Finished states.** `poll` at `Returned` goes to [`Panics::returned`] and at `Panicked`
//!   to [`Panics::panicked`]: blocks of the body that call the library's
//!   `panic_const_async_fn_resumed` ("`async fn` resumed after completion",
//!   core/src/panicking.rs:199) and `panic_const_async_fn_resumed_panic` ("`async fn` resumed
//!   after panicking", :203). A program without those items (`no_core`) passes none, and
//!   `poll` traps [`super::RESUMED_TRAP`] there instead.
//!
//! Refused by name: a `catch` landing block (`catch_unwind` inside an `async` body, which the
//! builder refuses too: a caught unwind goes on in ordinary code, which nothing here has
//! been shown to split right).

use blaze_own::{Alloc, cap};
use crate::{guard_vec, GuardedVec};
use core::alloc::Allocator;

use super::{CoroutineError, DIRECT, Emit, PANICKED, Plant, REMADE, Shape, Split, try_filled, split_planted_with};
use crate::{Block, Op, Ty, View, func::BlockKind, func::NONE};

/// The two finished tags `poll` may go to a block of [`Panics`] on, by rising tag.
pub(super) const FINISHED: [u32; 2] = [super::RETURNED, PANICKED];

/// Where `poll` goes on a state that is already finished: blocks of the body that no edge of
/// it leads to, each calling the library's panic for that case (and never returning). `None`
/// keeps the trap [`super::RESUMED_TRAP`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Panics {
    /// `poll` of a `Returned` state: "`async fn` resumed after completion".
    pub returned: Option<Block>,
    /// `poll` of a `Panicked` state: "`async fn` resumed after panicking".
    pub panicked: Option<Block>,
}

/// [`super::split`] of a body that may unwind, `poll` going to `panics`' blocks on a finished
/// state.
pub fn split_with<A: Allocator + Clone>(
    view: View<'_>,
    shape: Shape,
    panics: Panics,
    alloc: A,
) -> Result<Split<A>, CoroutineError> {
    split_planted_with(view, shape, panics, Plant::None, alloc)
}

impl Panics {
    /// No blocks: `poll` traps on a finished state.
    pub const NONE: Panics = Panics { returned: None, panicked: None };

    /// The blocks by [`FINISHED`]'s order.
    pub(super) fn by_tag(self) -> [(u32, Option<Block>); 2] {
        let [returned, panicked] = FINISHED;
        [(returned, self.returned), (panicked, self.panicked)]
    }
}

/// What [`super::read`] learns of a body's unwind edges.
pub(super) struct Unwinds<'s> {
    /// The landing blocks of the body's `invoke`s, rising, each once: the cleanup paths'
    /// entries.
    pub(super) landings: GuardedVec<'s, u32>,
    /// Per block: the `invoke` whose normal block it is, [`NONE`] for another.
    pub(super) invoked: GuardedVec<'s, u32>,
}

/// Reads the body's `invoke`s: their landing blocks, and per normal block its `invoke`. An
/// invoke's value is defined at the head of its normal block, so `defined_in` (per
/// instruction, the block its value is defined in) names that block for it.
pub(super) fn unwinds<'s>(
    view: &View<'_>,
    defined_in: &mut [u32],
    alloc: Alloc<'s>,
) -> Result<Unwinds<'s>, CoroutineError> {
    let blocks = view.blocks();
    let mut landings = guard_vec(cap::Vec::new(), alloc);
    let mut invoked = try_filled(blocks, NONE, alloc)?;
    for b in 0..blocks {
        let at = view.terminator(Block(super::index_word(b)?));
        let op = view.op(at);
        if !matches!(op, Op::Invoke | Op::InvokeIndirect) {
            continue;
        }
        let mut o = view.operands(at);
        let _ = o.word();
        let _ = o.sig();
        let (normal, unwind) = (o.block(), o.block());
        if view.block_kind(unwind) == BlockKind::Catch {
            return Err(CoroutineError::Refused {
                inst: super::index_word(at)?,
                op,
                why: "an unwind edge to a `catch` block: `catch_unwind` in a coroutine body is not built",
            });
        }
        *defined_in.get_mut(at).ok_or(CoroutineError::TooLarge)? = normal.0;
        *invoked.get_mut(normal.index()).ok_or(CoroutineError::TooLarge)? = super::index_word(at)?;
        landings.try_push(unwind.0).map_err(|e| CoroutineError::Allocation(e.why))?;
    }
    landings.sort_unstable();
    landings.dedup();
    Ok(Unwinds { landings, invoked })
}

/// Checks [`Panics`]' blocks: each a block of the body, not the entry, not a landing block.
pub(super) fn check_panics(view: &View<'_>, panics: Panics) -> Result<(), CoroutineError> {
    for block in [panics.returned, panics.panicked].into_iter().flatten() {
        if block.index() >= view.blocks() || block.0 == 0 || view.block_kind(block).is_landing() {
            return Err(CoroutineError::Panics { block: block.0 });
        }
    }
    Ok(())
}

/// The roots `poll` holds the blocks reached from: the entry, then [`Panics`]' blocks.
pub(super) fn poll_roots(panics: Panics) -> ([u32; 3], usize) {
    let mut roots = [0u32; 3];
    let mut n = 1;
    for (slot, block) in roots.iter_mut().skip(1).zip([panics.returned, panics.panicked].into_iter().flatten()) {
        *slot = block.0;
        n += 1;
    }
    (roots, n)
}

/// Refuses a suspend in a cleanup block (`cleanup` per block).
pub(super) fn no_suspend_in_cleanup(view: &View<'_>, cleanup: &[bool]) -> Result<(), CoroutineError> {
    for (b, _) in cleanup.iter().enumerate().filter(|it| *it.1) {
        let at = view.terminator(Block(super::index_word(b)?));
        if view.op(at) == Op::Suspend {
            return Err(CoroutineError::Refused { inst: super::index_word(at)?, op: Op::Suspend, why: "a suspension in a cleanup path" });
        }
    }
    Ok(())
}

impl<A: Allocator> Emit<'_, '_, '_, A> {
    /// Stores the body's `invoke` value `invoke` to its field, if it has one, at the head of
    /// the invoke's normal block (the current one). The stored word names the body's value
    /// and is fixed up once every block is copied: the normal block may come before the
    /// invoke's own in the body's order.
    pub(super) fn spill_invoked(&mut self, invoke: usize) -> Result<(), CoroutineError> {
        let home = *self.plan.home.get(invoke).ok_or(CoroutineError::TooLarge)?;
        if home == DIRECT || home == REMADE {
            return Ok(());
        }
        let view = self.body.view;
        let (loc, state) = (*view.locs.get(invoke).ok_or(CoroutineError::TooLarge)?, self.state);
        if Ty(*view.tys.get(invoke).ok_or(CoroutineError::TooLarge)?) == Ty::I1 {
            // `zext`'s one operand is its `data` word.
            let byte = self.push(Op::Zext, Ty::I8, &[super::index_word(invoke)?], loc)?;
            self.fixups.try_push((byte, true)).map_err(|e| CoroutineError::Allocation(e.why))?;
            let _ = self.push(Op::Store, Ty::NONE, &[byte, state, home], loc)?;
        } else {
            // `store`'s first operand is the first word it puts in `extra`.
            let first = super::index_word(self.func.extra.len())?;
            let _ = self.push(Op::Store, Ty::NONE, &[super::index_word(invoke)?, state, home], loc)?;
            self.fixups.try_push((first, false)).map_err(|e| CoroutineError::Allocation(e.why))?;
        }
        Ok(())
    }
}
