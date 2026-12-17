//! Bounds that are shares of a parent's (docs/plan/design/bounds-have-parents.md, D228).
//!
//! A sub-allocator is made from the allocator whose work it serves, never beside it:
//! `frame.child(ChildOpts { name, share }, tag)` takes its share out of the frame's bound at
//! once ([`Frame::bound`] falls by it, the frame's bump end is pulled in), and the share comes
//! back when the child drops. So a frame's own use and its live children's bounds never sum past
//! the frame's limit, and a share that does not fit is refused when the child is made, naming the
//! parent, never later at some allocation of the child's. A child that fills its share says so
//! by name, with its parent ([`blaze_own::alloc_ref::Full`]): the parent's budget for it ran out.
//!
//! A share is a cap, not memory: a frame takes chunks as it is used, so granting a child 4 GiB
//! commits nothing.
//!
//! | child | made by | crosses threads |
//! |---|---|---|
//! | a frame | [`Frame::child`] | no |
//! | a [`SharedBump`] (a `Root`): its share reserved up front on the owning thread, then bumped in lock-free by any thread through the root's own shards | [`Frame::shared_child`] | yes (`&SharedBump`) |
//!
//! What cannot be said yet: a child of a frame made on another thread (a parallel worker's
//! per-call frame) needs a `Sync` budget, an atomic grant taken by compare-and-swap with its own
//! blaze-check model; a spawned task's frame as a share of its spawner's needs bstd's `Scope` to
//! take [`ChildOpts`]; a share that grows while its siblings idle is not one: shares are fixed
//! when made.

use core::ops::{Deref, DerefMut};
use core::panic::Location;

use blaze_own::alloc_ref::{Describe, Parent, Who};
use blaze_own::{Box, SharedAlloc};

use crate::{Frame, MemError, OsError, SharedBump, Tag};

/// What a child is: its name (what its [`Full`](blaze_own::alloc_ref::Full) says) and its share
/// of its parent's bound. Both stated; no default.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChildOpts {
    pub name: &'static str,
    pub share: Share,
}

/// How much of its parent's bound a child takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Share {
    /// `num / den` of the parent's limit ([`Frame::reserved`]), whatever its siblings took:
    /// refused when that is more than the parent has neither used nor granted.
    Fraction { num: usize, den: usize },
    /// All the parent has neither used nor granted: the parent hands out nothing more itself
    /// while the child lives.
    Rest,
}

impl Share {
    /// The bytes of the share of a parent whose limit is `limit` with `free` bytes neither used
    /// nor granted (refusing it when it does not fit is the grant's).
    ///
    /// # Panics
    ///
    /// For a fraction that is no part of a whole (`den` 0, `num` 0 or past `den`): a share
    /// written wrong in the code that states it, named.
    pub fn bytes(self, limit: usize, free: usize) -> usize {
        match self {
            Share::Rest => free,
            Share::Fraction { num, den } => {
                assert!(den != 0 && num != 0 && num <= den, "blaze-mem: a child's share of {num}/{den} is no part of its parent");
                // Divided first: `limit * num` may pass `usize`; the remainder below `den` is
                // the parent's.
                (limit / den) * num
            }
        }
    }
}

/// A share of a frame's bound, taken from it until this drops: what a child holds.
#[must_use = "dropping the lease gives the share back at once"]
pub struct Lease<'p> {
    parent: &'p Frame,
    bytes: usize,
    who: Who,
}

impl Lease<'_> {
    /// The share's bytes: the child's bound.
    pub fn bytes(&self) -> usize {
        self.bytes
    }

    /// Who the child is: its name, where it was made, its parent.
    pub fn who(&self) -> Who {
        self.who
    }
}

impl Drop for Lease<'_> {
    fn drop(&mut self) {
        self.parent.give_back(self.bytes);
    }
}

impl core::fmt::Debug for Lease<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Lease").field("who", &self.who).field("bytes", &self.bytes).finish()
    }
}

/// A frame whose bound is a share of its parent's, given back when it drops. It is a
/// [`Frame`] (`Deref`, `DerefMut`).
pub struct Child<'p> {
    /// First, so it drops (its blocks back) before the share goes back.
    frame: Frame,
    lease: Lease<'p>,
}

impl<'p> Child<'p> {
    /// The share and the frame apart, for an owner that holds a `Frame` by value
    /// (blaze-cli names/metered.rs). The share is given back when the [`Lease`] drops, so the
    /// owner keeps it as long as the frame: bound first (`let (_share, frame) = ..`), and
    /// before the frame's holder, it drops after both.
    pub fn split(self) -> (Lease<'p>, Frame) {
        let Child { frame, lease } = self;
        (lease, frame)
    }

    pub fn lease(&self) -> &Lease<'p> {
        &self.lease
    }
}

impl Deref for Child<'_> {
    type Target = Frame;

    fn deref(&self) -> &Frame {
        &self.frame
    }
}

impl DerefMut for Child<'_> {
    fn deref_mut(&mut self) -> &mut Frame {
        &mut self.frame
    }
}

/// A [`SharedBump`] whose reservation is a share of a frame's bound, given back when it drops.
/// The arena is boxed (its root's header is about 54 KiB, never kept on a worker's stack).
pub struct SharedChild<'p, 'a> {
    /// First, so the arena is unmapped before the share goes back.
    bump: Box<SharedBump, SharedAlloc<'a>>,
    lease: Lease<'p>,
}

impl<'p> SharedChild<'p, '_> {
    /// The arena, which any thread may allocate in.
    pub fn bump(&self) -> &SharedBump {
        &self.bump
    }

    pub fn lease(&self) -> &Lease<'p> {
        &self.lease
    }
}

impl Frame {
    /// A share of this frame's bound for a child named `opts.name`: taken now, given back when
    /// the [`Lease`] drops. Refused, naming this frame ([`MemError::Exhausted`], and its
    /// [`Describe`](blaze_own::alloc_ref::Describe) account), when the share is more than it
    /// has neither used nor granted.
    #[track_caller]
    pub fn lease(&self, opts: ChildOpts) -> Result<Lease<'_>, MemError> {
        let free = self.bound().saturating_sub(self.used());
        let bytes = opts.share.bytes(self.reserved(), free);
        self.grant(bytes)?;
        let parent = Parent { name: self.who().name, bound: self.reserved() };
        let who = Who { name: opts.name, at: Location::caller(), parent: Some(parent) };
        Ok(Lease { parent: self, bytes, who })
    }

    /// A frame of `tag` whose bound is a share of this one's ([`Frame::lease`]).
    #[track_caller]
    pub fn child(&self, opts: ChildOpts, tag: Tag) -> Result<Child<'_>, MemError> {
        let lease = self.lease(opts)?;
        let parent = Parent { name: self.who().name, bound: self.reserved() };
        let frame = Frame::child_of(lease.bytes, tag, opts.name, parent);
        Ok(Child { frame, lease })
    }

    /// A thread-safe arena of `tag` whose reservation is a share of this frame's bound
    /// ([`Frame::lease`]), boxed in `boxed_in`. The share is taken here, on the frame's thread;
    /// the arena's workers then bump in its root lock-free, never touching this frame. (The
    /// root rounds its reservation up to whole granules, so it may hand out up to one granule
    /// past the share.) Refused when the share does not fit, or the kernel refuses the
    /// reservation, or `boxed_in` cannot hold the arena header.
    #[track_caller]
    pub fn shared_child<'a>(&self, opts: ChildOpts, tag: Tag, boxed_in: SharedAlloc<'a>) -> Result<SharedChild<'_, 'a>, MemError> {
        let lease = self.lease(opts)?;
        let bump = SharedBump::new_as(lease.bytes, tag, lease.who)?;
        // On refusal the returned bump drops its reservation before the lease
        // restores the parent's share.
        let bump = Box::try_new_in(bump, boxed_in).map_err(|refused| {
            let bytes = match refused.why {
                blaze_own::AllocFailure::Refused { layout, .. } => layout.size(),
                blaze_own::AllocFailure::CapacityOverflow { what, len, additional } => {
                    return MemError::TooLarge { tag, what, wanted: len.saturating_add(additional) };
                }
            };
            if let Some(full) = boxed_in.refusal() {
                return MemError::Exhausted {
                    tag,
                    reserved: full.bound,
                    wanted: full.used.saturating_add(full.wanted),
                };
            }
            MemError::Reserve { tag, bytes, os: OsError::WholeRefused { bytes } }
        })?;
        Ok(SharedChild { bump, lease })
    }
}

#[cfg(test)]
mod tests {
    use core::alloc::Layout;

    use blaze_own::alloc_ref::Describe;

    use super::*;
    use crate::{Root, RootOpts};

    const MIB: usize = 1 << 20;

    fn half(name: &'static str) -> ChildOpts {
        ChildOpts { name, share: Share::Fraction { num: 1, den: 2 } }
    }

    fn quarter(name: &'static str) -> ChildOpts {
        ChildOpts { name, share: Share::Fraction { num: 1, den: 4 } }
    }

    /// Children's shares and the parent's own use never sum past the parent's limit: a share
    /// that does not fit is refused when the child is made, the parent's own bound falls by each
    /// share and comes back when the child drops. Removing `self.grant(bytes)?` from
    /// `Frame::lease` flips the refusal and every bound below.
    #[test]
    fn childrens_shares_and_the_parents_use_never_sum_past_its_limit() {
        let parent = Frame::with_reserve(4 * MIB, Tag::Other).expect("a parent");
        let a = parent.child(half("a"), Tag::Other).expect("half fits");
        let b = parent.child(quarter("b"), Tag::Other).expect("a quarter more fits");
        assert_eq!((a.reserved(), b.reserved()), (2 * MIB, MIB), "each child's bound is its share");
        assert_eq!(parent.bound(), MIB, "the parent keeps what it did not grant");
        match parent.child(half("c"), Tag::Other) {
            Err(MemError::Exhausted { reserved, .. }) => assert_eq!(reserved, MIB, "refused naming the parent's bound"),
            other => panic!("a half past a quarter left was {:?}", other.map(|c| c.reserved())),
        }
        assert!(parent.try_alloc_layout(Layout::from_size_align(MIB + 1, 1).expect("a layout")).is_err(), "the parent's own use stays within what it kept");
        drop(a);
        assert_eq!(parent.bound(), 3 * MIB, "a's share came back when it dropped");
        let rest = parent.child(ChildOpts { name: "rest", share: Share::Rest }, Tag::Other).expect("the rest");
        assert_eq!(rest.reserved(), 3 * MIB - parent.used(), "the rest is what is neither used nor granted");
        drop((b, rest));
        assert_eq!(parent.bound(), 4 * MIB, "every share is back");
    }

    /// A child that fills its share says who it is and whose budget it was a share of; a frame
    /// of the same bytes made as a root names no parent (the control: the parent comes from
    /// `Frame::child`, not from the size).
    #[test]
    fn a_full_child_names_itself_its_share_and_its_parent() {
        let parent = Frame::with_reserve(4 * MIB, Tag::Nameres).expect("a parent");
        let arena = parent.child(quarter("names arena"), Tag::Expand).expect("a quarter");
        let too_much = Layout::from_size_align(MIB + 1, 1).expect("a layout");
        assert!(arena.try_alloc_layout(too_much).is_err(), "past its share");
        let full = Describe::refusal(&*arena).expect("the child says it is full");
        assert_eq!((full.who.name, full.bound, full.wanted), ("names arena", MIB, MIB + 1));
        assert_eq!(full.who.parent, Some(Parent { name: Tag::Nameres.name(), bound: 4 * MIB }));
        assert!(full.who.at.file().ends_with("bound.rs"), "made here: {}", full.who.at);
        let words = std::format!("{full}");
        assert!(words.contains("a share of") && words.contains("the parent's budget for it ran out"), "{words}");

        let root = Frame::with_reserve(MIB, Tag::Expand).expect("a root of the same bytes");
        assert!(root.try_alloc_layout(too_much).is_err());
        let full = Describe::refusal(&root).expect("the root says it is full");
        assert_eq!(full.who.parent, None, "a root has no parent");
    }

    /// A grant pulls the parent's bump end in at once: with the rest of a parent's bound
    /// granted, not one more byte comes from the chunk it is in, though the chunk has room.
    /// Removing the end's clamp in `Frame::grant` lets the fast path hand it out.
    #[test]
    fn a_grant_pulls_in_the_parents_current_block() {
        let parent = Frame::with_reserve(64 * MIB, Tag::Other).expect("a parent");
        let one = Layout::from_size_align(1, 1).expect("a layout");
        assert!(parent.try_alloc_layout(one).is_ok(), "a chunk is current");
        let rest = parent.lease(ChildOpts { name: "all", share: Share::Rest }).expect("the rest");
        assert!(parent.try_alloc_layout(one).is_err(), "nothing past the bound, though the chunk has room");
        drop(rest);
        assert!(parent.try_alloc_layout(one).is_ok(), "the share came back");
    }

    /// A thread-safe child reserves its share and names its parent when full; dropping it
    /// gives the share back.
    #[test]
    fn a_shared_child_reserves_its_share_and_names_its_parent() {
        let home = Root::new(RootOpts::TEST_ARENA).expect("the test's root");
        let parent = Frame::with_reserve(64 * MIB, Tag::Nameres).expect("a parent");
        let arena = parent.shared_child(quarter("parallel arena"), Tag::Nameres, home.shared()).expect("a quarter");
        assert_eq!(parent.bound(), 48 * MIB);
        let alloc = SharedAlloc::of(arena.bump());
        let block = Layout::from_size_align(MIB, 16).expect("a layout");
        // Bounded: a 16 MiB share holds fewer than 32 blocks of 1 MiB; the arena frees them all
        // at its drop (`LiveAtDrop::Freed`).
        let refused = (0..32).any(|_| core::alloc::Allocator::allocate(&alloc, block).is_err());
        assert!(refused, "past its share");
        let full = Describe::refusal(&alloc).expect("the arena says it is full");
        assert_eq!(full.who.name, "parallel arena");
        assert_eq!(full.who.parent, Some(Parent { name: Tag::Nameres.name(), bound: 64 * MIB }));
        drop(arena);
        assert_eq!(parent.bound(), 64 * MIB, "the share came back");
    }
}
