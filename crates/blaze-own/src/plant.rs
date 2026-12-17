//! Planted bugs for the oracles' controls (rule 53, `the_oracle_catches_..`): a test sets one
//! for the length of a closure on its own thread, and the code it names misbehaves on purpose.
//! Compiled into tests only; the crate's code reads it through [`on`], which is `false` outside.

// Said again here (lib.rs declares the module under `cfg(test)`) so the file alone reads as
// test code: its `std::thread_local!` is the tests' (`blaze::std_use` is denied at the root).
#![cfg(test)]

use core::cell::Cell;

/// A bug a control plants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    /// Nothing planted: the code as it is.
    Clean,
    /// Unwind immediately after the next tracked deallocation returns.
    PanicAfterFree,
    /// `Vec::truncate` shortens the length but drops nothing it cut off.
    TruncateForgetsDrop,
    /// `Vec::retain` frees no element it removes.
    RetainForgetsDrop,
    /// `Arc::clone` hands out a second owner without raising the count.
    ArcCloneSkipsCount,
    /// `VecDeque::grow` forgets to move the wrapped part of the ring.
    DequeGrowKeepsWrap,
    /// The struct-of-arrays vector's growth copies every column but the last.
    SoaGrowSkipsColumn,
    /// The B-tree's merge of two internal nodes forgets the right one's last child (and the
    /// entry before it); the map's length follows, so only the entries tell.
    BTreeMergeForgetsChild,
    /// An `Alloc` handle's `grow` entry allocates a fresh block instead: the old bytes are lost
    /// and the old block is never freed.
    HandleGrowAllocates,
    /// `FrameVecIdx::remove_shift` takes the last element into the hole (a `remove_swap`), so the order
    /// after it changes.
    FrameRemoveSwaps,
    /// `FrameDeque`'s growth copies a full ring as it lies in the block, as if it never wrapped.
    FrameDequeGrowKeepsWrap,
    /// `FrameDeque::extend` puts each item it writes past the block's end at the front of the
    /// ring (the free slot before the head), not after the back.
    FrameDequeExtendWrapsToFront,
    /// An `Inline` buffer grows any of its blocks in place (`ExtendTop`), not only the newest:
    /// the grown block runs over the blocks after it.
    ExtendIgnoresTop,
    /// `FrameSortedMap`'s insert of a new key puts it at the end, not where the search left
    /// off, so the keys stop being sorted.
    FrameSortedInsertAppends,
    /// `FrameLists::pop_row` takes the row's end off but leaves its items, so the next row
    /// starts with them.
    FrameListsPopKeepsItems,
}

std::thread_local! {
    static PLANTED: Cell<Plant> = const { Cell::new(Plant::Clean) };
    static LOST: Cell<usize> = const { Cell::new(0) };
}

/// A planted bug lost `n` entries; the code that keeps a count takes them with [`take_lost`].
pub(crate) fn lose(n: usize) {
    LOST.with(|lost| lost.set(lost.get() + n));
}

/// The entries lost since the last call, the count reset.
pub(crate) fn take_lost() -> usize {
    LOST.with(|lost| lost.replace(0))
}

/// Whether `plant` is planted on this thread.
pub(crate) fn on(plant: Plant) -> bool {
    PLANTED.with(Cell::get) == plant
}

/// Allocator methods may never unwind. Inject in the owner after the call,
/// disarming first so that cleanup can release any remaining blocks.
pub(crate) fn after_free() {
    if on(Plant::PanicAfterFree) {
        PLANTED.with(|p| p.set(Plant::Clean));
        panic!("panic after deallocation");
    }
}

pub(crate) fn expect_unwind_after_free<R>(body: impl FnOnce() -> R) {
    with(Plant::PanicAfterFree, || {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(body));
        assert!(result.is_err() && on(Plant::Clean), "expected the injected panic after deallocation");
    });
}

/// Runs `body` with `plant` planted on this thread, and puts the clean code back after, a
/// panic out of `body` among the ways.
pub(crate) fn with<R>(plant: Plant, body: impl FnOnce() -> R) -> R {
    let before = PLANTED.with(|p| p.replace(plant));
    let _back = core::mem::DropGuard::new(before, |before| PLANTED.with(|p| p.set(before)));
    body()
}
