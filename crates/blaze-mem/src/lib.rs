//! Memory the way a game engine manages it (docs/plan/design/memory.md): every byte comes
//! from an allocator chosen by how long it lives, and the warm loop never calls the
//! general-purpose allocator.
//!
//! | lifetime | allocator |
//! |---|---|
//! | a task (one query run, one codegen unit, one stencil emit) | [`Frame`]: a bump pointer over a chain of 2 MB chunks and spans, a frame per task (an inner task starts in the rest of its outer task's chunk), with [`Marker`]s and reset; [`frame::task`] hands each task one |
//! | a request (an edit, a build, a test run) | [`Arena`]: chunked, shared by the request's tasks, each bumping in blocks of its own through an [`ArenaLocal`] |
//! | a view's revision | [`Revisions`]: two arenas, the next revision built while the current one is read, the old one reused once no task can still read it ([`blaze_reclaim`]) |
//! | fixed-size objects that come and go across workers | [`Pool`]: a slab per type with free lists, a worker's [`Cache`] in front, refilled and returned 64 at a time |
//! | objects one owner names by ID (plane tasks, I/O operations, timers, watch slots) | [`Slab`] with generational [`Handle`]s: a stale handle is detected, not dereferenced |
//! | chunks shared by several owners, copied on write | [`pool::Shared`]: a pooled `Arc`, the last owner returns the slot |
//! | objects retired while readers may hold them | [`pool::Limbo`]: kept in their slots until their grace passes, then back to the pool |
//! | tables, interners and columns | [`Frame::table`] (one frame), [`AppendVec`] (one writer, lock-free readers) and [`Column`] (any number of appenders): address space reserved up front, pages committed as they grow, never moved; the big, randomly read ones on huge pages ([`huge`]) |
//! | per-call scratch | [`scratch`]: buffers per worker, grown once to their high-water mark, lent for a closure or until dropped |
//! | values kept past every request, each dying when its owner drops it (a parsed tree, a file's bytes in the VFS, a query's token tree) | [`Kept`]: an `Allocator` over [`blocks`], counted to the tag it names |
//! | a whole program or test: the root every handle is borrowed from | [`Root`]: one reservation in size classes with free lists, made at the entry's or the test's top and handed down as `Alloc<'_>`/`SharedAlloc<'_>` (D102: no ambient heap) |
//! | tables made and dropped whole, grown by a new one twice the last | [`blocks`] in size classes (four to a doubling) from a region per class, recycled through stacks with lock-free pushes and serialized pops. [`blocks::Slice`] is `Box<[T]>` in one |
//!
//! Owned text takes its allocator too ([`text`]): [`String<A>`](String), and on unix
//! [`OsString<A>`](OsString) and [`PathBuf<A>`](PathBuf), each over a `Vec<u8, A>`, with
//! [`text::format`] for formatting into a task's `String<&Frame>`.
//!
//! Every allocator is tagged with its subsystem ([`Tag`]); [`tag`] keeps live bytes, the
//! high-water mark and the bytes handed out per tag, which memory admission and the agent API
//! read ([`tag::snapshot`]), against a budget per tag ([`tag::set_budget`]).
//!
//! The allocators that hand out raw memory implement [`std::alloc::Allocator`], so
//! `Vec<T, &Frame>` and `Vec<T, &ArenaLocal<'_>>` work. Their memory comes from the operating
//! system through [`Region`]s and the [`chunks`] cache, never from the global allocator: a
//! warm frame, arena, pool or slab makes no call to it (the allocation-budget tests hold them
//! to zero).
//!
//! Rounding to power-of-two alignments is [`align`]'s, one copy for the whole tree; the
//! SwissTable group probe every interner shares is [`swiss`]'s.
//!
//! Nothing here limits memory: a commit the kernel refuses is a typed [`MemError`], and the
//! kernel's limit is the one ceiling. A bound below it is a share of its parent's ([`bound`]:
//! `frame.child(ChildOpts { name, share }, tag)`), and a full allocator says who it is, its
//! bound, its use and its parent (`blaze_own::alloc_ref::Describe::refusal`).
//!
//! The store's buffer pool reads and gives back pages of one sparse [`Region`] by ranges
//! ([`Region::reuse`], [`Region::evict`]), counted to [`Tag::Pool`], and uses [`racy`] for atomic copies.
//! Only on Linux may those reads overlap eviction.
//!
//! Unsafe code is confined to [`os`] (the kernel's virtual memory), [`racy`], the few lines in each
//! allocator that turn a committed address into a typed place; every block says which
//! invariant holds and where it is upheld (docs/plan/design/unsafe.md).

#![feature(allocator_ext)]
// Each allocator's own account of a refusal (`blaze_own::alloc_ref::Describe` for `Frame`,
// `Root`, `SharedBump`) specializes blaze-own's blanket `None`: concrete types only, within
// `min_specialization`'s sound subset (blaze-own spec.rs's notes).
#![feature(min_specialization)]
// blaze's lints (`blaze::process_static`, ...) name their tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "blaze's allocators: the kernel's virtual memory (`os`), racy copies of bytes an evictor may drop (`racy`), and the lines of each allocator that turn a committed address into a typed place, each block naming the invariant it relies on"
)]

/// Slot numbers are u32 even on hosts with a wider address space.
#[inline]
pub(crate) const fn index(value: u32) -> usize {
    #[cfg(target_pointer_width = "32")]
    { usize::from_le_bytes(value.to_le_bytes()) }
    #[cfg(target_pointer_width = "64")]
    {
        let [a, b, c, d] = value.to_le_bytes();
        usize::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
}

pub mod align;
pub mod append;
pub mod arena;
pub mod blocks;
pub mod bound;
pub mod chunk_bump;
pub mod chunks;
pub mod column;
pub mod counted;
mod error;
pub mod frame;
pub mod handle;
pub mod hardened;
pub mod host;
pub mod huge;
pub mod lexical_region;
mod os;
pub mod pool;
pub mod racy;
pub mod region;
mod region_column;
pub mod revision;
pub mod root;
pub mod scratch;
mod stack;
/// The SwissTable group probe, a crate of its own below this one (`blaze-swiss`), so the bottom
/// of the tree (`blaze-ids`) reaches it without this crate's dependencies.
pub use blaze_swiss as swiss;
pub mod syscalls;
mod sync;
pub mod tag;
pub mod text;

// Preserve the public formatting macros without a second copy of their definitions.
pub use blaze_own::{format_in, format_into};

pub use append::AppendVec;
pub use arena::{Arena, ArenaLocal};
pub use blocks::Kept;
pub use bound::{Child, ChildOpts, Lease, Share, SharedChild};
pub use chunk_bump::ChunkBump;
pub use column::{Block, Column};
pub use error::{HugetlbStep, MemError, OsError, SettingText, SysCode};
pub use frame::{Frame, Marker};
pub use hardened::{
    Corruption, CorruptionKind, GuardedSpan, HardenedConfig, HardenedError, QuarantineEntry,
    QuarantineRing, QuarantineViolation, RedzoneLayout, zeroize_bytes, zeroize_slice,
};
pub use root::SharedBump;
pub use host::HostMemory;
pub use handle::{Handle, Slab};
pub use pool::{Cache, Pool, Pooled, Shared};
pub use region::Region;
pub use revision::{Built, Revisions};
pub use root::{LiveAtDrop, Root, RootOpts, RootUsed};
pub use tag::Tag;
pub use text::{FromUtf8Error, String};
#[cfg(unix)]
pub use text::{OsString, PathBuf};

/// The size of a huge page on the machines blaze targets (x86-64's and arm64's 2 MB pages
/// with 4 KB base pages). Every Unix reservation is aligned to it, and a region of huge pages
/// commits whole ones past its first ([`huge`]).
pub const HUGE_PAGE: usize = 2 << 20;

/// The base page size of this machine (4 KB on x86-64 and most arm64 Linux, 16 KB on Apple
/// silicon). Regions commit in multiples of it.
pub fn page_size() -> usize {
    os::page_size()
}

/// Zeroes `slice`. Linux discards whole pages with `MADV_DONTNEED` and fills
/// the unaligned ends. Other targets fill the entire slice to keep its mapping
/// live. Returns the raw OS errno on failure.
///
/// # Safety
///
/// On Linux every whole host page in `slice` must belong to a private anonymous
/// `PROT_READ | PROT_WRITE` mapping exclusively owned by the caller. Discard with
/// `MADV_DONTNEED` must preserve allocator invariants. Exclude stack, static,
/// file-backed and shared pages.
pub unsafe fn decommit_zeroed(slice: &mut [u8]) -> Result<(), i32> {
    // SAFETY: the caller owns discardable private anonymous pages on Linux.
    // Elsewhere only the exclusive slice borrow is required.
    unsafe { os::decommit_zeroed(slice) }
}

#[cfg(all(test, not(blaze_check)))]
#[global_allocator]
static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;

#[cfg(test)]
#[track_caller]
fn ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("expected Ok, got Err({error:?})"),
    }
}

#[cfg(test)]
#[track_caller]
fn some<T>(value: Option<T>) -> T {
    match value {
        Some(value) => value,
        None => panic!("expected Some, got None"),
    }
}

#[cfg(all(test, not(blaze_check)))]
mod tests;

#[cfg(all(test, not(blaze_check)))]
mod root_tests;

#[cfg(all(test, blaze_check))]
mod model;
