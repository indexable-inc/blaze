//! blaze's own owning types, in place of Rust's `alloc` crate (docs/plan/design/bottom.md,
//! "Also decided on 2026-11-15": "no alloc! we should have our own").
//!
//! **Preferred default for all `#![blaze::sans_io]` ADTs (rule 11, `docs/plan/design/drop-with.md`):**
//! use **zero-stored-allocator branded collections** — never store `<A: Allocator>`, `Vec<T, A>`,
//! `String<A>`, `AVec`, `AString`, `ABox`, or `Alloc<'a>` inside structs/enums:
//!
//! - **Bump/frame lifetimes (`bstd::arena`):** [`FrameVec`], [`FrameString`], [`FrameSoa`],
//!   [`FrameLists`], [`FrameBuckets`], [`FrameBitCol`], [`FrameSmallTagCol`], [`FrameBox`],
//!   [`FrameDeque`], [`FrameSortedMap`], [`FrameSortedSet`], [`FrameTexts`], and
//!   `blaze_hash::{FrameMap, FrameSet}` — pass `&Arena<'a>` to mutating calls (O(1) bulk reclaim).
//! - **Heap/linear lifetimes (`bstd::brand`):** [`UnmanagedVec`] (`Small*`/`Large*`),
//!   [`UnmanagedString`] (`Small*`/`Large*`), [`UnmanagedSoa`], [`UnmanagedLists`],
//!   [`UnmanagedBuckets`], [`UnmanagedBitCol`], and [`UnmanagedSmallTagCol`] paired with
//!   [`Brand`]/[`with_brand`] and `&BrandedAlloc<'id, A>` + [`DropWith`] (canonical pattern:
//!   `crates/blaze-item-merkle`).
//!
//! The lower-level stored-allocator containers below ([`Vec<T, A>`], [`Box<T, A>`], [`String<A>`],
//! [`AVec`], [`AString`]) take their allocator with no default (`Vec::new_in(a)`, `Box::new_in(x, a)`)
//! and have no `Vec::new`/`Default`/`FromIterator`, so an implied allocator cannot be written; keep
//! them out of new `#![blaze::sans_io]` ADTs (`stored_alloc_adts` ratchet).
//!
//! | type | what |
//! |---|---|
//! | [`RawBuf`] | an uninitialized buffer of `T` and its allocator: the one place a buffer is allocated, grown, shrunk and freed |
//! | [`Vec`] | a growable array ([`vec_in!`]) |
//! | [`Box`] | one value, sized or not; unsizes to `Box<dyn Trait, A>` and `Box<[T], A>` |
//! | [`Arc`], [`arc::Weak`] | an atomically counted shared value |
//! | [`Rc`], [`rc::Weak`] | the same, counted on one thread |
//! | [`VecDeque`] | a ring buffer |
//! | [`SortedMap`], [`SortedSet`] | ordered by key, a sorted vector searched by halving: for small or read-mostly maps |
//! | [`SortedSlice`] | a zero-allocation borrowed proof wrapper over `&[(K, V)]` sorted ascending by key for O(log N) lookup |
//! | [`DisjointRanges`] | a zero-allocation borrowed proof wrapper over sorted disjoint inclusive `(u32, u32)` intervals with O(\|small\| log \|large\|) overlap |
//! | [`BTreeMap`], [`BTreeSet`] | ordered by key, a B-tree of 15-entry nodes, keys and values in separate columns: for large or insert-heavy maps |
//! | [`Heap4`] | a 4-ary min-heap in one vector, the priority queue; its plant on the [`planted`] seam |
//! | [`CloneIn`], [`Share`], [`DefaultIn`], [`FromIn`], [`IntoIn`], [`FromStrIn`] | std's `Clone`, `Default`, `From`, `Into` and `FromStr` with the allocator named; `Share` the copy that is another handle ([`make`]) |
//! | [`Cow`] | borrowed or owned, copied into the allocator the caller names when it must own |
//! | [`Soa`], [`soa!`] | a struct-of-arrays vector: one packed column per field in one allocation; the macro names its rows and columns |
//! | [`UnmanagedBitCol`], [`FrameBitCol`], [`UnmanagedSmallTagCol`], [`FrameSmallTagCol`], [`ArchetypeHandle`], [`archetypal!`] | zero-stored-allocator bit-packed boolean and small-tag columns (8x–64x smaller than `Vec<bool>`/`Vec<u8>`) and archetype-partitioned enum storage (`archetypal!`) |
//! | [`Lists`] | ragged rows (CSR) in two flat arrays: `items: Vec<T, A>` + `ends: Vec<u32, A>` (4 bytes per row) |
//! | [`String`], [`format_in!`], [`format_into!`] | UTF-8 text over [`Vec<u8, A>`](Vec); `blaze_mem` re-exports it, keeping only `OsString` and `PathBuf` |
//! | [`FixedVec`] | up to `N` values inline, no allocator; a push past `N` is refused with [`Full`], the value handed back |
//! | [`Packed`], [`Pack`] | values of different sizes end to end in one byte buffer, each its own size; iterated, not indexed, with an optional checkpoint every `K` values for seeking |
//! | [`Inline`] | an allocator over a buffer inside itself (`&Inline<BYTES>`), so any of these lives on the stack; refuses when full, never falls back |
//! | [`Brand`], [`BrandedAlloc`], [`BrandedBump`], [`DropWith`] | invariant lifetime brands (`with_brand`) and contextual teardown for unmanaged linear types (`docs/plan/design/drop-with.md`) |
//! | [`FrameVec`], [`UnmanagedVec`], [`UnmanagedString`], [`LenIdx`] | branded unmanaged vectors (aliases of [`FrameVecIdx`]/[`UnmanagedVecIdx`] at a fixed width, so `FrameVec::new()` infers it; `16 B` default `u32`, `12 B` `Small*` `u16` packing `(u32, Small*)` into `16 B`, `24 B` `Large*` `usize`; `Option` niche preserved) and unmanaged linear UTF-8 strings |
//! | [`Arena`], [`FrameString`], [`FrameSink`], [`FrameBytes`], [`FrameDeque`], [`FrameBox`] | arena-lived data that does not carry its allocator: the arena borrow as a one-word value whose lifetime is the brand (`put`, `put_slice`, `put_str`, for values that need no drop), a `16 B` string (`sink(&arena)` is its `Put`; `FrameVec<u8>::sink(&arena)` is the bytes' blaze-format `Put`), a `24 B` ring, an owning box whose drop runs the value's destructor and frees nothing (`8 B`, `16 B` for `[T]` and `dyn`); [`FrameSortedMap`]/[`FrameSortedSet`] the ordered ones over one sorted vector (`16 B`); [`FrameTexts`]/[`FrameLists`] many strings or rows in one buffer and `u32` ends (`32 B`); `blaze_hash::FrameMap`/`FrameSet` the hash maps (`UNMANAGED-RULES`) |
//! | [`ArenaBase`], [`Ref32`], [`ArenaVec`] | compressed 32-bit offset tier over a base-anchored 32 GiB slab (`4 B` `Ref32` & `Option<Ref32>`, `8 B` `ArenaVec<T, u16>` in one register) |
//! | [`OsStr`], [`HostPath`], [`RootedPath`], [`EnvView`] | text and paths as the host spells them (any bytes), unsized and borrowed; a rooted path is a checked proof; an environment handed down as pairs ([`os_str`]) |
//! | [`Alloc`], [`Erased`], [`AVec`] and friends | the allocator as a value of one type, one word: what a function takes (`alloc: Alloc<'_>`) instead of a type parameter; [`Erased`] makes any allocator hand one out ([`alloc_ref`]) |
//!
//! The cargo feature `std` (off by default; blaze-mem turns it on) adds what only this crate
//! may write by the orphan rule and only std has: `AsRef<OsStr>` and `AsRef<Path>` for
//! [`String`]. Nothing else of std is used. The feature `testing` adds the module `testing`: a leak-
//! and misuse-counting allocator, one that refuses the n-th allocation, and `every_failure`,
//! which runs a closure once per allocation with that one refused (after Zig's
//! `std.testing.allocator` and `checkAllAllocationFailures`).
//!
//! # Allocation failure
//!
//! An infallible call (`push`, `reserve`, `new_in`) that cannot get memory panics with an
//! [`AllocFailure`] naming the type and the layout (`fail`), which fails its own job (rule
//! 20), never an abort; each has a `try_` form that returns the [`AllocFailure`] (or a
//! [`Refused`] with the value handed back) and leaves the value as it was, which the tests
//! hold under `testing::every_failure`. The rule that follows: library code calls the `try_`
//! forms and returns the failure; only a binary's top decides that a refusal stops it. A count
//! that would overflow (a reference count past `isize::MAX`) aborts, as std's does: by then
//! the count is wrong for every owner, which no one job's failure can contain.
//!
//! # Nightly features
//!
//! A nightly bump checks this table: each gate, and what in the crate needs it.
//!
//! | feature | what for |
//! |---|---|
//! | `allocator_ext` | `AllocatorClone`, the bound for sharing one allocator between the owners of an [`Arc`] or [`Rc`] (each may free the block); `StaticAllocator`, the bound for pinning a [`Box`], [`Arc`] or [`Rc`] |
//! | `coerce_unsized` | `Box<T, A>` to `Box<dyn Trait, A>` and `Box<[T; N], A>` to `Box<[T], A>`, the same for [`Arc`], [`Rc`] and their `Weak`s |
//! | `unsize` | the `Unsize` bound of those impls |
//! | `pin_coerce_unsized_trait` | `core::pin::PinSafePointer` for a [`Box`] in a `StaticAllocator`, so `Pin<Box<T, A>>` unsizes to `Pin<Box<dyn Trait, A>>` as std's does |
//! | `dropck_eyepatch` | `#[may_dangle]` on the `Drop` of every owner, so a `Vec<&'a T, A>` may be dropped after `'a` ends, as std's may |
//! | `fn_traits`, `unboxed_closures` | `FnOnce`, `FnMut` and `Fn` for a [`Box`] of a [`CallOnce`] closure, so a boxed one-shot closure is called as `b(x)` |
//! | `tuple_trait` | the `Tuple` bound on those impls' argument lists |
//! | `min_specialization` | the fast paths of [`spec`]: a block copy for `TrivialClone` values, a byte search for bytes, one reservation for an iterator of known length; each impl in the sound subset (its notes) |
//! | `trivial_clone` | `core::clone::TrivialClone`, the specialization trait of a type whose clone is a bitwise copy (every `#[derive(Clone, Copy)]` and core's `Copy` types), which the block copies specialize on |
//! | `trusted_len` | `core::iter::TrustedLen`, the marker of an iterator whose `size_hint` is exact, which `extend` and `collect_in` specialize on; implemented for this crate's exact iterators |
//! | `register_tool`, `custom_inner_attributes` | `#![blaze::trust]`, blaze's lint attribute; inert under rustc |
//! | `default_field_values` | the tunables of an options struct (rule 83): [`spin::SpinMutexOpts`]'s and [`spin::OnceCellOpts`]'s `rounds` |
//!
//! Stable on the pinned nightly and used without a gate: `core::alloc::Allocator`,
//! `AllocError`, `Layout::for_value_raw`, `core::mem::DropGuard`.
//!
//! # Unsafe code
//!
//! Every `unsafe` block states the invariant it relies on in a `// SAFETY:` comment. Buffers
//! are allocated, grown and freed only in [`RawBuf`] and in the struct-of-arrays core
//! ([`Soa`], whose [`soa!`] wrappers are safe code); [`Box`], [`Arc`] and [`Rc`] allocate their one block each in their own
//! module; [`FixedVec`] keeps its slots inline and [`Inline`] hands out ranges of its own buffer. Panic-safety guards are `core::mem::DropGuard`s; a hand-written guard says why.
//!
//! # Send and Sync
//!
//! Exactly as std's: `Vec`, `Box`, `VecDeque`, the sorted and B-tree maps and sets and the
//! struct-of-arrays vector are `Send` when `T: Send, A: Send` and `Sync` when
//! `T: Sync, A: Sync`; `Arc` and `arc::Weak` are both when `T: Send + Sync, A: Send + Sync`;
//! `Rc` and `rc::Weak` are neither.

#![no_std]
#![feature(allocator_ext, coerce_unsized, unsize, dropck_eyepatch, pin_coerce_unsized_trait, fmt_internals)]
#![feature(fn_traits, unboxed_closures, tuple_trait)]
// The fast paths of `spec`: one block copy or one byte search where a generic method would go
// element by element.
#![feature(min_specialization, trusted_len, trivial_clone)]
#![allow(internal_features, reason = "`min_specialization`, within the subset std itself uses (`spec`)")]
// blaze's lints (`blaze::trust`) name their tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
// Rule 83's defaulted tunables in an options struct.
#![feature(default_field_values)]
#![register_tool(blaze)]
// Below bstd: core and this crate only. The one shipped exception is the `std` feature's bridge
// (below, `alloc_ref::global` and two impls in `text`), each under its own named allow.
#![deny(blaze::std_use)]
#![blaze::trust(
    unsafe,
    reason = "the owning types themselves: a buffer's allocation and its initialized prefix (`RawBuf`, `soa::RawSoa`), a box's block, a counted block's header and value; each block names the invariant it relies on"
)]

// Tests compare against std's types and use its threads.
#[cfg(test)]
extern crate std;

// Shipped code sees `std` only in the bridge of the `std` feature, and only inside the two
// modules that are it, each with its own `extern crate std` under its named allow (as
// blaze-data's `std_types`): `alloc_ref::global` (`Heap`, `Alloc::global()`) and
// `text::std_paths` (`AsRef<OsStr>`/`AsRef<Path>` for `String`). They go when their callers
// take a named allocator and blaze-mem's path views. The root names `std` for tests alone.

// `macro_use`: the crate's own code names `vec_in!` and `soa!` by textual scope; a path
// (`crate::vec_in!`) to an exported macro is refused in a crate whose root carries a tool
// attribute, as blaze-mem's `text` found.
#[macro_use]
mod macros;

pub mod alloc_ref;
pub mod arc;
#[macro_use]
pub mod archetypal;
#[macro_use]
pub mod indexed_soa;
pub mod arena_ptr;
pub mod bit_col;
pub mod boxed;
pub mod brand;
pub mod btree;
pub mod buckets;
pub mod byte_cursor;
#[cfg(not(blaze_stage0_rustc))]
pub mod cap;
pub mod cow;
pub mod deque;
pub mod disjoint_ranges;
mod error;
pub mod fixed;
// A lookup's answer across a crate: Known, Absent or Unknown (D193 point 5).
pub mod found;
pub mod frame_box;
pub mod frame_bytes;
pub mod frame_deque;
pub mod frame_flat;
pub mod frame_sorted;
pub mod frame_string;
pub mod frame_vec;
pub mod ghost;
pub mod heap4;
pub mod lists;
pub mod lz77;
pub mod make;
// Text and paths as the host spells them, below bstd: `OsStr`, `HostPath`, `RootedPath`,
// and `EnvView`, an environment handed down as pairs.
pub mod os_str;
pub mod out_ref;
pub mod packed;
pub mod paths;
pub mod perm_token;
// The plant seam shipped code takes a planted bug through (D165): `Planted`, `NoPlant`, `Plant`.
pub use blaze_fixed::planted;
/// Safe plain-old-data (`Pod`), `Zeroable`, `CheckedBitPattern`, and `TransparentWrapper`
/// conversions — `#![no_std]`, zero dependencies, zero `transmute`.
#[macro_use]
pub mod pod;
pub mod pow2_table;
pub mod raw;
pub mod rc;
pub mod segs;
#[macro_use]
pub mod soa;
pub mod sorted;
// Locks below every parking lock: `SpinMutex`, `OnceCell` (bounded, the yield handed in).
pub mod spin;
pub mod sorted_slice;
pub mod spec;
#[cfg(any(test, feature = "testing"))]
pub mod testing;
pub mod text;
pub mod texts;
pub mod thin_arc;
pub mod thin_vec;
pub mod unmanaged_lists;
pub mod unmanaged_soa;
pub mod unmanaged_str;
pub mod vec;
pub mod xxhash;

// A test-only switch that plants a known bug, for the oracles' controls (rule 53).
#[cfg(test)]
mod plant;

pub use alloc_ref::{
    AArc, ABTreeMap, ABTreeSet, ABox, ADeque, ALists, APaths, ARc, ASortedMap, ASortedSet, AString, ATexts,
    AThinArc, AThinArcSlice, AThinStr, AThinVec, AVec, Alloc, BBox, BString, BVec, Bump, BumpAlloc, Erased, ExtendTop,
    Extension, Headed, Header, Provide, SharedAlloc, with_alloc,
};
#[cfg(any(test, feature = "std"))]
pub use alloc_ref::Heap;
pub use lists::Lists;
pub use paths::{DirId, PathId, PathsView, Paths, SealedPaths};
pub use segs::{Appender, Segs, SharedSegs};
pub use texts::{SortedTexts, Texts};
pub use blaze_memchr::blaze_int::{self, Idx, Int};
pub use arc::Arc;
pub use archetypal::{ArchetypeHandle, MAX_ROWS_PER_VARIANT, MAX_VARIANTS};
pub use arena_ptr::{ArenaBase, ArenaVec, ArenaVecIdx, Ref32};
pub use bit_col::{
    FrameBitCol, FrameSmallTagCol, OnesIter, UnmanagedBitCol, UnmanagedSmallTagCol,
};
pub use buckets::{
    BucketBuilder, BucketCounts, BucketsIter, FrameBucketWriter, FrameBuckets,
    UnmanagedBucketWriter, UnmanagedBuckets,
};
pub use boxed::{Box, CallOnce};
pub use brand::{
    Arena, Brand, BrandedAlloc, BrandedBump, DropWith, LinearGuard, replace_linear, swap_linear,
    take_option, with_brand,
};
pub use frame_box::FrameBox;
pub use frame_deque::FrameDeque;
pub use frame_flat::{FrameLists, FrameTexts};
pub use frame_sorted::{FrameSortedEntry, FrameSortedMap, FrameSortedSet, OccupiedFrameSortedEntry, VacantFrameSortedEntry};
pub use frame_bytes::FrameBytes;
pub use frame_string::{
    FrameSink, FrameString, FrameStringIdx, LargeFrameString, SmallFrameString,
};
pub use btree::{BTreeMap, BTreeSet};
pub use byte_cursor::{
    ByteCursor, PatchSlot, RevBitCursor, ScratchBuf, ScratchFull, SeqExecCtx, SeqLeafResult,
    SeqOp, SliceWriter, common_prefix_len,
};
pub use frame_vec::{
    FrameVec, FrameVecIdx, LargeFrameVec, LargeUnmanagedVec, LenIdx, SmallFrameVec, SmallUnmanagedVec,
    UnmanagedVec, UnmanagedVecIdx,
};
pub use frame_vec::Drain as FrameDrain;
pub use frame_vec::IntoIter as FrameIntoIter;
pub use lz77::{
    FseSeqEncTables, LZ77_DEF_BUCKETS, LZ77_FAST_HASH_SIZE, count_seq_symbols_fast,
    fse_pack_sequences_fast, huff_encode_stream_checked_raw, huff_encode_stream_raw,
    lz77_preload_default, lz77_preload_fast, lz77_scan_default, lz77_scan_fast,
};
pub use cow::{Cow, ToOwnedIn};
pub use deque::VecDeque;
pub use disjoint_ranges::DisjointRanges;
pub use error::AllocFailure;
pub use fixed::{FixedString, FixedVec, Full, Inline, Overflow, TextHead};
pub use ghost::{GhostCell, GhostToken};
pub use heap4::{Heap4, Heap4Plant};
pub use indexed_soa::{
    BindCol, BitColView, BitColViewMut, BrandedBitCol, BrandedBitColMut, BrandedCol,
    BrandedColMut, BrandedColumns, BrandedIdx, BrandedLen, BrandedOnesIter, BrandedRange,
    BrandedSoa, BrandedSoaMut, LenMismatch, LenOverflow, SoaView, SoaViewMut,
    try_with_shared_len, with_shared_len, with_soa_branded, with_soa_branded_mut,
};
pub use make::{CloneIn, DefaultIn, FromIn, FromStrIn, IntoIn, LocalShare, ParseIn, Share};
pub use os_str::{EnvView, HostPath, NotRooted, NotUtf8, OsStr, RootedPath};
pub use packed::{Pack, Packed};
pub use pod::{
    AnyBitPattern, BitValid, CastError, CheckedBitPattern, NoUninit, Pod, PodCastError,
    TransparentWrapper, Zeroable,
};
pub use pow2_table::{FixedTable, Pow2Array, Pow2Table, SlackSlice, low_u32, top_bits};
pub use raw::RawBuf;
pub use rc::Rc;
pub use soa::Soa;
pub use spin::{OnceCell, OnceCellError, OnceCellOpts, SpinGuard, SpinMutex, SpinMutexOpts, Stuck, Yield};
pub use sorted::{SortedMap, SortedSet};
pub use sorted_slice::SortedSlice;
pub use text::{FromUtf8Error, String};
pub use thin_arc::{ThinArc, ThinArcSlice, ThinStr};
pub use thin_vec::ThinVec;
pub use unmanaged_lists::{UnmanagedLists, UnmanagedOpenRow};
pub use unmanaged_soa::{FrameSoa, UnmanagedSoa};
pub use unmanaged_str::{
    LargeUnmanagedString, SmallUnmanagedString, UnmanagedSink, UnmanagedString, UnmanagedStringIdx,
};
pub use vec::{CollectIn, Refused, Vec};
pub use xxhash::{Xxh64, xxh64, xxhash64_slice, xxhash64_stripes};

#[cfg(test)]
mod tests;
