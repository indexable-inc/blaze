//! The allocator as a value of one type: [`Alloc<'a>`], one machine word, `Copy`, an
//! [`Allocator`] (docs/plan/design/std.md, "Memory is explicit", "One handle, not a type
//! parameter").
//!
//! A function with `using alloc: Alloc<'_>` can grow [`crate::cap`] collections
//! without storing the handle. Its signature stays independent of the allocator type.
//!
//! # Layout
//!
//! An allocator that hands out a handle is `#[repr(C)]` with a [`Header`] as its first field;
//! the header is one pointer to a [`Table`] of six function pointers (allocate, allocate zeroed,
//! deallocate, grow, grow zeroed, shrink), each taking the header's address. The handle is that
//! address and a lifetime that borrows the allocator. A call through it is one load of the
//! table, one load of the entry and one indirect call; the entry casts the header's address back
//! to the allocator and calls its method, which inlines there.
//!
//! Any allocator becomes one through [`Erased<A>`] (a header, then `A`). A type of its own can
//! carry the header itself (a frame, say) by implementing [`Headed`]: then `Alloc::of(&it)` is
//! the handle, with no wrapper beside it.
//!
//! # Invariants
//!
//! 1. A [`Headed`] type is `#[repr(C)]`, its first field a [`Header`] made by
//!    [`Header::of::<Self>`](Header::of): so the header's address is the value's, and its table's
//!    entries are the ones made for that type.
//! 2. A handle's address is derived from a reference to the whole allocator (never to the
//!    header field alone), so its provenance covers the allocator the entries reach through it.
//! 3. A handle's lifetime borrows that allocator: it stays at its address and alive (and is not
//!    mutably borrowed) while any copy of the handle exists. Copies are the same allocator, so a
//!    block made through one may be freed or resized through any other ([`AllocatorClone`]).
//!
//! # Threads
//!
//! `Alloc` is neither `Send` nor `Sync`: it may stand for an allocator one thread owns (a task's
//! frame, an [`Inline`](crate::Inline) buffer). [`SharedAlloc`] is the same word made only from a
//! `Sync` allocator (`Erased::shared`, `SharedAlloc::global()`), and is `Send + Sync` (invariant
//! 4); a value that crosses threads holds its collections over it, and passes
//! `shared.local()` to the functions it calls.

use core::{
    alloc::{AllocError, Allocator, AllocatorClone, Layout},
    fmt,
    marker::PhantomData,
    ptr::NonNull,
};

use crate::{
    Arc, BTreeMap, BTreeSet, Box, Rc, ThinArc, ThinArcSlice, ThinStr, VecDeque,
    brand::Arena,
};
#[cfg(test)]
use crate::plant::{self, Plant};

/// A block allocated or resized: the result of every allocating entry.
pub type Grant = Result<NonNull<[u8]>, AllocError>;

/// What an allocator does, as function pointers over its [`Header`].
///
/// # Safety
/// Every call requires a `header` pointing to the first field of a live allocator of the
/// type this table was made for. The pointer's provenance must cover the whole allocator.
/// A shared reference to that allocator must be valid throughout the call, including for
/// `refusal` and `who`.
/// For deallocation and resizing, follow the corresponding [`Allocator`] method's block
/// and layout requirements. For `extend_top`, follow [`ExtendTop::extend_top`] instead.
pub struct Table {
    pub allocate: unsafe fn(header: NonNull<Header>, layout: Layout) -> Grant,
    pub allocate_zeroed: unsafe fn(header: NonNull<Header>, layout: Layout) -> Grant,
    pub deallocate: unsafe fn(header: NonNull<Header>, ptr: NonNull<u8>, layout: Layout),
    pub grow: unsafe fn(header: NonNull<Header>, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant,
    pub grow_zeroed: unsafe fn(header: NonNull<Header>, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant,
    pub shrink: unsafe fn(header: NonNull<Header>, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant,
    /// Why the allocator is full, if it is ([`Describe::refusal`]): what a handle's owner reads
    /// after a refused take, and what [`fail_in`](crate::error) prints.
    pub refusal: unsafe fn(header: NonNull<Header>) -> Option<Full>,
    /// Who the allocator is, if it says ([`Describe::who`]).
    pub who: unsafe fn(header: NonNull<Header>) -> Option<Who>,
    /// Grows the arena's newest block where it lies, if `ptr`'s block is it
    /// ([`ExtendTop::extend_top`], whose contract the caller keeps).
    pub extend_top: unsafe fn(header: NonNull<Header>, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension,
}

/// What an arena answers a request to grow a block where it lies ([`ExtendTop::extend_top`]):
/// `Ok(Some(block))` grown, `Ok(None)` not its newest block or no room after it (nothing
/// changed: the caller takes a fresh block), `Err` the arena refused while it could have
/// grown it (a span's pages the kernel would not commit): a refusal, never a cue to try again.
pub type Extension = Result<Option<NonNull<[u8]>>, AllocError>;

/// Growing the newest block of a bump arena where it lies, the one in-place resize an arena
/// container asks for: what makes a lone growing arena vector take about its final size of the
/// arena, not twice it (each doubling would otherwise leave the old block behind).
///
/// A container may be grown through any arena of its lifetime (`Arena`'s points 1 and 2), so
/// the block handed in may be another arena's: the answer is decided on addresses alone
/// (`ptr.addr()`, never a read through `ptr`), and is `Some` only for the block that ends at
/// this arena's cursor, inside the bytes it handed out. Every allocator has the trait; one that
/// cannot answer (a general heap, an atomic shared bump, a wrapper that does not forward)
/// answers `Ok(None)`, and the container takes a fresh block and copies.
pub trait ExtendTop {
    /// Grows the block at `ptr` from `old` to `new` where it lies, when it is this arena's
    /// newest block and the bytes after it are free and in reach.
    ///
    /// On `Ok(Some(block))`: `block` starts at `ptr`'s address, is `new.size()` bytes, has this
    /// arena's provenance over all of them (use it, not `ptr`, from here on: `ptr`'s own may
    /// end at `old.size()`), its first `old.size()` bytes are the old block's, unchanged, and it
    /// stays live as the old block would have. On `Ok(None)` and `Err` nothing changed.
    ///
    /// # Safety
    ///
    /// `[ptr, ptr + old.size())` is a live block the caller owns (no other reference into it is
    /// live), handed out by a bump arena live for the caller's borrow (this one or any other);
    /// `old.size() > 0`, `new.align() == old.align()` and `new.size() >= old.size()`.
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension;
}

impl<A: Allocator + ?Sized> ExtendTop for A {
    /// # Safety
    /// The block and layouts must satisfy [`ExtendTop::extend_top`], even for a foreign arena.
    #[inline]
    default unsafe fn extend_top(&self, _ptr: NonNull<u8>, _old: Layout, _new: Layout) -> Extension {
        Ok(None)
    }
}

/// Who an allocator is: the name it was given (its tag's, or the one a child's `ChildOpts` gives
/// in blaze-mem), where it was made, and the parent its bound is a share of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Who {
    pub name: &'static str,
    /// The constructor's caller.
    pub at: &'static core::panic::Location<'static>,
    /// `None` for a root: its bound is its own.
    pub parent: Option<Parent>,
}

/// The allocator a child's bound was taken out of, and that allocator's bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parent {
    pub name: &'static str,
    pub bound: usize,
}

/// An allocator ran out of its bound: `used` of `bound` bytes were in use when `wanted` more
/// were asked. For a child, its bound is the share its parent gave it, so this is the parent's
/// budget for it running out (docs/plan/design/bounds-have-parents.md).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full {
    pub who: Who,
    pub bound: usize,
    pub used: usize,
    pub wanted: usize,
}

impl fmt::Display for Full {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Full { who, bound, used, wanted } = *self;
        match who.parent {
            None => write!(
                f,
                "`{}` (made at {}) is full: {used} of its {bound} bytes used, {wanted} more wanted",
                who.name, who.at
            ),
            Some(parent) => write!(
                f,
                "`{}` (made at {}, a share of `{}`'s {} bytes) is full: {used} of its {bound} bytes used, \
                 {wanted} more wanted: the parent's budget for it ran out",
                who.name, who.at, parent.name, parent.bound
            ),
        }
    }
}

/// What an allocator says of its last refusal: the one way an owner reads a [`Full`] of any
/// allocator (blaze-mem's `Root`, `Frame`, `SharedBump`, and the handles over them). Every
/// [`Allocator`] has it: one that keeps no account answers `None`.
pub trait Describe {
    /// Why its last take was refused for want of room, if one was; `None` when it was not, or
    /// when the allocator keeps no account.
    fn refusal(&self) -> Option<Full>;

    /// Who it is (its name, where it was made, its parent), if it keeps that; `None` for an
    /// allocator that does not (a test's, `Global`). What a message about it names.
    fn who(&self) -> Option<Who> {
        None
    }
}

impl<A: Allocator + ?Sized> Describe for A {
    #[inline]
    default fn refusal(&self) -> Option<Full> {
        None
    }

    // Written out as `default`, as `refusal` is: the handles below (and, once they say who they
    // are, blaze-mem's `Frame`, `Root` and `SharedBump`) specialize it.
    #[inline]
    default fn who(&self) -> Option<Who> {
        None
    }
}

/// The first field of an allocator that hands out [`Alloc`] handles: its table.
#[repr(C)]
pub struct Header {
    table: &'static Table,
}

impl Header {
    /// The header of a `T`, whose table's entries call `T`'s methods.
    pub const fn of<T: Headed>() -> Header {
        Header { table: <T as Entries>::TABLE }
    }
}

impl fmt::Debug for Header {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Header")
    }
}

/// An allocator that carries its own [`Header`], so a handle to it needs no wrapper.
///
/// # Safety
///
/// The type is `#[repr(C)]` and its first field is a [`Header`] made by
/// [`Header::of::<Self>()`](Header::of), never changed while a handle to the value exists.
pub unsafe trait Headed: Allocator {}

/// A bump/arena allocator whose allocations are reclaimed in bulk when the arena itself drops or
/// resets (such as `&Frame`, `&Inline<N>`, or `ArenaLocal<'_>`).
///
/// Containers backed by a [`BumpAlloc`] can freeze their backing storage into an arena-lifetime
/// slice or reference ([`crate::Vec::into_bump_slice`], [`crate::String::into_bump_str`],
/// [`crate::Box::into_bump_ref`]) without leaking memory. General-purpose and global allocators
/// (`Global`, `Heap`, `Alloc`, `Root`) must **never** implement this trait.
///
/// # Safety
///
/// What a shared borrow `&'b Self` allocates stays live, at its address, for all of `'b`:
/// nothing reachable through `&Self` frees, rewinds or reuses a block that was handed out but
/// the [`Allocator`] calls its owner makes on that one block (`deallocate`, `grow`, `shrink`,
/// which an arena container never makes, and [`ExtendTop::extend_top`], which takes only free
/// bytes past the newest block); a reset takes `&mut Self`, or runs a scope whose
/// borrow cannot escape it. Forgetting a
/// container backed by `Self` leaks nothing past the arena's own life (it reclaims in bulk on
/// drop or reset). For a borrowing type (`&A`, `ArenaLocal<'x>`) the borrow it holds is the one
/// meant. This is what makes [`crate::Arena`]'s brand the borrow's lifetime (its point 2).
/// An erased [`Alloc`] does not say whether it is one: code that needs an arena takes an
/// [`Arena`] (made from the `T: BumpAlloc` by [`Bump::of`] / [`Arena::of_frame`]).
pub unsafe trait BumpAlloc: Allocator {}

// SAFETY: delegating through a shared reference preserves the arena's bulk-reclamation contract.
unsafe impl<A: BumpAlloc + ?Sized> BumpAlloc for &A {}

/// The table of a [`Headed`] type's entries (a private trait, so no type can name another).
trait Entries {
    const TABLE: &'static Table;
}

impl<T: Headed> Entries for T {
    const TABLE: &'static Table = &Table {
        allocate: allocate::<T>,
        allocate_zeroed: allocate_zeroed::<T>,
        deallocate: deallocate::<T>,
        grow: grow::<T>,
        grow_zeroed: grow_zeroed::<T>,
        shrink: shrink::<T>,
        refusal: refusal::<T>,
        who: who::<T>,
        extend_top: extend_top::<T>,
    };
}

/// The allocator a header heads.
///
/// # Safety
///
/// The entries' contract ([`Table`]) for a table made for `T`; the reference is used only for
/// the one call.
#[inline(always)]
unsafe fn this<'t, T: Headed>(header: NonNull<Header>) -> &'t T {
    // SAFETY: the header is the first field of a `#[repr(C)]` `T` (invariant 1), so its address
    // is the `T`'s; the pointer's provenance covers the whole `T` (invariant 2); the `T` is live
    // and not mutably borrowed while the handle exists (invariant 3).
    unsafe { header.cast::<T>().as_ref() }
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
unsafe fn allocate<T: Headed>(header: NonNull<Header>, layout: Layout) -> Grant {
    // SAFETY: the entries' contract, passed on.
    unsafe { this::<T>(header) }.allocate(layout)
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
unsafe fn allocate_zeroed<T: Headed>(header: NonNull<Header>, layout: Layout) -> Grant {
    // SAFETY: the entries' contract, passed on.
    unsafe { this::<T>(header) }.allocate_zeroed(layout)
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
/// `ptr` must be a live allocation of this allocator and `layout` must fit it.
unsafe fn deallocate<T: Headed>(header: NonNull<Header>, ptr: NonNull<u8>, layout: Layout) {
    // SAFETY: the entries' contract, passed on; `deallocate`'s own is the caller's.
    unsafe { this::<T>(header).deallocate(ptr, layout) }
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
/// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
unsafe fn grow<T: Headed>(header: NonNull<Header>, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
    // SAFETY: the entries' contract, passed on.
    let this = unsafe { this::<T>(header) };
    // The planted bug of the handle's control: growth as a fresh allocation, the old bytes lost
    // (and the old block never freed).
    #[cfg(test)]
    if plant::on(Plant::HandleGrowAllocates) {
        return this.allocate(new);
    }
    // SAFETY: `grow`'s contract is the caller's.
    unsafe { this.grow(ptr, old, new) }
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
/// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
unsafe fn grow_zeroed<T: Headed>(header: NonNull<Header>, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
    // SAFETY: the entries' contract, passed on; `grow_zeroed`'s own is the caller's.
    unsafe { this::<T>(header).grow_zeroed(ptr, old, new) }
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
/// `ptr` must be live in this allocator, `old` must fit it and `new.size() <= old.size()`.
unsafe fn shrink<T: Headed>(header: NonNull<Header>, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
    // SAFETY: the entries' contract, passed on; `shrink`'s own is the caller's.
    unsafe { this::<T>(header).shrink(ptr, old, new) }
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
unsafe fn refusal<T: Headed>(header: NonNull<Header>) -> Option<Full> {
    // SAFETY: the entries' contract, passed on.
    Describe::refusal(unsafe { this::<T>(header) })
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
unsafe fn who<T: Headed>(header: NonNull<Header>) -> Option<Who> {
    // SAFETY: the entries' contract, passed on.
    Describe::who(unsafe { this::<T>(header) })
}

/// # Safety
/// `header` must satisfy the [`Table`] contract for `T`.
/// The block and layouts must satisfy [`ExtendTop::extend_top`], even for a foreign arena.
unsafe fn extend_top<T: Headed>(header: NonNull<Header>, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
    // SAFETY: the entries' contract, passed on; `extend_top`'s own is the caller's.
    unsafe { ExtendTop::extend_top(this::<T>(header), ptr, old, new) }
}

/// Compiler-recognized capability provider trait (`#[blaze::provide]`, Wave 0A Gate G2):
/// lets an owned or borrowed allocator capability (`Frame`, `Arena`, `Heap`, `Erased<A>`,
/// `Bump`, `SharedAlloc`, `SharedBump`, `ArenaLocal`, `bstd::mem::Arena`) satisfy a callee's
/// `using (alloc: Alloc<'_>)` (or `using alloc: Alloc<'_>`) requirement automatically with zero
/// thread-local storage and zero ambient global state.
///
/// The lifetime `'a` binds the provided handle (`Alloc<'a>`, `Bump<'a>`, `Arena<'a>`) to the
/// borrow of `self`, so owned regions (`region tmp = Frame::new(..);`) and borrowed capabilities
/// (`with (alloc = frame)`) both coerce soundly with compile-time lifetime checking.
#[blaze::provide]
pub trait Provide<'a, C> {
    /// Extracts capability `C` borrowed from `self` for `'a`.
    fn provide(&'a self) -> C;
}

/// The allocator as a value: one word, `Copy`, borrowing the allocator it stands for for `'a`
/// (see the module).
#[derive(Clone, Copy)]
pub struct Alloc<'a> {
    /// The allocator's address, which is its header's (invariants 1 and 2).
    header: NonNull<Header>,
    borrow: PhantomData<&'a Header>,
}

const _: () = assert!(size_of::<Alloc<'static>>() == size_of::<usize>());
const _: () = assert!(size_of::<Option<Alloc<'static>>>() == size_of::<usize>());

impl<'a, 'b> Provide<'a, Alloc<'b>> for Alloc<'b> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'b> {
        *self
    }
}

/// Runs `f` with an explicit [`Alloc`] capability handle derived from any [`Provide<'a, Alloc<'a>>`]
/// allocator (`Frame`, `Arena`, `Heap`, `Erased<A>`, `Bump`, `SharedAlloc`, etc.) with zero TLS.
#[inline]
pub fn with_alloc<'a, P: Provide<'a, Alloc<'a>> + ?Sized, R>(
    provider: &'a P,
    f: impl FnOnce(Alloc<'a>) -> R,
) -> R {
    f(provider.provide())
}

impl<'a> Alloc<'a> {
    /// The handle of an allocator that carries its own header.
    #[inline]
    pub fn of<T: Headed>(allocator: &'a T) -> Alloc<'a> {
        // SAFETY: `T: Headed` (invariant 1); the address is the whole `T`'s, from a reference
        // to it (invariant 2); the handle borrows it for `'a` (invariant 3).
        unsafe { Alloc::from_header(NonNull::from(allocator).cast()) }
    }

    /// A handle from a header's address.
    ///
    /// # Safety
    ///
    /// `header` heads a live allocator its table was made for (invariant 1), its provenance
    /// covers that whole allocator (invariant 2), and the allocator stays at its address, alive
    /// and not mutably borrowed for `'a` (invariant 3).
    #[inline]
    pub const unsafe fn from_header(header: NonNull<Header>) -> Alloc<'a> {
        Alloc { header, borrow: PhantomData }
    }

    /// Whether `self` and `other` are handles of one allocator value.
    #[inline]
    pub fn same(self, other: Alloc<'_>) -> bool {
        self.header == other.header
    }

    #[inline(always)]
    fn table(self) -> &'static Table {
        // SAFETY: the header is live and not mutably borrowed while the handle exists
        // (invariant 3).
        unsafe { self.header.as_ref() }.table
    }
}

// The one bridge to Rust's heap (the `std` feature), kept for callers not yet handed an
// allocator: `Heap` (the process's heap as a capability, D102: stays, `Heap::process()` is the
// program's entry) and `Alloc::global()`, `SharedAlloc::global()`, `Vec::into_global`,
// `Erased<Global>::adopt` (D170: they go; about 2,000 calls in 430 files, most of them tests,
// counted by tools/ratchets/alloc-global.txt). Nothing else of this crate names `std`'s heap.
#[cfg(any(test, feature = "std"))]
#[allow(blaze::std_use, reason = "the `std` feature's bridge to Rust's heap alone (above)")]
mod global {
    // The bridge's own `std` (the root names it for tests alone).
    extern crate std;

    use self::std::alloc::Global;

    use super::{Alloc, Erased, SharedAlloc};
    use crate::Vec;

    /// The global allocator, erased once for the whole program.
    static GLOBAL: Erased<Global> = Erased::new(Global);

    impl Erased<Global> {
        /// `vec`, made over this allocator's handle, as the same vector over `Global`, its
        /// buffer kept where it is (nothing copied or allocated): a value built through an API
        /// that takes `Alloc<'_>` can then be owned by a type that names `Global` and outlives
        /// the handle's borrow (a task's record in blaze-cli). A vector over any other
        /// allocator is given back unchanged, even one over another `Erased<Global>`: only this
        /// value's handle is known here to free through `Global`.
        pub fn adopt<'v, T>(&self, vec: Vec<T, Alloc<'v>>) -> Result<Vec<T, Global>, Vec<T, Alloc<'v>>> {
            if !vec.allocator().same(self.handle()) {
                return Err(vec);
            }
            let (ptr, len, cap, _this) = vec.into_raw_parts_with_alloc();
            // SAFETY: the buffer was allocated, and is resized and freed, through this value's
            // handle, whose every entry is `Global`'s method passed through unchanged (`Erased`'s
            // `Allocator`), so `Global` is equivalent to that allocator for it
            // (`RawBuf::from_raw_parts_in`); `ptr`, `len` and `cap` are the vector's own, moved
            // out once by `into_raw_parts_with_alloc`.
            Ok(unsafe { Vec::from_raw_parts_in(ptr, len, cap, Global) })
        }
    }

    impl<'a, T> Vec<T, Alloc<'a>> {
        /// The same vector over `Global`, its buffer kept where it is, when its handle is the
        /// heap's ([`Heap::alloc`], or any other handle of the one heap); else given back
        /// unchanged ([`Erased::adopt`] of the one heap).
        pub fn into_global(self) -> Result<Vec<T, Global>, Vec<T, Alloc<'a>>> {
            GLOBAL.adopt(self)
        }
    }

    impl Alloc<'static> {
        /// The global allocator's handle: named in tests and at a program's top only, which
        /// hands it (or a frame's) down (the `std` feature). The kind every function takes; a
        /// value that crosses threads is made over [`SharedAlloc::global`] instead.
        #[inline]
        pub fn global() -> Alloc<'static> {
            GLOBAL.handle()
        }
    }

    impl SharedAlloc<'static> {
        /// The global allocator's handle that may cross threads (the `std` feature).
        #[inline]
        pub fn global() -> SharedAlloc<'static> {
            GLOBAL.shared()
        }
    }

    /// The process's heap as a capability (decision D102, rule 75 "nothing ambient"): the
    /// global allocator, reached only through a `&Heap` its holder was handed. Holding one is
    /// the proof: the field is private, so no code makes a `Heap`; the one value is [`HEAP`],
    /// and only two functions hand out a reference to it: [`Heap::process`], which the
    /// program's entry calls, and [`crate::testing::heap`], a test's entry (the `testing`
    /// feature). Every handle is borrowed from it ([`Heap::alloc`], [`Heap::shared`]); they are
    /// handles of the one global allocator, so a block made through one may be freed through
    /// any other (and through `Alloc::global()`'s, while that still exists).
    pub struct Heap {
        _only_here: (),
    }

    /// The one heap.
    static HEAP: Heap = Heap { _only_here: () };

    impl Heap {
        /// The process's heap, for the program's entry only: `rt::run`, `rt::launch` and
        /// `guest::start`'s caller in bstd, a plain binary's `fn main`. A library never calls
        /// it; it takes `&Heap` or an `Alloc<'_>` from its caller. Which code may call it is
        /// held by the ratchet (tools/ratchets/alloc-global.txt counts every call, per crate),
        /// not by a flag at run time: the hosted start runs no atomic (guest.rs), and taking it
        /// costs nothing.
        #[inline]
        pub const fn process() -> &'static Heap {
            &HEAP
        }

        /// The heap for a test: [`crate::testing::heap`] is the one way to it.
        #[cfg(any(test, feature = "testing"))]
        pub(crate) fn for_tests() -> &'static Heap {
            &HEAP
        }

        /// The heap's handle, borrowed from it: the kind every function takes.
        #[inline]
        pub fn alloc(&self) -> Alloc<'_> {
            GLOBAL.handle()
        }

        /// The heap's handle that may cross threads, borrowed from it.
        #[inline]
        pub fn shared(&self) -> SharedAlloc<'_> {
            GLOBAL.shared()
        }
    }

    impl core::fmt::Debug for Heap {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("Heap")
        }
    }

    impl<'a> super::Provide<'a, Alloc<'a>> for Heap {
        #[inline(always)]
        fn provide(&'a self) -> Alloc<'a> {
            self.alloc()
        }
    }

    impl<'a> super::Provide<'a, SharedAlloc<'a>> for Heap {
        #[inline(always)]
        fn provide(&'a self) -> SharedAlloc<'a> {
            self.shared()
        }
    }
}

#[cfg(any(test, feature = "std"))]
pub use global::Heap;

impl fmt::Debug for Alloc<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Alloc").field(&self.header).finish()
    }
}

// SAFETY: every method forwards to the entry of the allocator the handle stands for, whose
// contract (`Table`) the handle's invariants hold; the caller's part of each method's contract
// is passed on unchanged, and every copy of the handle is the same allocator.
unsafe impl Allocator for Alloc<'_> {
    #[inline]
    #[blaze::pure(trusted = "erased Allocator vtable entry never blocks, suspends, or mutates ambient state")]
    fn allocate(&self, layout: Layout) -> Grant {
        // SAFETY: the handle's invariants are the entry's contract.
        unsafe { (self.table().allocate)(self.header, layout) }
    }

    #[inline]
    #[blaze::pure(trusted = "erased Allocator vtable entry never blocks, suspends, or mutates ambient state")]
    fn allocate_zeroed(&self, layout: Layout) -> Grant {
        // SAFETY: the handle's invariants are the entry's contract.
        unsafe { (self.table().allocate_zeroed)(self.header, layout) }
    }

    /// # Safety
    /// `ptr` must be a live allocation of this allocator and `layout` must fit it.
    #[inline]
    #[blaze::pure(trusted = "erased Allocator vtable entry never blocks, suspends, or mutates ambient state")]
    #[blaze::noalloc(trusted = "erased Allocator::deallocate vtable entry never allocates")]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the handle's invariants, and the caller's contract for `deallocate`.
        unsafe { (self.table().deallocate)(self.header, ptr, layout) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
    #[inline]
    #[blaze::pure(trusted = "erased Allocator vtable entry never blocks, suspends, or mutates ambient state")]
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the handle's invariants, and the caller's contract for `grow`.
        unsafe { (self.table().grow)(self.header, ptr, old, new) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
    #[inline]
    #[blaze::pure(trusted = "erased Allocator vtable entry never blocks, suspends, or mutates ambient state")]
    unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the handle's invariants, and the caller's contract for `grow_zeroed`.
        unsafe { (self.table().grow_zeroed)(self.header, ptr, old, new) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() <= old.size()`.
    #[inline]
    #[blaze::pure(trusted = "erased Allocator vtable entry never blocks, suspends, or mutates ambient state")]
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the handle's invariants, and the caller's contract for `shrink`.
        unsafe { (self.table().shrink)(self.header, ptr, old, new) }
    }
}

// Sound under `min_specialization`: a concrete type, its one lifetime standing once (spec.rs's
// notes). The handle's allocator answers through its table.
impl Describe for Alloc<'_> {
    #[inline]
    #[blaze::pure(trusted = "erased Describe vtable entry only reads allocator metadata")]
    #[blaze::noalloc(trusted = "erased Describe vtable entry never allocates")]
    fn refusal(&self) -> Option<Full> {
        // SAFETY: the handle's invariants are the entry's contract.
        unsafe { (self.table().refusal)(self.header) }
    }

    #[inline]
    #[blaze::pure(trusted = "erased Describe vtable entry only reads allocator metadata")]
    #[blaze::noalloc(trusted = "erased Describe vtable entry never allocates")]
    fn who(&self) -> Option<Who> {
        // SAFETY: the handle's invariants are the entry's contract.
        unsafe { (self.table().who)(self.header) }
    }
}

// Sound under `min_specialization`, as `Describe`'s. The handle's allocator answers through its
// table.
impl ExtendTop for Alloc<'_> {
    /// # Safety
    /// The block and layouts must satisfy [`ExtendTop::extend_top`], even for a foreign arena.
    #[inline]
    #[blaze::pure(trusted = "erased ExtendTop vtable entry never blocks, suspends, or mutates ambient state")]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
        // SAFETY: the handle's invariants are the entry's contract; `extend_top`'s own is the
        // caller's.
        unsafe { (self.table().extend_top)(self.header, ptr, old, new) }
    }
}

// SAFETY: a copy is the same address, so the same allocator (invariant 3); copying or dropping
// a handle touches nothing of it.
unsafe impl AllocatorClone for Alloc<'_> {}

/// An [`Alloc`] that may cross threads: made only from an allocator that is `Sync` (the global
/// heap, an `Erased<A>` with `A: Sync`), never from a task's frame or an `Inline` buffer. A
/// collection over it is `Send` when its elements are. A function still takes `Alloc<'_>`:
/// [`SharedAlloc::local`] (or `.into()`) is the same handle, one word, for passing down.
///
/// Invariant 4: the allocator a `SharedAlloc` stands for is `Sync`, so its methods may be called
/// through a shared reference from any thread at once, and its header is never written after
/// it is made; that is all sending or sharing the handle does with it.
#[derive(Clone, Copy)]
pub struct SharedAlloc<'a> {
    alloc: Alloc<'a>,
}

// SAFETY: invariant 4: sending the handle sends a `&T` of a `T: Sync` (`of`'s bound, the only
// constructor), which is `Send`.
unsafe impl Send for SharedAlloc<'_> {}
// SAFETY: invariant 4: a `&SharedAlloc` lets other threads call the allocator through a shared
// reference, which `T: Sync` allows.
unsafe impl Sync for SharedAlloc<'_> {}

impl<'a> SharedAlloc<'a> {
    /// The handle of a `Sync` allocator that carries its own header.
    #[inline]
    pub fn of<T: Headed + Sync>(allocator: &'a T) -> SharedAlloc<'a> {
        SharedAlloc { alloc: Alloc::of(allocator) }
    }

    /// The same handle as the kind every function takes.
    #[inline]
    pub fn local(self) -> Alloc<'a> {
        self.alloc
    }
}

// Sound under `min_specialization`, as `Alloc`'s.
impl Describe for SharedAlloc<'_> {
    #[inline]
    fn refusal(&self) -> Option<Full> {
        self.alloc.refusal()
    }

    #[inline]
    fn who(&self) -> Option<Who> {
        self.alloc.who()
    }
}

// Sound under `min_specialization`, as `Alloc`'s.
impl ExtendTop for SharedAlloc<'_> {
    /// # Safety
    /// The block and layouts must satisfy [`ExtendTop::extend_top`], even for a foreign arena.
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.extend_top(ptr, old, new) }
    }
}

impl<'a> From<SharedAlloc<'a>> for Alloc<'a> {
    #[inline]
    fn from(shared: SharedAlloc<'a>) -> Alloc<'a> {
        shared.alloc
    }
}

impl<'a, 'b> Provide<'a, Alloc<'b>> for SharedAlloc<'b> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'b> {
        self.alloc
    }
}

impl fmt::Debug for SharedAlloc<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SharedAlloc").field(&self.alloc.header).finish()
    }
}

// SAFETY: every method is the inner handle's, whose contract it keeps.
unsafe impl Allocator for SharedAlloc<'_> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Grant {
        self.alloc.allocate(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Grant {
        self.alloc.allocate_zeroed(layout)
    }

    /// # Safety
    /// `ptr` must be a live allocation of this allocator and `layout` must fit it.
    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.deallocate(ptr, layout) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
    #[inline]
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.grow(ptr, old, new) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
    #[inline]
    unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.grow_zeroed(ptr, old, new) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() <= old.size()`.
    #[inline]
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.shrink(ptr, old, new) }
    }
}

// SAFETY: as `Alloc`'s: a copy is the same allocator.
unsafe impl AllocatorClone for SharedAlloc<'_> {}

/// One-word handle to a [`BumpAlloc`] arena (`&Frame`, `&Inline`, `ArenaLocal`): the bump-arena
/// counterpart to [`SharedAlloc`].
///
/// Constructible only from a [`BumpAlloc`] (`Bump::of` or `Erased::new(frame).bump()`), never
/// from `Global` or `Heap`. Containers backed by `Bump<'a>` can freeze into arena-lifetime
/// slices/references via [`crate::Vec::into_bump_slice`], [`crate::String::into_bump_str`], and
/// [`crate::Box::into_bump_ref`] with compile-time proof that memory is reclaimed in bulk when the
/// arena drops.
#[blaze::bump_alloc]
#[derive(Clone, Copy)]
pub struct Bump<'a> {
    alloc: Alloc<'a>,
}

// Sound under `min_specialization`, as `Alloc`'s.
impl Describe for Bump<'_> {
    #[inline]
    fn refusal(&self) -> Option<Full> {
        self.alloc.refusal()
    }

    #[inline]
    fn who(&self) -> Option<Who> {
        self.alloc.who()
    }
}

// Sound under `min_specialization`, as `Alloc`'s: the arena's table answers.
impl ExtendTop for Bump<'_> {
    /// # Safety
    /// The block and layouts must satisfy [`ExtendTop::extend_top`], even for a foreign arena.
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.extend_top(ptr, old, new) }
    }
}

impl<'a> Bump<'a> {
    /// The handle of a [`BumpAlloc`] that carries its own header.
    #[inline]
    pub fn of<T: Headed + BumpAlloc>(allocator: &'a T) -> Bump<'a> {
        Bump { alloc: Alloc::of(allocator) }
    }

    /// Upcasts to a general [`Alloc<'a>`] for functions that do not require arena freezing.
    #[inline]
    pub fn alloc(self) -> Alloc<'a> {
        self.alloc
    }

    /// Moves `value` into this bump arena, returning a `&'a mut T` reclaimed when the arena drops:
    /// [`Arena::put`], the one home, under the old name for its callers.
    #[inline]
    #[track_caller]
    pub fn alloc_val<T>(self, value: T) -> &'a mut T {
        // Any `T`, as before the arena family: a value that needs drop is placed and its
        // destructor never runs. So this is the placing path itself, not `Arena::put`, which
        // refuses such a `T` at compile time (its callers move to `put` or a `FrameBox` one
        // by one: the switches row for `alloc_val`).
        let arena = Arena::of(self);
        match arena.try_place(value) {
            Ok(placed) => placed,
            Err(refused) => arena.fail(refused.why),
        }
    }

    /// Copies `values` into this bump arena, returning a slice reclaimed when the arena drops:
    /// [`Arena::put_slice`].
    #[inline]
    #[track_caller]
    pub fn alloc_slice_copy<T: Copy>(self, values: &[T]) -> &'a mut [T] {
        Arena::of(self).put_slice(values)
    }

    /// Copies `text` into this bump arena, returning a `&'a mut str` reclaimed when the arena
    /// drops: [`Arena::put_slice`] of its bytes.
    #[inline]
    #[track_caller]
    pub fn alloc_str(self, text: &str) -> &'a mut str {
        let bytes = Arena::of(self).put_slice(text.as_bytes());
        // SAFETY: the bytes are a copy of `text`'s, which are UTF-8.
        unsafe { core::str::from_utf8_unchecked_mut(bytes) }
    }
}

impl<'a> From<Bump<'a>> for Alloc<'a> {
    #[inline]
    fn from(bump: Bump<'a>) -> Alloc<'a> {
        bump.alloc
    }
}

impl<'a, 'b> Provide<'a, Alloc<'b>> for Bump<'b> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'b> {
        self.alloc
    }
}

impl fmt::Debug for Bump<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Bump").field(&self.alloc.header).finish()
    }
}

// SAFETY: every method forwards to the inner `Alloc`'s handle, whose contract it preserves.
unsafe impl Allocator for Bump<'_> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Grant {
        self.alloc.allocate(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Grant {
        self.alloc.allocate_zeroed(layout)
    }

    /// # Safety
    /// `ptr` must be a live allocation of this allocator and `layout` must fit it.
    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.deallocate(ptr, layout) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
    #[inline]
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.grow(ptr, old, new) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
    #[inline]
    unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.grow_zeroed(ptr, old, new) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() <= old.size()`.
    #[inline]
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.alloc.shrink(ptr, old, new) }
    }
}

// SAFETY: as `Alloc`'s: a copy is the same allocator.
unsafe impl AllocatorClone for Bump<'_> {}

// SAFETY: `Bump` is only constructed from a `T: BumpAlloc` (`Bump::of`), so its backing arena
// reclaims all allocations in bulk on drop/reset.
unsafe impl BumpAlloc for Bump<'_> {}

/// Any allocator with a [`Header`] before it, so it hands out [`Alloc`] handles:
/// `Erased::new(&frame).handle()`, `Erased::new(&counting).handle()`.
#[repr(C)]
pub struct Erased<A: Allocator> {
    /// First, so its address is the value's (invariant 1).
    header: Header,
    inner: A,
}

impl<A: Allocator> Erased<A> {
    pub const fn new(inner: A) -> Erased<A> {
        Erased { header: Header::of::<Erased<A>>(), inner }
    }

    /// The handle, borrowing `self`.
    #[inline]
    pub fn handle(&self) -> Alloc<'_> {
        Alloc::of(self)
    }

    /// The handle that may cross threads, borrowing `self`: only of a `Sync` allocator.
    ///
    /// A collection over it crosses a thread:
    ///
    /// ```
    /// #![feature(allocator_ext)]
    /// let erased = blaze_own::Erased::new(std::alloc::Global);
    /// let mut v = blaze_own::Vec::new_in(erased.shared());
    /// v.push(1u32);
    /// std::thread::scope(|s| {
    ///     s.spawn(move || assert_eq!(v.as_slice(), [1]));
    /// });
    /// ```
    ///
    /// One over a thread's own allocator (an `Inline` buffer, a task's frame) cannot be shared:
    ///
    /// ```compile_fail,E0277
    /// let inline = blaze_own::Inline::<256>::new();
    /// let erased = blaze_own::Erased::new(&inline);
    /// let _ = erased.shared();
    /// ```
    ///
    /// and over its plain handle it cannot cross a thread:
    ///
    /// ```compile_fail,E0277
    /// let inline = blaze_own::Inline::<256>::new();
    /// let erased = blaze_own::Erased::new(&inline);
    /// let mut v = blaze_own::Vec::new_in(erased.handle());
    /// v.push(1u32);
    /// std::thread::scope(|s| {
    ///     s.spawn(move || drop(v));
    /// });
    /// ```
    #[inline]
    pub fn shared(&self) -> SharedAlloc<'_>
    where
        A: Sync,
    {
        SharedAlloc::of(self)
    }

    /// A [`Bump`] handle when `A` is a bulk-reclaimed [`BumpAlloc`] arena (`&Frame`, `&Inline`,
    /// `ArenaLocal`); does not compile for `Global` or `Heap`:
    ///
    /// ```compile_fail,E0277
    /// #![feature(allocator_api)]
    /// let erased = blaze_own::Erased::new(std::alloc::Global);
    /// let _ = erased.bump();
    /// ```
    #[inline]
    pub fn bump(&self) -> Bump<'_>
    where
        A: BumpAlloc,
    {
        Bump::of(self)
    }

    /// The [`Arena`] of a bump allocator, borrowing `self`: `Arena::of_frame(self)`, the form
    /// a test or a caller with a header-less frame (`Erased::new(&frame)`) writes.
    #[inline]
    pub fn arena(&self) -> Arena<'_>
    where
        A: BumpAlloc,
    {
        Arena::of(Bump::of(self))
    }

    pub fn inner(&self) -> &A {
        &self.inner
    }

    pub fn into_inner(self) -> A {
        self.inner
    }
}

impl<A: Allocator + fmt::Debug> fmt::Debug for Erased<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Erased").field(&self.inner).finish()
    }
}

// SAFETY: every method is `inner`'s, passed through unchanged.
unsafe impl<A: Allocator> Allocator for Erased<A> {
    #[inline(always)]
    fn allocate(&self, layout: Layout) -> Grant {
        self.inner.allocate(layout)
    }

    #[inline(always)]
    fn allocate_zeroed(&self, layout: Layout) -> Grant {
        self.inner.allocate_zeroed(layout)
    }

    /// # Safety
    /// `ptr` must be a live allocation of this allocator and `layout` must fit it.
    #[inline(always)]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.inner.deallocate(ptr, layout) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
    #[inline(always)]
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.inner.grow(ptr, old, new) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() >= old.size()`.
    #[inline(always)]
    unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.inner.grow_zeroed(ptr, old, new) }
    }

    /// # Safety
    /// `ptr` must be live in this allocator, `old` must fit it and `new.size() <= old.size()`.
    #[inline(always)]
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Grant {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.inner.shrink(ptr, old, new) }
    }
}

// Sound under `min_specialization`: the one bound, `A: Allocator`, is implied by `Erased<A>`
// being well-formed (its definition's bound). The wrapper says what its allocator says.
impl<A: Allocator> Describe for Erased<A> {
    #[inline]
    fn refusal(&self) -> Option<Full> {
        Describe::refusal(&self.inner)
    }

    #[inline]
    fn who(&self) -> Option<Who> {
        Describe::who(&self.inner)
    }
}

// Sound under `min_specialization`, as `Describe`'s above: the wrapper answers what its
// allocator answers (the blanket `Ok(None)` unless that allocator's type specializes it).
impl<A: Allocator> ExtendTop for Erased<A> {
    /// # Safety
    /// The block and layouts must satisfy [`ExtendTop::extend_top`], even for a foreign arena.
    #[inline]
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension {
        // SAFETY: the caller's contract, passed on.
        unsafe { ExtendTop::extend_top(&self.inner, ptr, old, new) }
    }
}

// SAFETY: `#[repr(C)]`, the header first, made by `Header::of::<Erased<A>>()` in `new`, the only
// constructor, and never written after (the field is private).
unsafe impl<A: Allocator> Headed for Erased<A> {}

// SAFETY: `Erased<A>` delegates every allocation directly to `A`; when `A: BumpAlloc`, bulk
// reclamation holds identically.
unsafe impl<A: BumpAlloc> BumpAlloc for Erased<A> {}

impl<'a, A: Allocator> Provide<'a, Alloc<'a>> for Erased<A> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'a> {
        self.handle()
    }
}

impl<'a, A: Allocator + Sync> Provide<'a, SharedAlloc<'a>> for Erased<A> {
    #[inline(always)]
    fn provide(&'a self) -> SharedAlloc<'a> {
        self.shared()
    }
}

impl<'a, A: BumpAlloc> Provide<'a, Bump<'a>> for Erased<A> {
    #[inline(always)]
    fn provide(&'a self) -> Bump<'a> {
        self.bump()
    }
}

impl<'a, A: BumpAlloc> Provide<'a, Arena<'a>> for Erased<A> {
    #[inline(always)]
    fn provide(&'a self) -> Arena<'a> {
        self.arena()
    }
}

/// A [`Box`] over a [`Bump`] arena handle.
pub type BBox<'a, T> = Box<T, Bump<'a>>;

/// A [`VecDeque`] over the handle.
pub type ADeque<'a, T> = VecDeque<T, Alloc<'a>>;
/// A [`Box`] over the handle (`ABox<'a, str>`, `ABox<'a, [T]>` too).
pub type ABox<'a, T> = Box<T, Alloc<'a>>;
/// An [`Arc`] over the handle.
pub type AArc<'a, T> = Arc<T, Alloc<'a>>;
/// An [`Rc`] over the handle.
pub type ARc<'a, T> = Rc<T, Alloc<'a>>;
/// A [`BTreeMap`] over the handle.
pub type ABTreeMap<'a, K, V> = BTreeMap<K, V, Alloc<'a>>;
/// A [`BTreeSet`] over the handle.
pub type ABTreeSet<'a, T> = BTreeSet<T, Alloc<'a>>;
/// A [`ThinArc`] over the handle (still one pointer, 8 bytes: the handle lives in the heap header).
pub type AThinArc<'a, H, T> = ThinArc<H, T, Alloc<'a>>;
/// A [`ThinArcSlice`] over the handle (one pointer, 8 bytes).
pub type AThinArcSlice<'a, T> = ThinArcSlice<T, Alloc<'a>>;
/// A [`ThinStr`] over the handle (one pointer, 8 bytes).
pub type AThinStr<'a> = ThinStr<Alloc<'a>>;
