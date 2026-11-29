//! Zero-sized linear permission tokens, [`GhostToken`]/[`GhostCell`], and compile-time W^X
//! typestate windows (`#![no_std]`, zero runtime overhead).
//!
//! # Primitives
//!
//! - [`GhostToken<'id>`] & [`GhostCell<'id, T>`]: separate copyable/shared pointer identity
//!   (`&GhostCell<'id, T>`) from statically borrow-checked access permission (`&GhostToken<'id>`
//!   for shared reads, `&mut GhostToken<'id>` for exclusive mutation) with **0 bytes** of runtime
//!   overhead (`size_of::<GhostCell<'_, T>>() == size_of::<T>()`). Enables safe intrusive
//!   doubly-linked lists, graphs, and slabs without `RefCell` borrow counters or raw-pointer
//!   aliasing hazards.
//! - [`Perm<'id, T>`] & [`SharedPerm<'id, T>`]: zero-sized linear permission token supporting
//!   one-way freezing into copyable read-only permission ([`Perm::into_shared`]) and scoped
//!   disjoint partitioning ([`Perm::split_disjoint`], [`Perm::split_pair`]) for simultaneous
//!   mutable access to non-overlapping slab nodes.
//! - [`Writable`], [`Executable`], & [`TypedCodeWindow<'a, State>`]: zero-sized W^X typestate
//!   enforcing `Writable -> flush_icache() -> Executable` at compile time so un-flushed JIT bytes
//!   cannot be exposed as executable and executable windows cannot be written without explicitly
//!   reopening them via [`TypedCodeWindow::reopen_for_write`].

use core::{
    cell::UnsafeCell,
    fmt,
    marker::PhantomData,
    mem::{align_of, size_of},
    ptr::NonNull,
};

use crate::{Brand, with_brand};

// =================================================================================================
// GhostToken & GhostCell
// =================================================================================================

/// Unique, unforgeable zero-sized permission token governing all [`GhostCell<'id, T>`] values
/// carrying the same invariant lifetime brand `'id`.
///
/// Constructible only inside [`GhostToken::new`], which mints a fresh higher-ranked `'id` that
/// cannot unify with any other token's brand. Because `GhostToken` is neither `Copy` nor `Clone`,
/// Rust's borrow checker enforces single-writer / multiple-reader access across every `'id` cell:
///
/// - `&GhostToken<'id>` allows arbitrary simultaneous [`GhostCell::borrow`] shared reads.
/// - `&mut GhostToken<'id>` allows exclusive [`GhostCell::borrow_mut`] writes.
///
/// # Compile-time brand isolation
///
/// ```compile_fail
/// use blaze_own::perm_token::{GhostCell, GhostToken};
///
/// GhostToken::new(|tok_a| {
///     let cell = GhostCell::new(10u32);
///     GhostToken::new(|tok_b| {
///         let _ = cell.borrow(&tok_b);
///     });
///     let _ = cell.borrow(&tok_a);
/// });
/// ```
pub struct GhostToken<'id> {
    brand: Brand<'id>,
}

const _: () = assert!(size_of::<GhostToken<'_>>() == 0);

impl fmt::Debug for GhostToken<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GhostToken")
    }
}

impl GhostToken<'_> {
    /// Creates a fresh, unforgeable [`GhostToken<'id>`] for the duration of `f`.
    ///
    /// The higher-ranked `for<'id>` bound guarantees that two calls to `GhostToken::new` produce
    /// distinct invariant brands that can never be unified.
    #[inline]
    pub fn new<R>(f: impl for<'id> FnOnce(GhostToken<'id>) -> R) -> R {
        with_brand(|brand| f(GhostToken { brand }))
    }
}

impl<'id> GhostToken<'id> {
    /// Returns the copyable invariant [`Brand<'id>`] identifying this token's scope.
    ///
    /// `Brand<'id>` carries identity only and grants no read or write access to any cell.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self.brand
    }

    /// Consumes this token and narrows it into a linear [`Perm<'id, T>`] token for `T`.
    ///
    /// Consuming `self` guarantees at most one mutable permission token exists for `'id`.
    #[inline]
    pub const fn into_perm<T: ?Sized>(self) -> Perm<'id, T> {
        Perm { brand: self.brand, _target: PhantomData }
    }

    /// Consumes this token and permanently freezes `'id` into a copyable read-only
    /// [`SharedPerm<'id, T>`].
    #[inline]
    pub const fn into_shared<T: ?Sized>(self) -> SharedPerm<'id, T> {
        SharedPerm { brand: self.brand, _target: PhantomData }
    }

    /// Shared read of `cell` using `&self`.
    #[inline]
    pub fn borrow<'a, T: ?Sized>(&'a self, cell: &'a GhostCell<'id, T>) -> &'a T {
        cell.borrow(self)
    }

    /// Exclusive mutable borrow of `cell` using `&mut self`.
    #[inline]
    pub fn borrow_mut<'a, T: ?Sized>(&'a mut self, cell: &'a GhostCell<'id, T>) -> &'a mut T {
        cell.borrow_mut(self)
    }
}

/// A `#[repr(transparent)]` cell whose runtime layout is identical to `T` (**0 bytes** overhead),
/// governed statically by a [`GhostToken<'id>`], [`Perm<'id, T>`], or [`SharedPerm<'id, T>`].
///
/// Unlike `core::cell::RefCell`, borrow checking happens entirely at compile time via the
/// external permission token: multiple `&GhostCell<'id, T>` aliases (such as intrusive doubly-linked
/// list `prev`/`next` pointers or graph edges) may coexist freely while mutation remains statically
/// exclusive.
#[repr(transparent)]
pub struct GhostCell<'id, T: ?Sized> {
    _brand: PhantomData<Brand<'id>>,
    value: UnsafeCell<T>,
}

const _: () = {
    assert!(size_of::<GhostCell<'_, u64>>() == size_of::<u64>());
    assert!(align_of::<GhostCell<'_, u64>>() == align_of::<u64>());
    assert!(size_of::<GhostCell<'_, [u8; 32]>>() == 32);
};

// SAFETY: A `GhostCell<'id, T>` can only be dereferenced through an `'id`-branded token.
// Shared access via `&GhostToken<'id>`, `&Perm<'id, T>`, or `SharedPerm<'id, T>` hands out `&T`,
// which is sound across threads when `T: Sync`. Exclusive access via `&mut GhostToken<'id>` or
// `&mut Perm<'id, T>` hands out `&mut T` (allowing `mem::replace` across threads when the token
// is moved), which is sound across threads when `T: Send`.
unsafe impl<T: ?Sized + Send + Sync> Sync for GhostCell<'_, T> {}

impl<T> GhostCell<'_, T> {
    /// Wraps `value` in a [`GhostCell`] with zero runtime overhead.
    #[inline]
    pub const fn new(value: T) -> Self {
        Self { _brand: PhantomData, value: UnsafeCell::new(value) }
    }

    /// Consumes the cell and returns the inner value.
    #[inline]
    pub const fn into_inner(self) -> T {
        self.value.into_inner()
    }
}

impl<'id, T> GhostCell<'id, T> {
    /// Reinterprets an exclusive `&mut T` as `&mut GhostCell<'id, T>` in place.
    #[inline]
    pub fn from_mut<'a>(value: &'a mut T) -> &'a mut Self
    where
        'id: 'a,
    {
        let ptr: *mut Self = (&raw mut *value).cast();
        // SAFETY: `GhostCell<'id, T>` is `#[repr(transparent)]` over `UnsafeCell<T>`, which is
        // `#[repr(transparent)]` over `T`; `value` is a live, uniquely borrowed `&mut T`.
        unsafe { &mut *ptr }
    }

    /// Reinterprets a mutable slice `&mut [T]` as `&mut [GhostCell<'id, T>]` in place.
    #[inline]
    pub fn from_slice_mut<'a>(slice: &'a mut [T]) -> &'a mut [Self]
    where
        'id: 'a,
    {
        let ptr: *mut Self = slice.as_mut_ptr().cast();
        let len = slice.len();
        // SAFETY: `GhostCell<'id, T>` is `#[repr(transparent)]` over `T` with identical size and
        // alignment; `slice` is a valid, uniquely borrowed mutable slice of `len` elements.
        unsafe { core::slice::from_raw_parts_mut(ptr, len) }
    }

    /// Replaces the contained value using exclusive `&mut GhostToken<'id>`, returning the old one.
    #[inline]
    pub fn replace(&self, value: T, token: &mut GhostToken<'id>) -> T {
        core::mem::replace(self.borrow_mut(token), value)
    }

    /// Takes the contained value, replacing it with `T::default()`.
    #[inline]
    pub fn take(&self, token: &mut GhostToken<'id>) -> T
    where
        T: Default,
    {
        core::mem::take(self.borrow_mut(token))
    }
}

impl<'id, T: ?Sized> GhostCell<'id, T> {
    /// Returns a shared reference `&T`, proven alias-free against writers by `&GhostToken<'id>`.
    #[inline]
    pub fn borrow<'a>(&'a self, _token: &'a GhostToken<'id>) -> &'a T {
        let ptr = self.value.get();
        // SAFETY: Holding `&'a GhostToken<'id>` proves no `&mut GhostToken<'id>` or
        // `&mut Perm<'id, _>` exists for `'a` (the `'id` token is unique and linear), so no
        // mutable reference can alias `ptr` during `'a`.
        unsafe { &*ptr }
    }

    /// Returns an exclusive mutable reference `&mut T`, proven unique by `&mut GhostToken<'id>`.
    #[inline]
    pub fn borrow_mut<'a>(&'a self, _token: &'a mut GhostToken<'id>) -> &'a mut T {
        let ptr = self.value.get();
        // SAFETY: Holding `&'a mut GhostToken<'id>` proves exclusive access across all
        // `'id`-branded cells for `'a`; no other `&T` or `&mut T` to `ptr` can exist.
        unsafe { &mut *ptr }
    }

    /// Returns a shared reference `&T`, proven alias-free against writers by `&Perm<'id, T>`.
    #[inline]
    pub fn borrow_perm<'a>(&'a self, _perm: &'a Perm<'id, T>) -> &'a T {
        let ptr = self.value.get();
        // SAFETY: Holding `&'a Perm<'id, T>` proves no mutable `'id` permission exists for `'a`.
        unsafe { &*ptr }
    }

    /// Returns an exclusive mutable reference `&mut T`, proven unique by `&mut Perm<'id, T>`.
    #[inline]
    pub fn borrow_perm_mut<'a>(&'a self, _perm: &'a mut Perm<'id, T>) -> &'a mut T {
        let ptr = self.value.get();
        // SAFETY: Holding `&'a mut Perm<'id, T>` proves exclusive mutable access across `'id` for
        // `'a`; no other `&T` or `&mut T` to `ptr` can exist.
        unsafe { &mut *ptr }
    }

    /// Returns a shared reference `&T` using a permanently frozen [`SharedPerm<'id, T>`].
    #[inline]
    pub fn borrow_shared<'a>(&'a self, _perm: SharedPerm<'id, T>) -> &'a T {
        let ptr = self.value.get();
        // SAFETY: `SharedPerm<'id, T>` can only be created by consuming the sole mutable `'id`
        // token (`GhostToken<'id>` or `Perm<'id, T>`). No mutable borrow of any `'id`-branded cell
        // can ever be formed again, so shared `&'a T` access is sound for all `'a`.
        unsafe { &*ptr }
    }

    /// Returns an exclusive reference `&mut T` when the cell itself is uniquely borrowed.
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        self.value.get_mut()
    }

    /// Returns the raw pointer to the inner value.
    #[inline]
    pub const fn as_ptr(&self) -> *mut T {
        self.value.get()
    }
}

impl<T> From<T> for GhostCell<'_, T> {
    #[inline]
    fn from(value: T) -> Self {
        Self::new(value)
    }
}

impl<T: Default> Default for GhostCell<'_, T> {
    #[inline]
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T: ?Sized> fmt::Debug for GhostCell<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GhostCell { .. }")
    }
}

// =================================================================================================
// Perm & SharedPerm (Linear Permission Tokens)
// =================================================================================================

/// Zero-sized linear permission token granting exclusive read/write access to `'id`-branded
/// [`GhostCell<'id, T>`] instances (such as slab nodes, intrusive lists, or graph vertices).
///
/// `Perm<'id, T>` is neither `Copy` nor `Clone`. It supports:
/// - [`Perm::into_shared`]: consumes the linear write permission and permanently freezes `'id` into
///   a `Copy` [`SharedPerm<'id, T>`] for lock-free concurrent reads.
/// - [`Perm::split_disjoint`] / [`Perm::split_pair`]: temporarily freezes `self` and mints two
///   fresh invariant brands `'l` and `'r` over provably disjoint sub-slices (or distinct indices)
///   so two nodes can be mutated simultaneously with zero runtime borrow checks.
///
/// # Frozen permission rejects later mutation
///
/// ```compile_fail
/// use blaze_own::perm_token::{GhostCell, Perm};
///
/// Perm::<u32>::new(|perm| {
///     let cell = GhostCell::new(7u32);
///     let shared = perm.into_shared();
///     let _ = perm.borrow_mut(&cell);
///     let _ = shared.borrow(&cell);
/// });
/// ```
pub struct Perm<'id, T: ?Sized> {
    brand: Brand<'id>,
    _target: PhantomData<fn(*const T) -> *const T>,
}

const _: () = assert!(size_of::<Perm<'_, u64>>() == 0);

impl<T: ?Sized> fmt::Debug for Perm<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Perm")
    }
}

impl<T: ?Sized> Perm<'_, T> {
    /// Creates a fresh, unforgeable linear [`Perm<'id, T>`] for the duration of `f`.
    #[inline]
    pub fn new<R>(f: impl for<'id> FnOnce(Perm<'id, T>) -> R) -> R {
        with_brand(|brand| f(Perm { brand, _target: PhantomData }))
    }
}

impl<'id, T: ?Sized> Perm<'id, T> {
    /// Returns the copyable invariant [`Brand<'id>`] identifying this permission scope.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self.brand
    }

    /// Shared read of `cell` using `&self`.
    #[inline]
    pub fn borrow<'a>(&'a self, cell: &'a GhostCell<'id, T>) -> &'a T {
        cell.borrow_perm(self)
    }

    /// Exclusive mutable borrow of `cell` using `&mut self`.
    #[inline]
    pub fn borrow_mut<'a>(&'a mut self, cell: &'a GhostCell<'id, T>) -> &'a mut T {
        cell.borrow_perm_mut(self)
    }

    /// Consumes this exclusive permission token and permanently freezes `'id` into a copyable
    /// read-only [`SharedPerm<'id, T>`].
    ///
    /// Because `self` is consumed and `'id` is generative, no mutable reference to any
    /// `'id`-branded cell can ever be formed after this transition.
    #[inline]
    pub const fn into_shared(self) -> SharedPerm<'id, T> {
        SharedPerm { brand: self.brand, _target: PhantomData }
    }

    /// Consumes this typed permission and restores a general [`GhostToken<'id>`] for the same
    /// scope.
    #[inline]
    pub const fn into_token(self) -> GhostToken<'id> {
        GhostToken { brand: self.brand }
    }
}

/// Re-brands a shared slice of `GhostCell<'from, T>` to a fresh brand `'to`.
///
/// # Safety
///
/// The caller must hold exclusive `&mut Perm<'from, T>` (preventing any access through `'from` for
/// `'s`) and must ensure no other `'to`-branded slice aliases `slice`.
#[inline]
unsafe fn rebrand_slice<'s, 'from, 'to, T>(
    slice: &'s [GhostCell<'from, T>],
    _brand: &'s Brand<'to>,
) -> &'s [GhostCell<'to, T>] {
    let ptr: *const GhostCell<'to, T> = slice.as_ptr().cast();
    let len = slice.len();
    // SAFETY: `GhostCell<'from, T>` and `GhostCell<'to, T>` are both `#[repr(transparent)]` over
    // `UnsafeCell<T>` with identical size and alignment; `slice` is valid for `'s`; caller holds
    // exclusive `&mut Perm<'from, T>` so no `'from` access can race with `'to` during `'s`.
    unsafe { core::slice::from_raw_parts(ptr, len) }
}

impl<'id, T> Perm<'id, T> {
    /// Splits `cells` at `mid` into two provably disjoint sub-slices (`cells[..mid]` and
    /// `cells[mid..]`), each paired with its own independent linear permission token (`Perm<'l, T>`
    /// and `Perm<'r, T>`), while `self` is exclusively borrowed.
    ///
    /// Returns `None` if `mid > cells.len()`. Inside `f`, both halves can be mutated concurrently
    /// (and even recursively split again) with zero runtime borrow checks; neither `'l` nor `'r`
    /// can escape `f` or unify with `'id`.
    #[inline]
    pub fn split_disjoint<R>(
        &mut self,
        cells: &[GhostCell<'id, T>],
        mid: usize,
        f: impl for<'sl, 'sr, 'l, 'r> FnOnce(
            &'sl [GhostCell<'l, T>],
            Perm<'l, T>,
            &'sr [GhostCell<'r, T>],
            Perm<'r, T>,
        ) -> R,
    ) -> Option<R> {
        if mid > cells.len() {
            return None;
        }
        let (left, right) = cells.split_at(mid);
        let result = with_brand(|l_brand| {
            with_brand(|r_brand| {
                let left_perm = Perm { brand: l_brand, _target: PhantomData };
                let right_perm = Perm { brand: r_brand, _target: PhantomData };
                // SAFETY: `self` (`&mut Perm<'id, T>`) is exclusively borrowed for the entire
                // invocation of `f`, so no `'id` access can occur; `left` and `right` are
                // contiguous disjoint sub-slices of `cells`, and `'l` != `'r` cannot escape `f`.
                let left_cells = unsafe { rebrand_slice(left, &l_brand) };
                // SAFETY: Same as above for the disjoint `right` sub-slice under fresh `'r`.
                let right_cells = unsafe { rebrand_slice(right, &r_brand) };
                f(left_cells, left_perm, right_cells, right_perm)
            })
        });
        Some(result)
    }

    /// Borrows two distinct elements `cells[first]` and `cells[second]` under independent linear
    /// permissions (`Perm<'l, T>` and `Perm<'r, T>`) so both nodes can be mutated simultaneously
    /// (e.g. relinking two adjacent nodes in a slab-backed intrusive list or swapping graph edges).
    ///
    /// Returns `None` if `first == second` or either index is out of bounds. Zero extra `unsafe`
    /// beyond [`Perm::split_disjoint`].
    #[inline]
    pub fn split_pair<R>(
        &mut self,
        cells: &[GhostCell<'id, T>],
        first: usize,
        second: usize,
        f: impl for<'sl, 'sr, 'l, 'r> FnOnce(
            &'sl GhostCell<'l, T>,
            Perm<'l, T>,
            &'sr GhostCell<'r, T>,
            Perm<'r, T>,
        ) -> R,
    ) -> Option<R> {
        if first == second || first >= cells.len() || second >= cells.len() {
            return None;
        }
        if first < second {
            self.split_disjoint(cells, second, |left, lp, right, rp| {
                match (left.get(first), right.first()) {
                    (Some(a), Some(b)) => Some(f(a, lp, b, rp)),
                    _ => None,
                }
            })
            .flatten()
        } else {
            self.split_disjoint(cells, first, |left, lp, right, rp| {
                match (right.first(), left.get(second)) {
                    (Some(a), Some(b)) => Some(f(a, rp, b, lp)),
                    _ => None,
                }
            })
            .flatten()
        }
    }
}

/// Zero-sized copyable read-only permission produced by consuming a [`Perm<'id, T>`] via
/// [`Perm::into_shared`] (or a [`GhostToken<'id>`] via [`GhostToken::into_shared`]).
///
/// Allows unbounded simultaneous shared reads (`borrow`) across any number of handles or threads
/// (`T: Send + Sync`) while statically forbidding mutation forever on `'id`.
pub struct SharedPerm<'id, T: ?Sized> {
    brand: Brand<'id>,
    _target: PhantomData<fn(*const T) -> *const T>,
}

const _: () = assert!(size_of::<SharedPerm<'_, u64>>() == 0);

impl<T: ?Sized> Copy for SharedPerm<'_, T> {}

impl<T: ?Sized> Clone for SharedPerm<'_, T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ?Sized> fmt::Debug for SharedPerm<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SharedPerm")
    }
}

impl<'id, T: ?Sized> SharedPerm<'id, T> {
    /// Returns the copyable invariant [`Brand<'id>`] identifying this frozen scope.
    #[inline]
    pub const fn brand(self) -> Brand<'id> {
        self.brand
    }

    /// Shared read of `cell` using this frozen permission.
    #[inline]
    pub fn borrow<'a>(self, cell: &'a GhostCell<'id, T>) -> &'a T {
        cell.borrow_shared(self)
    }
}

// =================================================================================================
// Compile-Time W^X Typestate (`Writable` -> `flush_icache()` -> `Executable`)
// =================================================================================================

/// Zero-sized W^X typestate marker: the code window is writable and NOT executable.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Writable;

/// Zero-sized W^X typestate marker: instruction caches have been flushed and the code window is
/// executable (NOT writable).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Executable;

const _: () = {
    assert!(size_of::<Writable>() == 0);
    assert!(size_of::<Executable>() == 0);
};

/// Bounds failure returned when a write exceeds a [`TypedCodeWindow<'a, Writable>`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct WindowBoundsError {
    pub offset: usize,
    pub write_len: usize,
    pub window_len: usize,
}

impl fmt::Display for WindowBoundsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "code window write out of bounds: offset {} + {} bytes exceeds window length {}",
            self.offset, self.write_len, self.window_len
        )
    }
}

impl core::error::Error for WindowBoundsError {}

/// Compile-time W^X typestate window over a dual-view (or in-memory) JIT code region.
///
/// The type parameter `State` statically separates mutation from execution:
///
/// - `TypedCodeWindow<'a, Writable>` exposes write operations (`write_at`, `add_u64_le`,
///   `as_mut_bytes`) and **forbids** reading the executable address.
/// - Calling [`TypedCodeWindow::flush_icache`] consumes the `Writable` window, runs the caller's
///   platform instruction-cache invalidation + core-sync barrier, and returns
///   `TypedCodeWindow<'a, Executable>`.
/// - `TypedCodeWindow<'a, Executable>` exposes [`TypedCodeWindow::exec_ptr`] and
///   [`TypedCodeWindow::exec_addr`] and **forbids** all writes until explicitly transitioned back
///   via [`TypedCodeWindow::reopen_for_write`].
///
/// # Executing un-flushed code fails to compile
///
/// ```compile_fail
/// use blaze_own::perm_token::TypedCodeWindow;
///
/// let mut buf = [0u8; 8];
/// let win = TypedCodeWindow::from_writable_slice(&mut buf);
/// let _ = win.exec_addr();
/// ```
///
/// # Writing to an executable window fails to compile
///
/// ```compile_fail
/// use blaze_own::perm_token::TypedCodeWindow;
///
/// let mut buf = [0u8; 8];
/// let win = TypedCodeWindow::from_writable_slice(&mut buf);
/// if let Ok(mut exec) = win.flush_icache(|_, _| Ok::<(), ()>(())) {
///     let _ = exec.write_at(0, &[0x90]);
/// }
/// ```
pub struct TypedCodeWindow<'a, State> {
    write: &'a mut [u8],
    exec: NonNull<u8>,
    _state: PhantomData<State>,
}

const _: () = {
    assert!(
        size_of::<TypedCodeWindow<'_, Writable>>() == size_of::<TypedCodeWindow<'_, Executable>>()
    );
};

impl<State> fmt::Debug for TypedCodeWindow<'_, State> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TypedCodeWindow")
            .field("len", &self.write.len())
            .field("exec", &self.exec)
            .finish()
    }
}

impl<State> TypedCodeWindow<'_, State> {
    /// Length of this code window in bytes.
    #[inline]
    pub const fn len(&self) -> usize {
        self.write.len()
    }

    /// Returns `true` if the window covers zero bytes.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.write.is_empty()
    }
}

impl<'a> TypedCodeWindow<'a, Writable> {
    /// Wraps a dual-view W^X mapping (`write` RW slice + aliased `exec` RX base pointer) in the
    /// [`Writable`] state.
    ///
    /// Safe because `TypedCodeWindow` never dereferences `exec`: all writes go exclusively through
    /// the safe `&'a mut [u8]` slice, and `exec` is only passed to the caller's `flush_icache`
    /// callback or returned as a raw address after transitioning to [`Executable`].
    #[inline]
    pub const fn from_dual_view(write: &'a mut [u8], exec: NonNull<u8>) -> Self {
        Self { write, exec, _state: PhantomData }
    }

    /// Wraps a plain mutable byte slice in the [`Writable`] state (for sans-IO tests and mock
    /// emitters where no separate RX mapping exists).
    #[inline]
    pub fn from_writable_slice(buf: &'a mut [u8]) -> Self {
        let exec = NonNull::from(&mut *buf).cast::<u8>();
        Self { write: buf, exec, _state: PhantomData }
    }

    /// Shared view of the bytes currently in the writable window.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8] {
        self.write
    }

    /// Exclusive view of the bytes in the writable window.
    #[inline]
    pub const fn as_mut_bytes(&mut self) -> &mut [u8] {
        self.write
    }

    /// Copies `bytes` into `offset..offset + bytes.len()` inside the writable window.
    #[inline]
    pub fn write_at(&mut self, offset: usize, bytes: &[u8]) -> Result<(), WindowBoundsError> {
        let window_len = self.write.len();
        let Some(end) = offset.checked_add(bytes.len()) else {
            return Err(WindowBoundsError { offset, write_len: bytes.len(), window_len });
        };
        let Some(dst) = self.write.get_mut(offset..end) else {
            return Err(WindowBoundsError { offset, write_len: bytes.len(), window_len });
        };
        dst.copy_from_slice(bytes);
        Ok(())
    }

    /// Adds `delta` (wrapping) to the little-endian 64-bit word at `offset` (supports arbitrary
    /// byte alignment, e.g. `.eh_frame` `ABSPTR` relocations).
    #[inline]
    pub fn add_u64_le(&mut self, offset: usize, delta: u64) -> Result<(), WindowBoundsError> {
        let window_len = self.write.len();
        let Some(end) = offset.checked_add(8) else {
            return Err(WindowBoundsError { offset, write_len: 8, window_len });
        };
        let Some(dst) = self.write.get_mut(offset..end) else {
            return Err(WindowBoundsError { offset, write_len: 8, window_len });
        };
        let mut raw = [0u8; 8];
        raw.copy_from_slice(dst);
        let updated = u64::from_le_bytes(raw).wrapping_add(delta).to_le_bytes();
        dst.copy_from_slice(&updated);
        Ok(())
    }

    /// Flushes the instruction cache over `(exec_ptr, len)` via `flush` and transitions the window
    /// from [`Writable`] to [`Executable`].
    ///
    /// Consumes `self`: if `flush` returns `Err(e)`, no [`Executable`] window is produced.
    #[inline]
    pub fn flush_icache<E>(
        self,
        flush: impl FnOnce(NonNull<u8>, usize) -> Result<(), E>,
    ) -> Result<TypedCodeWindow<'a, Executable>, E> {
        flush(self.exec, self.write.len())?;
        Ok(TypedCodeWindow { write: self.write, exec: self.exec, _state: PhantomData })
    }
}

impl<'a> TypedCodeWindow<'a, Executable> {
    /// Returns the non-null executable-view base pointer of this flushed window.
    #[inline]
    pub const fn exec_ptr(&self) -> NonNull<u8> {
        self.exec
    }

    /// Returns the executable-view base address of this flushed window.
    #[inline]
    pub fn exec_addr(&self) -> usize {
        self.exec.addr().get()
    }

    /// Consumes the [`Executable`] window and transitions it back to [`Writable`] for in-place
    /// patching. The window cannot be treated as executable again until [`TypedCodeWindow::flush_icache`]
    /// is called again.
    #[inline]
    pub fn reopen_for_write(self) -> TypedCodeWindow<'a, Writable> {
        TypedCodeWindow { write: self.write, exec: self.exec, _state: PhantomData }
    }
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use super::{
        Executable, GhostCell, GhostToken, Perm, SharedPerm, TypedCodeWindow, WindowBoundsError,
        Writable,
    };

    #[test]
    fn zero_sized_overhead_proofs() {
        assert_eq!(size_of::<GhostToken<'_>>(), 0);
        assert_eq!(size_of::<Perm<'_, u64>>(), 0);
        assert_eq!(size_of::<SharedPerm<'_, u64>>(), 0);
        assert_eq!(size_of::<Writable>(), 0);
        assert_eq!(size_of::<Executable>(), 0);
        assert_eq!(size_of::<GhostCell<'_, u64>>(), size_of::<u64>());
        assert_eq!(size_of::<GhostCell<'_, [u32; 5]>>(), size_of::<[u32; 5]>());
        assert_eq!(
            size_of::<TypedCodeWindow<'_, Writable>>(),
            size_of::<TypedCodeWindow<'_, Executable>>()
        );
    }

    /// Safe intrusive doubly-linked list over `GhostCell<'id, Node<'a, 'id>>` with zero `RefCell`
    /// overhead and zero `unsafe` in user code.
    #[test]
    fn intrusive_doubly_linked_list_via_ghost_token_zero_refcell() {
        struct Node<'a, 'id> {
            value: u32,
            prev: Option<&'a GhostCell<'id, Node<'a, 'id>>>,
            next: Option<&'a GhostCell<'id, Node<'a, 'id>>>,
        }

        impl<'a, 'id> Node<'a, 'id> {
            const fn new(value: u32) -> Self {
                Self { value, prev: None, next: None }
            }
        }

        // Verify 0 bytes of borrow-tracking overhead compared to a raw `Node`.
        assert_eq!(size_of::<GhostCell<'_, Node<'_, '_>>>(), size_of::<Node<'_, '_>>());

        fn collect_forward<'a, 'id>(
            head: &'a GhostCell<'id, Node<'a, 'id>>,
            token: &GhostToken<'id>,
        ) -> [u32; 3] {
            let mut out = [0u32; 3];
            let mut cur = Some(head);
            let mut idx = 0usize;
            while let Some(node) = cur {
                let n = node.borrow(token);
                if let Some(slot) = out.get_mut(idx) {
                    *slot = n.value;
                }
                idx += 1;
                cur = n.next;
            }
            assert_eq!(idx, 3);
            out
        }

        fn collect_backward<'a, 'id>(
            tail: &'a GhostCell<'id, Node<'a, 'id>>,
            token: &GhostToken<'id>,
        ) -> [u32; 3] {
            let mut out = [0u32; 3];
            let mut cur = Some(tail);
            let mut idx = 0usize;
            while let Some(node) = cur {
                let n = node.borrow(token);
                if let Some(slot) = out.get_mut(idx) {
                    *slot = n.value;
                }
                idx += 1;
                cur = n.prev;
            }
            assert_eq!(idx, 3);
            out
        }

        GhostToken::new(|mut token| {
            let a = GhostCell::new(Node::new(10));
            let b = GhostCell::new(Node::new(20));
            let c = GhostCell::new(Node::new(30));

            // Link a <-> b <-> c using only `&GhostCell` references + `&mut GhostToken`.
            a.borrow_mut(&mut token).next = Some(&b);
            {
                let nb = b.borrow_mut(&mut token);
                nb.prev = Some(&a);
                nb.next = Some(&c);
            }
            c.borrow_mut(&mut token).prev = Some(&b);

            // Simultaneous shared reads through `&GhostToken` (no borrow counter mutations).
            let (ra, rb, rc) = (a.borrow(&token), b.borrow(&token), c.borrow(&token));
            assert_eq!((ra.value, rb.value, rc.value), (10, 20, 30));
            assert_eq!(collect_forward(&a, &token), [10, 20, 30]);
            assert_eq!(collect_backward(&c, &token), [30, 20, 10]);

            // Unlink `b` in O(1) and re-insert `b` as the new tail: a <-> c <-> b, updating payload.
            let (prev_b, next_b) = {
                let nb = b.borrow_mut(&mut token);
                nb.value = 25;
                (nb.prev.take(), nb.next.take())
            };
            if let Some(p) = prev_b {
                p.borrow_mut(&mut token).next = next_b;
            }
            if let Some(n) = next_b {
                n.borrow_mut(&mut token).prev = prev_b;
            }
            c.borrow_mut(&mut token).next = Some(&b);
            b.borrow_mut(&mut token).prev = Some(&c);

            assert_eq!(collect_forward(&a, &token), [10, 30, 25]);
            assert_eq!(collect_backward(&b, &token), [25, 30, 10]);
        });
    }

    #[test]
    fn perm_split_disjoint_split_pair_and_into_shared() {
        Perm::<u32>::new(|mut perm| {
            let mut raw = [1u32, 2, 3, 4, 5];
            let cells: &[GhostCell<'_, u32>] = GhostCell::from_slice_mut(&mut raw);

            // Out-of-bounds split is rejected without panicking.
            assert!(perm.split_disjoint(cells, 6, |_, _, _, _| ()).is_none());

            // Split into disjoint halves and hold simultaneous `&mut u32` across both halves.
            let sum = perm.split_disjoint(cells, 2, |left, mut lp, right, mut rp| {
                let a = lp.borrow_mut(&left[0]);
                let b = rp.borrow_mut(&right[2]);
                *a += 10;
                *b += 100;
                let partial = *a + *b;
                // Nested recursive split on the right half (`[3, 4, 105]`).
                let nested = rp.split_disjoint(right, 1, |r_lo, mut rlp, r_hi, mut rrp| {
                    let x = rlp.borrow_mut(&r_lo[0]);
                    let y = rrp.borrow_mut(&r_hi[0]);
                    *x *= 2;
                    *y *= 3;
                    *x + *y
                });
                (partial, nested)
            });
            assert_eq!(sum, Some((116, Some(18))));

            // Swap two arbitrary slab nodes simultaneously via `split_pair` (both orderings).
            assert!(perm.split_pair(cells, 2, 2, |_, _, _, _| ()).is_none());
            assert!(perm.split_pair(cells, 0, 5, |_, _, _, _| ()).is_none());

            let swapped_fwd = perm.split_pair(cells, 0, 4, |c0, mut p0, c4, mut p4| {
                core::mem::swap(p0.borrow_mut(c0), p4.borrow_mut(c4));
            });
            assert_eq!(swapped_fwd, Some(()));

            let swapped_rev = perm.split_pair(cells, 3, 1, |c3, mut p3, c1, mut p1| {
                core::mem::swap(p3.borrow_mut(c3), p1.borrow_mut(c1));
            });
            assert_eq!(swapped_rev, Some(()));

            // Round-trip `Perm -> GhostToken -> Perm -> SharedPerm`.
            let mut token = perm.into_token();
            let old = cells[1].replace(99, &mut token);
            assert_eq!(old, 12);
            let perm = token.into_perm::<u32>();

            // Permanently freeze into `Copy` `SharedPerm` and read through multiple copies.
            let shared_a = perm.into_shared();
            let shared_b = shared_a;
            let snapshot = [
                *shared_a.borrow(&cells[0]),
                *shared_b.borrow(&cells[1]),
                *shared_a.borrow(&cells[2]),
                *shared_b.borrow(&cells[3]),
                *shared_a.borrow(&cells[4]),
            ];
            assert_eq!(snapshot, [105, 99, 6, 2, 11]);
        });
    }

    #[test]
    fn typed_code_window_wx_state_transitions() {
        let mut backing = [0u8; 16];
        let mut flushed_calls = 0usize;
        let mut last_flushed_len = 0usize;

        let mut win: TypedCodeWindow<'_, Writable> =
            TypedCodeWindow::from_writable_slice(&mut backing);
        assert_eq!(win.len(), 16);
        assert!(!win.is_empty());

        // Write machine-code stub + unaligned 64-bit relocation patch.
        assert_eq!(win.write_at(0, &[0x20, 0x05, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6]), Ok(()));
        assert_eq!(win.add_u64_le(5, 0x0102_0304_0506_0708), Ok(()));
        assert_eq!(
            win.as_bytes().get(5..13),
            Some(0x0102_0304_05dc_660bu64.to_le_bytes().as_slice())
        );

        // Out-of-bounds write returns typed `WindowBoundsError`.
        assert_eq!(
            win.write_at(14, &[1, 2, 3]),
            Err(WindowBoundsError { offset: 14, write_len: 3, window_len: 16 })
        );
        assert_eq!(
            win.add_u64_le(12, 1),
            Err(WindowBoundsError { offset: 12, write_len: 8, window_len: 16 })
        );

        // Failed flush must NOT produce an `Executable` window.
        let mut backing2 = [0u8; 8];
        let win2 = TypedCodeWindow::from_writable_slice(&mut backing2);
        let failed = win2.flush_icache(|_, _| Err("icache flush failed"));
        assert_eq!(failed.err(), Some("icache flush failed"));

        // Transition `Writable -> flush_icache() -> Executable`.
        let exec_res: Result<TypedCodeWindow<'_, Executable>, ()> = win.flush_icache(|ptr, len| {
            flushed_calls += 1;
            last_flushed_len = len;
            assert_ne!(ptr.addr().get(), 0);
            Ok(())
        });
        let Ok(exec) = exec_res else {
            panic!("flush_icache unexpectedly failed");
        };
        assert_eq!(flushed_calls, 1);
        assert_eq!(last_flushed_len, 16);
        let addr_before = exec.exec_addr();
        assert_eq!(addr_before, exec.exec_ptr().addr().get());

        // Explicitly reopen `Executable -> Writable` for patching, then re-flush to `Executable`.
        let mut reopened = exec.reopen_for_write();
        assert_eq!(reopened.write_at(0, &[0xe0, 0x00, 0x80, 0x52]), Ok(()));
        let exec_res2: Result<TypedCodeWindow<'_, Executable>, ()> =
            reopened.flush_icache(|_, len| {
                flushed_calls += 1;
                last_flushed_len = len;
                Ok(())
            });
        let Ok(exec2) = exec_res2 else {
            panic!("second flush_icache unexpectedly failed");
        };
        assert_eq!(flushed_calls, 2);
        assert_eq!(last_flushed_len, 16);
        assert_eq!(exec2.exec_addr(), addr_before);
    }
}
