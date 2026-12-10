//! Safe `'module` Unload Capability, `OwnedMarker` / `StableBacking` Traits, and `Pin`-Free
//! `SelfCell` / `RelPtr` Helpers (`bstd::module_region`).
//!
//! Provides the runtime & library half of Blaze's unified region lattice
//! (`'program > 'module > 'actor > 'region > 'self > 'a`) with **zero `unsafe`**, zero ambient
//! global state, and zero runtime overhead:
//!
//! 1. **Safe `'module` Unload Capability ([`with_loaded_module`], [`ModuleScope`], [`ModuleHandle`],
//!    [`ModuleRef`], [`ModuleFn`]):**
//!    - Uses an invariant lifetime brand (`PhantomData<fn(&'m ()) -> &'m ()>`) combined with a
//!      higher-ranked closure (`for<'m> FnOnce(ModuleHandle<'m, M>) -> R`) so neither
//!      [`ModuleRef<'m, T>`] nor [`ModuleFn<'m, In, Out>`] can escape the module's loaded scope
//!      into `'program` globals or outlive unload — enforced 100% at compile time!
//!    - Unload cleanup runs deterministically via [`core::mem::DropGuard`] on normal return,
//!      early `Err` return, or unwind, strictly after every `'m`-branded handle is dead.
//! 2. **Strict Ownership vs Immortal Borrows ([`OwnedMarker`]):**
//!    - Distinguishes values containing zero borrowed regions (`T: Owned`) from `&'static T` /
//!      `&'program T` references, resolving Rust's overloaded `T: 'static`.
//! 3. **Movable `'self` Backing & Safe Seam ([`StableBacking`], [`SelfCell`], [`RelPtr`], [`RelSlice`]):**
//!    - [`StableBacking`] marks address-stable owners (`Box`, `Vec`, `String`, `Arena`,
//!      `VirtualStackAlloc`, `SizeClassAlloc`, etc.) whose pointee address does not move when the
//!      owning struct moves by value.
//!    - [`SelfCell<Owner, Dep>`] enforces dependent-before-owner drop order by field declaration
//!      order and forbids `&mut Owner` while `Dep` exists, remaining 100% movable and `Pin`-free.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::mem::DropGuard;
use core::ops::Deref;

use blaze_own::LenIdx;

use crate::alloc_stacks::{DualStackAlloc, SizeClassAlloc, VirtualPageDriver, VirtualStackAlloc};
use crate::mem::{Arena, Frame, Heap, RequestArena};

// =================================================================================================
// Part 1: Safe `'module` Unload Capability (HRTB-Branded, Zero-Unsafe)
// =================================================================================================

/// Strong identity of a loaded module / dylib / plugin / JIT `CodeRecord`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ModuleId(pub u64);

impl ModuleId {
    /// Creates a [`ModuleId`] from its numeric handle.
    #[inline]
    pub const fn new(id: u64) -> Self {
        Self(id)
    }

    /// Raw numeric identifier.
    #[inline]
    pub const fn raw(self) -> u64 {
        self.0
    }
}

impl fmt::Display for ModuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "module#{}", self.0)
    }
}

/// Unforgeable invariant phantom brand tying borrows and function pointers to a single loaded
/// `'module` lifetime.
///
/// The private `_brand` field is invariant in `'m`, so `ModuleScope<'m>` cannot be coerced to
/// `'static` / `'program` or widened across distinct `with_loaded_module` invocations.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ModuleScope<'m> {
    id: ModuleId,
    _brand: PhantomData<fn(&'m ()) -> &'m ()>,
}

impl ModuleScope<'_> {
    /// Returns the loaded module's unique identifier.
    #[inline]
    pub const fn id(self) -> ModuleId {
        self.id
    }
}

impl fmt::Debug for ModuleScope<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ModuleScope").field("id", &self.id).finish()
    }
}

/// Borrowed data (`&'m T`, `&'m str`, `&'m [u8]`) tied strictly to a loaded `'module` scope.
///
/// Cannot escape [`with_loaded_module`] into `'program` globals or survive module unload.
pub struct ModuleRef<'m, T: ?Sized> {
    scope: ModuleScope<'m>,
    data: &'m T,
}

impl<'m, T: ?Sized> ModuleRef<'m, T> {
    /// Wraps a reference borrowed from the module branded by `scope`.
    #[inline]
    pub const fn new(scope: ModuleScope<'m>, data: &'m T) -> Self {
        Self { scope, data }
    }

    /// Returns the owning [`ModuleScope`] brand.
    #[inline]
    pub const fn scope(self) -> ModuleScope<'m> {
        self.scope
    }

    /// Borrows the underlying `&'m T` for the module's loaded scope.
    #[inline]
    pub const fn as_ref(self) -> &'m T {
        self.data
    }

    /// Projects a field or subslice while preserving the invariant `'m` brand.
    #[inline]
    pub fn map<U: ?Sized>(self, project: impl FnOnce(&'m T) -> &'m U) -> ModuleRef<'m, U> {
        ModuleRef { scope: self.scope, data: project(self.data) }
    }
}

impl<T: ?Sized> Clone for ModuleRef<'_, T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: ?Sized> Copy for ModuleRef<'_, T> {}

impl<T: ?Sized> Deref for ModuleRef<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.data
    }
}

impl<T: ?Sized + fmt::Debug> fmt::Debug for ModuleRef<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ModuleRef")
            .field("scope", &self.scope)
            .field("data", &self.data)
            .finish()
    }
}

impl<T: ?Sized + PartialEq> PartialEq for ModuleRef<'_, T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.scope == other.scope && self.data == other.data
    }
}

impl<T: ?Sized + Eq> Eq for ModuleRef<'_, T> {}

/// Typed callable entry point living strictly for a loaded `'module` scope.
///
/// Even though the underlying machine pointer is a plain `fn(In) -> Out`, carrying the invariant
/// [`ModuleScope<'m>`] brand statically prevents storing the entry point in `'program` globals
/// or calling it after the module's executable pages are unmapped.
pub struct ModuleFn<'m, In, Out> {
    scope: ModuleScope<'m>,
    entry: fn(In) -> Out,
}

impl<'m, In, Out> ModuleFn<'m, In, Out> {
    /// Brands an entry point with the loaded module's [`ModuleScope`].
    #[inline]
    pub const fn new(scope: ModuleScope<'m>, entry: fn(In) -> Out) -> Self {
        Self { scope, entry }
    }

    /// Returns the owning [`ModuleScope`] brand.
    #[inline]
    pub const fn scope(self) -> ModuleScope<'m> {
        self.scope
    }

    /// Invokes the module entry point while the module is provably still loaded.
    #[inline]
    pub fn call(self, input: In) -> Out {
        (self.entry)(input)
    }
}

impl<In, Out> Clone for ModuleFn<'_, In, Out> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<In, Out> Copy for ModuleFn<'_, In, Out> {}

impl<In, Out> fmt::Debug for ModuleFn<'_, In, Out> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ModuleFn").field("scope", &self.scope).finish()
    }
}

/// Live handle handed to the closure inside [`with_loaded_module`], exposing `'m`-branded borrows
/// and entry points into the loaded module `M`.
pub struct ModuleHandle<'m, M> {
    scope: ModuleScope<'m>,
    module: &'m M,
}

impl<'m, M> ModuleHandle<'m, M> {
    /// Returns the invariant [`ModuleScope`] brand for this loaded module.
    #[inline]
    pub const fn scope(&self) -> ModuleScope<'m> {
        self.scope
    }

    /// Returns the loaded module's [`ModuleId`].
    #[inline]
    pub const fn id(&self) -> ModuleId {
        self.scope.id
    }

    /// Borrows the underlying loaded module descriptor for `'m`.
    #[inline]
    pub const fn module(&self) -> &'m M {
        self.module
    }

    /// Projects a `'m`-branded [`ModuleRef<'m, T>`] from the loaded module.
    #[inline]
    pub fn borrow_ref<T: ?Sized>(
        &self,
        project: impl FnOnce(&'m M) -> &'m T,
    ) -> ModuleRef<'m, T> {
        ModuleRef::new(self.scope, project(self.module))
    }

    /// Brands a typed module entry point `fn(In) -> Out` as a [`ModuleFn<'m, In, Out>`].
    #[inline]
    pub const fn bind_fn<In, Out>(&self, entry: fn(In) -> Out) -> ModuleFn<'m, In, Out> {
        ModuleFn::new(self.scope, entry)
    }
}

impl<M> Clone for ModuleHandle<'_, M> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<M> Copy for ModuleHandle<'_, M> {}

impl<M: fmt::Debug> fmt::Debug for ModuleHandle<'_, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ModuleHandle")
            .field("scope", &self.scope)
            .field("module", &self.module)
            .finish()
    }
}

/// Sans-IO module loader & deterministic unload contract consumed by [`with_loaded_module`].
pub trait ModuleLoader {
    /// In-memory representation of the loaded module (exports, symbol table, data views).
    type Module;
    /// Typed error returned if loading or verification fails.
    type LoadError;
    /// Linear cleanup token returned alongside the module and passed back to [`Self::unload`].
    type UnloadToken;

    /// Returns the unique [`ModuleId`] identifying this load instance.
    fn module_id(&self) -> ModuleId;

    /// Loads the module and produces `(module, unload_token)`.
    fn load(self) -> Result<(Self::Module, Self::UnloadToken), Self::LoadError>;

    /// Deterministically unloads the module once the `'m` scope ends.
    ///
    /// Guaranteed to execute strictly after every [`ModuleHandle<'m, _>`], [`ModuleRef<'m, _>`],
    /// and [`ModuleFn<'m, _, _>`] is statically unreachable.
    fn unload(module: Self::Module, token: Self::UnloadToken);
}

/// Loads a module for an invariant `'m` scope, executes `f` with a [`ModuleHandle<'m, M>`], and
/// deterministically unloads the module on exit (normal return, early `Err`, or unwind).
///
/// Because `F: for<'m> FnOnce(ModuleHandle<'m, L::Module>) -> R`, Rust's HRTB type checking
/// statically forbids returning any [`ModuleRef<'m, T>`], [`ModuleFn<'m, In, Out>`], or
/// [`ModuleScope<'m>`] from `f`.
pub fn with_loaded_module<L, R, F>(loader: L, f: F) -> Result<R, L::LoadError>
where
    L: ModuleLoader,
    F: for<'m> FnOnce(ModuleHandle<'m, L::Module>) -> R,
{
    let id = loader.module_id();
    let (module, token) = loader.load()?;
    let guard = DropGuard::new((module, token), |(m, t)| {
        L::unload(m, t);
    });
    let result = {
        let handle = ModuleHandle {
            scope: ModuleScope { id, _brand: PhantomData },
            module: &guard.0,
        };
        f(handle)
    };
    drop(guard);
    Ok(result)
}

/// Stricter variant of [`with_loaded_module`] requiring the return value `R` to satisfy
/// [`OwnedMarker`] (zero borrowed regions of any kind, not even `&'program` or outer borrows).
pub fn with_loaded_module_owned<L, R, F>(loader: L, f: F) -> Result<R, L::LoadError>
where
    L: ModuleLoader,
    R: OwnedMarker,
    F: for<'m> FnOnce(ModuleHandle<'m, L::Module>) -> R,
{
    with_loaded_module(loader, f)
}

// =================================================================================================
// Part 2: `OwnedMarker` (`T: Owned`) and `StableBacking` Traits
// =================================================================================================

/// Marker trait for types containing **zero borrowed regions** (`T: Owned`).
///
/// Strictly stronger than Rust's `T: 'static`: `&'static str` and `&'program [u8]` do **not**
/// implement `OwnedMarker`, whereas self-contained values (`u64`, `String`, `Vec<u8>`, `Box<[u8]>`,
/// `SelfCell<Owner, Dep>`) do.
pub trait OwnedMarker: 'static {}

impl OwnedMarker for () {}
impl OwnedMarker for bool {}
impl OwnedMarker for char {}
impl OwnedMarker for u8 {}
impl OwnedMarker for u16 {}
impl OwnedMarker for u32 {}
impl OwnedMarker for u64 {}
impl OwnedMarker for u128 {}
impl OwnedMarker for usize {}
impl OwnedMarker for i8 {}
impl OwnedMarker for i16 {}
impl OwnedMarker for i32 {}
impl OwnedMarker for i64 {}
impl OwnedMarker for i128 {}
impl OwnedMarker for isize {}
impl OwnedMarker for f32 {}
impl OwnedMarker for f64 {}
impl OwnedMarker for ModuleId {}
impl OwnedMarker for Heap {}

impl<T: OwnedMarker, const N: usize> OwnedMarker for [T; N] {}
impl<T: OwnedMarker> OwnedMarker for Option<T> {}
impl<T: OwnedMarker, E: OwnedMarker> OwnedMarker for Result<T, E> {}
impl<A: OwnedMarker, B: OwnedMarker> OwnedMarker for (A, B) {}
impl<A: OwnedMarker, B: OwnedMarker, C: OwnedMarker> OwnedMarker for (A, B, C) {}

impl<T: OwnedMarker + ?Sized, A: Allocator + OwnedMarker> OwnedMarker for blaze_own::Box<T, A> {}
impl<T: OwnedMarker, A: Allocator + OwnedMarker> OwnedMarker for blaze_own::Vec<T, A> {}
impl<A: Allocator + OwnedMarker> OwnedMarker for blaze_own::String<A> {}
impl<T: OwnedMarker + ?Sized, A: Allocator + OwnedMarker> OwnedMarker for blaze_own::Arc<T, A> {}
impl<T: OwnedMarker + ?Sized, A: Allocator + OwnedMarker> OwnedMarker for blaze_own::Rc<T, A> {}

impl<T: OwnedMarker> OwnedMarker for blaze_own::cap::Box<T> {}
impl<T: OwnedMarker, I: LenIdx + 'static> OwnedMarker for blaze_own::cap::VecIdx<T, I> {}
impl<I: LenIdx + 'static> OwnedMarker for blaze_own::cap::StringIdx<I> {}
impl<T: OwnedMarker> OwnedMarker for blaze_own::cap::Arc<T> {}
impl<T: OwnedMarker> OwnedMarker for blaze_own::cap::Rc<T> {}
impl<T: OwnedMarker, const N: usize> OwnedMarker for blaze_own::FixedVec<T, N> {}
impl<const N: usize> OwnedMarker for blaze_own::FixedString<N> {}

/// Marker trait for address-stable backing storage (`#[blaze::stable_backing]`).
///
/// Moving a value of a `StableBacking` type bitwise leaves the address of its owned heap/slab
/// allocation unchanged, making it sound as the owner field of a movable, `Pin`-free `'self`
/// struct (and [`SelfCell`]). Inline arrays `[T; N]` deliberately do **not** implement
/// `StableBacking`.
///
/// Note for `Headed` allocators ([`Frame`], [`Arena`], [`SizeClassAlloc`], [`DualStackAlloc`],
/// [`VirtualStackAlloc`]): blocks allocated *from* their slabs remain address-stable across
/// struct moves, whereas pointers to the inline `Header` field itself (`Alloc::of(&owner)`)
/// relocate on move and must not be stored in `'self` fields.
pub trait StableBacking {}

impl<T: ?Sized, A: Allocator> StableBacking for blaze_own::Box<T, A> {}
impl<T, A: Allocator> StableBacking for blaze_own::Vec<T, A> {}
impl<A: Allocator> StableBacking for blaze_own::String<A> {}
impl<T: ?Sized, A: Allocator> StableBacking for blaze_own::Arc<T, A> {}
impl<T: ?Sized, A: Allocator> StableBacking for blaze_own::Rc<T, A> {}

impl<T> StableBacking for blaze_own::cap::Box<T> {}
impl<T, I: LenIdx> StableBacking for blaze_own::cap::VecIdx<T, I> {}
impl<I: LenIdx> StableBacking for blaze_own::cap::StringIdx<I> {}
impl<T> StableBacking for blaze_own::cap::Arc<T> {}
impl<T> StableBacking for blaze_own::cap::Rc<T> {}

impl<T, I: LenIdx> StableBacking for blaze_own::UnmanagedVecIdx<'_, T, I> {}
impl<I: LenIdx> StableBacking for blaze_own::UnmanagedStringIdx<'_, I> {}
impl<T, I: LenIdx> StableBacking for blaze_own::FrameVecIdx<'_, T, I> {}
impl<I: LenIdx> StableBacking for blaze_own::FrameStringIdx<'_, I> {}
impl<T: ?Sized> StableBacking for blaze_own::FrameBox<'_, T> {}

impl<D: VirtualPageDriver> StableBacking for VirtualStackAlloc<D> {}
impl<O> StableBacking for SizeClassAlloc<'_, O> {}
impl StableBacking for DualStackAlloc<'_> {}
impl StableBacking for Frame {}
impl StableBacking for Arena {}
impl StableBacking for RequestArena {}

// =================================================================================================
// Part 3: Safe `#![forbid(unsafe_code)]` `RelPtr`, `RelSlice`, and Movable `SelfCell` Seam
// =================================================================================================

/// Zero-`unsafe`, base-relative element pointer (`RelPtr<'self, T>` library seam) storing a
/// `u32` element index into an owning slab.
///
/// Freely movable and `Copy` regardless of `T`, because resolution is relative to the slab's
/// current base slice rather than an absolute virtual address.
pub struct RelPtr<T> {
    offset: u32,
    _marker: PhantomData<fn() -> T>,
}

impl<T> RelPtr<T> {
    /// Creates a relative pointer at element index `offset`.
    #[inline]
    pub const fn new(offset: u32) -> Self {
        Self { offset, _marker: PhantomData }
    }

    /// Raw element offset within the backing slab.
    #[inline]
    pub const fn offset(self) -> u32 {
        self.offset
    }

    /// Resolves this relative pointer against `slab`, returning `None` if out of bounds.
    #[inline]
    pub fn resolve(self, slab: &[T]) -> Option<&T> {
        let idx = usize::try_from(self.offset).ok()?;
        slab.get(idx)
    }
}

impl<T> Clone for RelPtr<T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for RelPtr<T> {}

impl<T> PartialEq for RelPtr<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.offset == other.offset
    }
}

impl<T> Eq for RelPtr<T> {}

impl<T> Hash for RelPtr<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.offset.hash(state);
    }
}

impl<T> fmt::Debug for RelPtr<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RelPtr").field("offset", &self.offset).finish()
    }
}

impl<T: 'static> OwnedMarker for RelPtr<T> {}

/// Zero-`unsafe`, base-relative contiguous range (`offset..offset + len`) into an owning slab.
pub struct RelSlice<T> {
    offset: u32,
    len: u32,
    _marker: PhantomData<fn() -> T>,
}

impl<T> RelSlice<T> {
    /// Creates a relative slice starting at `offset` with `len` elements.
    #[inline]
    pub const fn new(offset: u32, len: u32) -> Self {
        Self { offset, len, _marker: PhantomData }
    }

    /// Start offset in elements.
    #[inline]
    pub const fn offset(self) -> u32 {
        self.offset
    }

    /// Length in elements.
    #[inline]
    pub const fn len(self) -> u32 {
        self.len
    }

    /// Returns `true` iff `len == 0`.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    /// Resolves this relative range against `slab`, returning `None` if out of bounds or overflowing.
    #[inline]
    pub fn resolve(self, slab: &[T]) -> Option<&[T]> {
        let start = usize::try_from(self.offset).ok()?;
        let count = usize::try_from(self.len).ok()?;
        let end = start.checked_add(count)?;
        slab.get(start..end)
    }
}

impl RelSlice<u8> {
    /// Resolves a UTF-8 string slice inside a byte slab, returning `None` if out of bounds or
    /// invalid UTF-8.
    #[inline]
    pub fn resolve_str(self, slab: &[u8]) -> Option<&str> {
        let bytes = self.resolve(slab)?;
        core::str::from_utf8(bytes).ok()
    }
}

impl<T> Clone for RelSlice<T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for RelSlice<T> {}

impl<T> PartialEq for RelSlice<T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.offset == other.offset && self.len == other.len
    }
}

impl<T> Eq for RelSlice<T> {}

impl<T> Hash for RelSlice<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.offset.hash(state);
        self.len.hash(state);
    }
}

impl<T> fmt::Debug for RelSlice<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RelSlice")
            .field("offset", &self.offset)
            .field("len", &self.len)
            .finish()
    }
}

impl<T: 'static> OwnedMarker for RelSlice<T> {}

/// Movable, `Pin`-free, `#![forbid(unsafe_code)]` self-referential owner/dependent cell.
///
/// Guarantees:
/// 1. `Owner: StableBacking` ensures moving `SelfCell` by value keeps the backing allocation at
///    a fixed address.
/// 2. Field declaration order (`dependent` before `owner`) guarantees `dependent` ALWAYS drops
///    strictly before `owner`.
/// 3. Shared `&Owner` and mutable `&mut Dep` may be accessed simultaneously via
///    [`SelfCell::split_dep_mut`], while `&mut Owner` is statically unreachable until
///    [`SelfCell::into_owner`] drops `dependent` first.
#[derive(Debug, PartialEq, Eq)]
pub struct SelfCell<Owner: StableBacking, Dep> {
    dependent: Dep,
    owner: Owner,
}

impl<Owner: StableBacking, Dep> SelfCell<Owner, Dep> {
    /// Builds a [`SelfCell`] by deriving `dependent` from a shared view of `owner`.
    #[inline]
    pub fn new<F>(owner: Owner, build_dep: F) -> Self
    where
        F: FnOnce(&Owner) -> Dep,
    {
        let dependent = build_dep(&owner);
        Self { dependent, owner }
    }

    /// Fallible constructor deriving `dependent` from `&owner`.
    #[inline]
    pub fn try_new<E, F>(owner: Owner, build_dep: F) -> Result<Self, E>
    where
        F: FnOnce(&Owner) -> Result<Dep, E>,
    {
        let dependent = build_dep(&owner)?;
        Ok(Self { dependent, owner })
    }

    /// Shared immutable access to the stable backing owner (never `&mut` while `dependent` lives).
    #[inline]
    pub const fn owner(&self) -> &Owner {
        &self.owner
    }

    /// Shared access to the dependent state.
    #[inline]
    pub const fn dependent(&self) -> &Dep {
        &self.dependent
    }

    /// Mutable access to the dependent state (safe because `owner` stays immutable).
    #[inline]
    pub const fn dependent_mut(&mut self) -> &mut Dep {
        &mut self.dependent
    }

    /// Simultaneous shared view of `(&owner, &dependent)`.
    #[inline]
    pub const fn split(&self) -> (&Owner, &Dep) {
        (&self.owner, &self.dependent)
    }

    /// View-type-safe split yielding immutable `&owner` alongside mutable `&mut dependent`.
    #[inline]
    pub const fn split_dep_mut(&mut self) -> (&Owner, &mut Dep) {
        (&self.owner, &mut self.dependent)
    }

    /// Drops `dependent` first and recovers the backing `owner` by value.
    #[inline]
    pub fn into_owner(self) -> Owner {
        let Self { dependent, owner } = self;
        drop(dependent);
        owner
    }
}

impl<Owner: StableBacking + OwnedMarker, Dep: OwnedMarker> OwnedMarker for SelfCell<Owner, Dep> {}

#[cfg(test)]
mod tests {
    use core::cell::Cell;

    use blaze_own::testing::heap;

    use super::{
        ModuleFn, ModuleId, ModuleLoader, ModuleRef, OwnedMarker, RelPtr, RelSlice, SelfCell,
        StableBacking, with_loaded_module, with_loaded_module_owned,
    };

    struct FakePlugin {
        banner: &'static str,
        add_one: fn(u32) -> u32,
    }

    fn plugin_add_one(x: u32) -> u32 {
        x.wrapping_add(1)
    }

    struct FakeLoader<'a> {
        id: ModuleId,
        should_fail: bool,
        load_count: &'a Cell<u32>,
        unload_count: &'a Cell<u32>,
    }

    impl<'a> ModuleLoader for FakeLoader<'a> {
        type Module = FakePlugin;
        type LoadError = &'static str;
        type UnloadToken = &'a Cell<u32>;

        fn module_id(&self) -> ModuleId {
            self.id
        }

        fn load(self) -> Result<(Self::Module, Self::UnloadToken), Self::LoadError> {
            if self.should_fail {
                return Err("load_failed");
            }
            self.load_count.set(self.load_count.get() + 1);
            Ok((
                FakePlugin { banner: "blaze-plugin-v1", add_one: plugin_add_one },
                self.unload_count,
            ))
        }

        fn unload(_module: Self::Module, token: Self::UnloadToken) {
            token.set(token.get() + 1);
        }
    }

    #[test]
    fn with_loaded_module_reads_ref_invokes_fn_returns_owned_and_unloads() {
        let loads = Cell::new(0);
        let unloads = Cell::new(0);
        let loader = FakeLoader {
            id: ModuleId::new(7),
            should_fail: false,
            load_count: &loads,
            unload_count: &unloads,
        };

        let out = with_loaded_module_owned(loader, |handle| {
            assert_eq!(handle.id(), ModuleId::new(7));
            assert_eq!(loads.get(), 1);
            assert_eq!(unloads.get(), 0);

            let banner: ModuleRef<'_, str> = handle.borrow_ref(|m| m.banner);
            let entry: ModuleFn<'_, u32, u32> = handle.bind_fn(handle.module().add_one);

            let banner_len = banner.len();
            let computed = entry.call(41);
            (banner_len, computed)
        });

        assert_eq!(out, Ok((15usize, 42u32)));
        assert_eq!(loads.get(), 1);
        assert_eq!(unloads.get(), 1);
    }

    #[test]
    fn with_loaded_module_runs_unload_deterministically_on_early_error_and_skips_on_load_fail() {
        // Case 1: Body returns an early `Err(...)` -> unload MUST still execute exactly once.
        let loads = Cell::new(0);
        let unloads = Cell::new(0);
        let loader = FakeLoader {
            id: ModuleId::new(8),
            should_fail: false,
            load_count: &loads,
            unload_count: &unloads,
        };

        let res: Result<Result<u32, &'static str>, &'static str> =
            with_loaded_module(loader, |handle| {
                let banner: ModuleRef<'_, str> = handle.borrow_ref(|m| m.banner);
                if banner.starts_with("blaze") {
                    return Err("early_abort");
                }
                Ok(0)
            });

        assert_eq!(res, Ok(Err("early_abort")));
        assert_eq!(loads.get(), 1);
        assert_eq!(unloads.get(), 1);

        // Case 2: Load fails -> unload MUST NOT run.
        let loads_fail = Cell::new(0);
        let unloads_fail = Cell::new(0);
        let fail_loader = FakeLoader {
            id: ModuleId::new(9),
            should_fail: true,
            load_count: &loads_fail,
            unload_count: &unloads_fail,
        };
        let fail_res = with_loaded_module(fail_loader, |_| 123u32);
        assert_eq!(fail_res, Err("load_failed"));
        assert_eq!(loads_fail.get(), 0);
        assert_eq!(unloads_fail.get(), 0);
    }

    #[test]
    fn self_cell_enforces_drop_order_and_rel_slice_resolution_across_moves() {
        fn assert_owned<T: OwnedMarker>() {}
        fn assert_stable<T: StableBacking>() {}

        assert_owned::<u64>();
        assert_owned::<(usize, u32)>();
        assert_owned::<RelPtr<u8>>();
        assert_owned::<RelSlice<u8>>();

        let h = heap();
        let alloc = h.alloc();
        let mut backing = blaze_own::Vec::new_in(alloc);
        backing.extend_from_slice(b"hello blaze");

        assert_stable::<blaze_own::Vec<u8, blaze_own::Alloc<'_>>>();
        assert_stable::<blaze_own::Box<[u8], blaze_own::Alloc<'_>>>();
        assert_stable::<blaze_own::String<blaze_own::Alloc<'_>>>();

        // Build movable SelfCell storing a RelSlice into the heap-stable Vec<u8> backing.
        let cell = SelfCell::new(backing, |bytes| {
            assert_eq!(bytes.len(), 11);
            (RelSlice::<u8>::new(0, 5), RelSlice::<u8>::new(6, 5), 0u32)
        });
        // Move `cell` by value (zero `Pin`!).
        let mut moved = cell;
        {
            let (owner, dep) = moved.split_dep_mut();
            assert_eq!(dep.0.resolve_str(owner.as_slice()), Some("hello"));
            assert_eq!(dep.1.resolve_str(owner.as_slice()), Some("blaze"));
            dep.2 += 1;
        }
        assert_eq!(moved.dependent().2, 1);

        // Verify drop order strictly drops dependent before owner using an explicit Drop tracker.
        let log: Cell<[u8; 2]> = Cell::new([0, 0]);
        let step: Cell<usize> = Cell::new(0);

        struct TrackedDep<'a> {
            log: &'a Cell<[u8; 2]>,
            step: &'a Cell<usize>,
        }
        impl Drop for TrackedDep<'_> {
            fn drop(&mut self) {
                let idx = self.step.get();
                let mut arr = self.log.get();
                if let Some(slot) = arr.get_mut(idx) {
                    *slot = 1; // dependent dropped
                }
                self.log.set(arr);
                self.step.set(idx + 1);
            }
        }

        struct TrackedOwner<'a> {
            log: &'a Cell<[u8; 2]>,
            step: &'a Cell<usize>,
        }
        impl Drop for TrackedOwner<'_> {
            fn drop(&mut self) {
                let idx = self.step.get();
                let mut arr = self.log.get();
                if let Some(slot) = arr.get_mut(idx) {
                    *slot = 2; // owner dropped
                }
                self.log.set(arr);
                self.step.set(idx + 1);
            }
        }

        let boxed_owner = blaze_own::Box::new_in(TrackedOwner { log: &log, step: &step }, alloc);
        {
            let tracked = SelfCell::new(boxed_owner, |_| TrackedDep { log: &log, step: &step });
            let _moved_tracked = tracked;
        }
        // Dependent (1) MUST drop strictly before owner (2)!
        assert_eq!(log.get(), [1, 2]);
    }
}
