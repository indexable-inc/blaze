//! Zero-TLS, `#![forbid(unsafe_code)]` Lexical Context Parameters (`bstd::context`).
//!
//! # Two-Tier Design
//! 1. **Compiler-native lexical context parameters** (`blaze_ty::context_ty`,
//!    `blaze_typeck::rules::context`): `using cx: &Cx, alloc: Alloc` and `with(...)` blocks
//!    lowered deterministically to hidden ABI register parameters with zero TLS.
//! 2. **Portable zero-cost Rust surface (this module)**: works in any `#![no_std]` Blaze crate
//!    today with **zero `unsafe`**, **zero TLS**, **zero ambient globals** (Rule 75), and
//!    **zero heap allocations**, bundling `(&Cx, Alloc<'_>, &Clock)` into a single `&CxBundle<...>`
//!    register parameter without `#[expect(clippy::too_many_arguments)]`:
//!
//! ```ignore
//! bstd::using_fn! {
//!     pub fn leaf<'a>(n: u32) -> u32
//!     using(alloc: Alloc<'a>, clock: &Clock)
//!     {
//!         ...
//!     }
//! }
//!
//! bstd::using_fn! {
//!     pub fn mid<'a>(n: u32) -> u32
//!     using(ctx => cx: &Cx, alloc: Alloc<'a>, clock: &Clock)
//!     {
//!         bstd::call_using!(ctx => leaf(n + 1))
//!     }
//! }
//!
//! let out = bstd::with_context!(ctx = (&cx, alloc, &clock) => {
//!     bstd::call_using!(ctx => mid(41))
//! });
//! ```

#![forbid(unsafe_code)]

use crate::{clock::Clock, cx::Cx, mem::Alloc};

/// Compile-time slot witness: context capability lives in [`CxBundle::first`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot0;

/// Compile-time slot witness: context capability lives in [`CxBundle::second`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot1;

/// Compile-time slot witness: context capability lives in [`CxBundle::third`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot2;

/// Compile-time slot witness: context capability lives in [`CxBundle::fourth`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot3;

/// Zero-sized marker for an unused second slot in [`CxBundle`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Empty1;

/// Zero-sized marker for an unused third slot in [`CxBundle`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Empty2;

/// Zero-sized marker for an unused fourth slot in [`CxBundle`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Empty3;

/// Auto trait satisfied by every real context capability type and explicitly opted out by
/// [`Empty1`], [`Empty2`], and [`Empty3`] so [`ExtendContext`] impls per arity are disjoint.
pub auto trait NotEmptySlot {}
impl !NotEmptySlot for Empty1 {}
impl !NotEmptySlot for Empty2 {}
impl !NotEmptySlot for Empty3 {}

/// Zero-TLS lexical context capability projection: extracts `&T` from an explicit context bundle.
///
/// The defaulted slot witness `S = Slot0` allows concrete single-capability callers to write
/// `C: HasContext<T>` while multi-capability [`CxBundle`] callers infer `S` automatically in any
/// order — and fail at compile time with an ambiguity error if the same type appears twice.
pub trait HasContext<T: ?Sized, S = Slot0> {
    /// Borrows context capability `T` from this explicit bundle.
    fn get_context(&self) -> &T;
}

/// Exclusive mutable lexical context projection: extracts `&mut T` from an explicit context bundle.
pub trait HasContextMut<T: ?Sized, S = Slot0>: HasContext<T, S> {
    /// Mutably borrows context capability `T` from this explicit bundle.
    fn get_context_mut(&mut self) -> &mut T;
}

/// Type-directed lexical shadowing: produces a new stack-allocated bundle with the slot holding
/// `T` replaced by `value`, leaving the outer bundle untouched when the inner lexical scope exits.
pub trait ReplaceContext<T, S = Slot0>: Sized {
    /// Resulting bundle type after overriding `T`.
    type Replaced;

    /// Replaces the unique slot holding `T` with `value`.
    fn replace_context(self, value: T) -> Self::Replaced;
}

/// Type-directed lexical extension: appends one additional context capability `T` to a [`CxBundle`]
/// on the stack with zero heap allocation.
pub trait ExtendContext<T>: Sized {
    /// Resulting bundle type containing `T` in the next empty slot.
    type Extended;

    /// Extends `self` with `value` in its next unused slot.
    fn extend_context(self, value: T) -> Self::Extended;
}

impl<C: HasContext<T, S> + ?Sized, T: ?Sized, S> HasContext<T, S> for &C {
    #[inline(always)]
    fn get_context(&self) -> &T {
        (**self).get_context()
    }
}

impl<C: HasContext<T, S> + ?Sized, T: ?Sized, S> HasContext<T, S> for &mut C {
    #[inline(always)]
    fn get_context(&self) -> &T {
        (**self).get_context()
    }
}

impl<C: HasContextMut<T, S> + ?Sized, T: ?Sized, S> HasContextMut<T, S> for &mut C {
    #[inline(always)]
    fn get_context_mut(&mut self) -> &mut T {
        (**self).get_context_mut()
    }
}

/// Extracts `&T` from any explicit lexical context bundle `cx`, inferring the slot witness `S`.
#[inline(always)]
pub fn ctx_get<C: HasContext<T, S> + ?Sized, T: ?Sized, S>(cx: &C) -> &T {
    cx.get_context()
}

/// Extracts `&mut T` from any explicit mutable lexical context bundle `cx`, inferring `S`.
#[inline(always)]
pub fn ctx_get_mut<C: HasContextMut<T, S> + ?Sized, T: ?Sized, S>(cx: &mut C) -> &mut T {
    cx.get_context_mut()
}

/// Stack-allocated bundle of 1 to 4 explicit lexical context capabilities passed as a single
/// `&CxBundle<...>` register parameter (zero TLS, zero heap allocation).
///
/// Unused trailing slots are distinct zero-sized markers ([`Empty1`], [`Empty2`], [`Empty3`])
/// contributing zero bytes to size and zero risk of slot ambiguity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CxBundle<A, B = Empty1, C = Empty2, D = Empty3> {
    pub first: A,
    pub second: B,
    pub third: C,
    pub fourth: D,
}

/// Standard Blaze context bundle threading `(&Cx, Alloc<'_>, &Clock)` as one `&StandardCx<'_>`
/// register parameter.
pub type StandardCx<'a> = CxBundle<&'a Cx, Alloc<'a>, &'a Clock>;

impl<A> CxBundle<A, Empty1, Empty2, Empty3> {
    /// Bundles one context capability.
    #[inline(always)]
    pub const fn new(first: A) -> Self {
        Self { first, second: Empty1, third: Empty2, fourth: Empty3 }
    }
}

impl<A, B> CxBundle<A, B, Empty2, Empty3> {
    /// Bundles two context capabilities.
    #[inline(always)]
    pub const fn pair(first: A, second: B) -> Self {
        Self { first, second, third: Empty2, fourth: Empty3 }
    }
}

impl<A, B, C> CxBundle<A, B, C, Empty3> {
    /// Bundles three context capabilities (e.g., `CxBundle::triple(&cx, alloc, &clock)`).
    #[inline(always)]
    pub const fn triple(first: A, second: B, third: C) -> Self {
        Self { first, second, third, fourth: Empty3 }
    }
}

impl<A, B, C, D> CxBundle<A, B, C, D> {
    /// Bundles four context capabilities.
    #[inline(always)]
    pub const fn quad(first: A, second: B, third: C, fourth: D) -> Self {
        Self { first, second, third, fourth }
    }

    /// Type-directed read of capability `T` in any slot order.
    #[inline(always)]
    pub fn get<T: ?Sized, S>(&self) -> &T
    where
        Self: HasContext<T, S>,
    {
        self.get_context()
    }

    /// Type-directed exclusive mutable borrow of capability `T` in any slot order.
    #[inline(always)]
    pub fn get_mut<T: ?Sized, S>(&mut self) -> &mut T
    where
        Self: HasContextMut<T, S>,
    {
        self.get_context_mut()
    }

    /// Shadows the unique slot matching `T` with `value`, returning a new stack bundle.
    #[inline(always)]
    pub fn with_override<T, S>(self, value: T) -> <Self as ReplaceContext<T, S>>::Replaced
    where
        Self: ReplaceContext<T, S>,
    {
        self.replace_context(value)
    }

    /// Appends one capability `T` into the next empty slot, returning the extended stack bundle.
    #[inline(always)]
    pub fn with_added<T>(self, value: T) -> <Self as ExtendContext<T>>::Extended
    where
        Self: ExtendContext<T>,
    {
        self.extend_context(value)
    }

    /// Simultaneously borrows all four slots disjointly as mutable references.
    #[inline(always)]
    pub fn split_mut(&mut self) -> (&mut A, &mut B, &mut C, &mut D) {
        (&mut self.first, &mut self.second, &mut self.third, &mut self.fourth)
    }
}

impl<A, B, C, D> HasContext<A, Slot0> for CxBundle<A, B, C, D> {
    #[inline(always)]
    fn get_context(&self) -> &A {
        &self.first
    }
}

impl<A, B, C, D> HasContext<B, Slot1> for CxBundle<A, B, C, D> {
    #[inline(always)]
    fn get_context(&self) -> &B {
        &self.second
    }
}

impl<A, B, C, D> HasContext<C, Slot2> for CxBundle<A, B, C, D> {
    #[inline(always)]
    fn get_context(&self) -> &C {
        &self.third
    }
}

impl<A, B, C, D> HasContext<D, Slot3> for CxBundle<A, B, C, D> {
    #[inline(always)]
    fn get_context(&self) -> &D {
        &self.fourth
    }
}

impl<A, B, C, D> HasContextMut<A, Slot0> for CxBundle<A, B, C, D> {
    #[inline(always)]
    fn get_context_mut(&mut self) -> &mut A {
        &mut self.first
    }
}

impl<A, B, C, D> HasContextMut<B, Slot1> for CxBundle<A, B, C, D> {
    #[inline(always)]
    fn get_context_mut(&mut self) -> &mut B {
        &mut self.second
    }
}

impl<A, B, C, D> HasContextMut<C, Slot2> for CxBundle<A, B, C, D> {
    #[inline(always)]
    fn get_context_mut(&mut self) -> &mut C {
        &mut self.third
    }
}

impl<A, B, C, D> HasContextMut<D, Slot3> for CxBundle<A, B, C, D> {
    #[inline(always)]
    fn get_context_mut(&mut self) -> &mut D {
        &mut self.fourth
    }
}

impl<A, B, C, D> ReplaceContext<A, Slot0> for CxBundle<A, B, C, D> {
    type Replaced = CxBundle<A, B, C, D>;

    #[inline(always)]
    fn replace_context(self, value: A) -> Self::Replaced {
        CxBundle { first: value, second: self.second, third: self.third, fourth: self.fourth }
    }
}

impl<A, B, C, D> ReplaceContext<B, Slot1> for CxBundle<A, B, C, D> {
    type Replaced = CxBundle<A, B, C, D>;

    #[inline(always)]
    fn replace_context(self, value: B) -> Self::Replaced {
        CxBundle { first: self.first, second: value, third: self.third, fourth: self.fourth }
    }
}

impl<A, B, C, D> ReplaceContext<C, Slot2> for CxBundle<A, B, C, D> {
    type Replaced = CxBundle<A, B, C, D>;

    #[inline(always)]
    fn replace_context(self, value: C) -> Self::Replaced {
        CxBundle { first: self.first, second: self.second, third: value, fourth: self.fourth }
    }
}

impl<A, B, C, D> ReplaceContext<D, Slot3> for CxBundle<A, B, C, D> {
    type Replaced = CxBundle<A, B, C, D>;

    #[inline(always)]
    fn replace_context(self, value: D) -> Self::Replaced {
        CxBundle { first: self.first, second: self.second, third: self.third, fourth: value }
    }
}

impl<A, B> ExtendContext<B> for CxBundle<A, Empty1, Empty2, Empty3> {
    type Extended = CxBundle<A, B, Empty2, Empty3>;

    #[inline(always)]
    fn extend_context(self, value: B) -> Self::Extended {
        CxBundle { first: self.first, second: value, third: Empty2, fourth: Empty3 }
    }
}

impl<A, B: NotEmptySlot, C> ExtendContext<C> for CxBundle<A, B, Empty2, Empty3> {
    type Extended = CxBundle<A, B, C, Empty3>;

    #[inline(always)]
    fn extend_context(self, value: C) -> Self::Extended {
        CxBundle { first: self.first, second: self.second, third: value, fourth: Empty3 }
    }
}

impl<A, B: NotEmptySlot, C: NotEmptySlot, D> ExtendContext<D> for CxBundle<A, B, C, Empty3> {
    type Extended = CxBundle<A, B, C, D>;

    #[inline(always)]
    fn extend_context(self, value: D) -> Self::Extended {
        CxBundle { first: self.first, second: self.second, third: self.third, fourth: value }
    }
}

/// Declares a function with lexical `using(...)` context parameters lowered to a single leading
/// `&__BlazeCx` bundle reference parameter (zero TLS, zero heap allocation).
///
/// # Forms
/// - Forwarding form (binds lexical context handle `ctx` for nested [`call_using!`] calls):
///   `using_fn! { pub fn work<'a>(x: u32) -> u32 using(ctx => cx: &Cx, alloc: Alloc<'a>) { ... } }`
/// - Leaf form (no forwarding needed):
///   `using_fn! { pub fn leaf<'a>(x: u32) -> u32 using(alloc: Alloc<'a>, clock: &Clock) { ... } }`
///
/// # Binding kinds inside `using(...)`
/// - `name: &Ty` — extracts `&Ty` with an independent inferred lifetime from the bundle.
/// - `name: &'a Ty` — extracts `&'a Ty` with explicit lifetime `'a`.
/// - `ref name: Ty` — borrows `&Ty` from a value stored directly in the bundle (works for non-`Copy` types).
/// - `name: Ty` — copies a `Copy` handle (such as `Alloc<'a>`) out of the bundle.
#[macro_export]
macro_rules! using_fn {
    (
        $(#[$meta:meta])*
        $vis:vis fn $name:ident < $($lt:lifetime),+ $(,)? > ( $($arg:ident : $aty:ty),* $(,)? ) $($tail:tt)+
    ) => {
        $crate::__blaze_using_ret! {
            meta: [$(#[$meta])*]
            vis: [$vis]
            name: $name
            args: [$($arg : $aty,)*]
            gen: [$($lt),+]
            ret: []
            tail: [$($tail)+]
        }
    };
    (
        $(#[$meta:meta])*
        $vis:vis fn $name:ident < $($lt:lifetime),+ , $($tp:ident),+ $(,)? > ( $($arg:ident : $aty:ty),* $(,)? ) $($tail:tt)+
    ) => {
        $crate::__blaze_using_ret! {
            meta: [$(#[$meta])*]
            vis: [$vis]
            name: $name
            args: [$($arg : $aty,)*]
            gen: [$($lt),+ , $($tp),+]
            ret: []
            tail: [$($tail)+]
        }
    };
    (
        $(#[$meta:meta])*
        $vis:vis fn $name:ident < $($tp:ident),+ $(,)? > ( $($arg:ident : $aty:ty),* $(,)? ) $($tail:tt)+
    ) => {
        $crate::__blaze_using_ret! {
            meta: [$(#[$meta])*]
            vis: [$vis]
            name: $name
            args: [$($arg : $aty,)*]
            gen: [$($tp),+]
            ret: []
            tail: [$($tail)+]
        }
    };
    (
        $(#[$meta:meta])*
        $vis:vis fn $name:ident ( $($arg:ident : $aty:ty),* $(,)? ) $($tail:tt)+
    ) => {
        $crate::__blaze_using_ret! {
            meta: [$(#[$meta])*]
            vis: [$vis]
            name: $name
            args: [$($arg : $aty,)*]
            gen: []
            ret: []
            tail: [$($tail)+]
        }
    };
}

/// Internal return-type / `using(...)` splitter for [`crate::using_fn!`].
#[doc(hidden)]
#[macro_export]
macro_rules! __blaze_using_ret {
    // Forwarding form: `using(ctx => ...)`
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        args: [$($args:tt)*]
        gen: [$($gen:tt)*]
        ret: [$($ret:tt)*]
        tail: [using ( $ctx:ident => $($using_spec:tt)+ ) $body:block]
    ) => {
        $crate::__blaze_using_split_generics! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            ctx: $ctx
            args: [$($args)*]
            ret: [$($ret)*]
            using_spec: [$($using_spec)+]
            body: $body
            lts: []
            rest: [$($gen)*]
        }
    };
    // Leaf form: `using(...)`
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        args: [$($args:tt)*]
        gen: [$($gen:tt)*]
        ret: [$($ret:tt)*]
        tail: [using ( $($using_spec:tt)+ ) $body:block]
    ) => {
        $crate::__blaze_using_split_generics! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            ctx: __blaze_leaf_ctx
            args: [$($args)*]
            ret: [$($ret)*]
            using_spec: [$($using_spec)+]
            body: $body
            lts: []
            rest: [$($gen)*]
        }
    };
    // Accumulate return-type tokens (`-> RetTy`) up to `using(...)`.
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        args: [$($args:tt)*]
        gen: [$($gen:tt)*]
        ret: [$($ret:tt)*]
        tail: [$tok:tt $($rest:tt)+]
    ) => {
        $crate::__blaze_using_ret! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            args: [$($args)*]
            gen: [$($gen)*]
            ret: [$($ret)* $tok]
            tail: [$($rest)+]
        }
    };
}

/// Internal generic splitter for [`crate::using_fn!`]: keeps all lifetimes before all type params.
#[doc(hidden)]
#[macro_export]
macro_rules! __blaze_using_split_generics {
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        using_spec: [$($using_spec:tt)+]
        body: $body:block
        lts: [$($lts:tt)*]
        rest: [$lt:lifetime , $($tail:tt)*]
    ) => {
        $crate::__blaze_using_split_generics! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            ctx: $ctx
            args: [$($arg : $aty,)*]
            ret: [$($ret)*]
            using_spec: [$($using_spec)+]
            body: $body
            lts: [$($lts)* $lt,]
            rest: [$($tail)*]
        }
    };
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        using_spec: [$($using_spec:tt)+]
        body: $body:block
        lts: [$($lts:tt)*]
        rest: [$lt:lifetime]
    ) => {
        $crate::__blaze_using_split_generics! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            ctx: $ctx
            args: [$($arg : $aty,)*]
            ret: [$($ret)*]
            using_spec: [$($using_spec)+]
            body: $body
            lts: [$($lts)* $lt,]
            rest: []
        }
    };
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        using_spec: [$($using_spec:tt)+]
        body: $body:block
        lts: [$($lts:tt)*]
        rest: [$($rest:tt)+]
    ) => {
        $crate::__blaze_using_parse! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            user_lts: [$($lts)*]
            user_tys: [$($rest)+ ,]
            ctx: $ctx
            args: [$($arg : $aty,)*]
            ret: [$($ret)*]
            body: $body
            synth_lts: []
            slots: []
            bounds: []
            lets: []
            avail_slots: [__BlazeS0, __BlazeS1, __BlazeS2, __BlazeS3, __BlazeS4, __BlazeS5, __BlazeS6, __BlazeS7,]
            avail_lts: ['__blaze_cx0, '__blaze_cx1, '__blaze_cx2, '__blaze_cx3, '__blaze_cx4, '__blaze_cx5, '__blaze_cx6, '__blaze_cx7,]
            pending: [$($using_spec)+]
        }
    };
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        using_spec: [$($using_spec:tt)+]
        body: $body:block
        lts: [$($lts:tt)*]
        rest: []
    ) => {
        $crate::__blaze_using_parse! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            user_lts: [$($lts)*]
            user_tys: []
            ctx: $ctx
            args: [$($arg : $aty,)*]
            ret: [$($ret)*]
            body: $body
            synth_lts: []
            slots: []
            bounds: []
            lets: []
            avail_slots: [__BlazeS0, __BlazeS1, __BlazeS2, __BlazeS3, __BlazeS4, __BlazeS5, __BlazeS6, __BlazeS7,]
            avail_lts: ['__blaze_cx0, '__blaze_cx1, '__blaze_cx2, '__blaze_cx3, '__blaze_cx4, '__blaze_cx5, '__blaze_cx6, '__blaze_cx7,]
            pending: [$($using_spec)+]
        }
    };
}

/// Internal `using(...)` parameter parser and emitter for [`crate::using_fn!`].
#[doc(hidden)]
#[macro_export]
macro_rules! __blaze_using_parse {
    // Finished parsing all `using(...)` items: emit the lowered single-context-param function.
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        user_lts: [$($user_lts:tt)*]
        user_tys: [$($user_tys:tt)*]
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        body: $body:block
        synth_lts: [$($synth_lts:tt)*]
        slots: [$($slots:tt)*]
        bounds: [$($bounds:tt)+]
        lets: [$($lets:tt)*]
        avail_slots: [$($avail_slots:tt)*]
        avail_lts: [$($avail_lts:tt)*]
        pending: []
    ) => {
        $($meta)*
        $vis fn $name < $($user_lts)* $($synth_lts)* $($user_tys)* __BlazeCx, $($slots)* > (
            $ctx : &__BlazeCx
            $(, $arg : $aty)*
        ) $($ret)*
        where
            __BlazeCx: $($bounds)+ ?Sized,
        {
            $($lets)*
            $body
        }
    };

    // `ref name: Ty` -> borrows `&Ty` from a value stored directly in the bundle (supports non-Copy).
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        user_lts: [$($user_lts:tt)*]
        user_tys: [$($user_tys:tt)*]
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        body: $body:block
        synth_lts: [$($synth_lts:tt)*]
        slots: [$($slots:tt)*]
        bounds: [$($bounds:tt)*]
        lets: [$($lets:tt)*]
        avail_slots: [$slot:ident, $($rem_slot:ident,)*]
        avail_lts: [$($avail_lts:tt)*]
        pending: [ref $cname:ident : $cty:ty $(, $($rest:tt)*)?]
    ) => {
        $crate::__blaze_using_parse! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            user_lts: [$($user_lts)*]
            user_tys: [$($user_tys)*]
            ctx: $ctx
            args: [$($arg : $aty,)*]
            ret: [$($ret)*]
            body: $body
            synth_lts: [$($synth_lts)*]
            slots: [$($slots)* $slot,]
            bounds: [$($bounds)* $crate::context::HasContext<$cty, $slot> +]
            lets: [$($lets)* let $cname: &$cty = $crate::context::ctx_get::<__BlazeCx, $cty, $slot>($ctx);]
            avail_slots: [$($rem_slot,)*]
            avail_lts: [$($avail_lts)*]
            pending: [$($($rest)*)?]
        }
    };

    // `name: &'a Ty` -> extracts `&'a Ty` with explicit lifetime `'a`.
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        user_lts: [$($user_lts:tt)*]
        user_tys: [$($user_tys:tt)*]
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        body: $body:block
        synth_lts: [$($synth_lts:tt)*]
        slots: [$($slots:tt)*]
        bounds: [$($bounds:tt)*]
        lets: [$($lets:tt)*]
        avail_slots: [$slot:ident, $($rem_slot:ident,)*]
        avail_lts: [$($avail_lts:tt)*]
        pending: [$cname:ident : &$clt:lifetime $cty:ty $(, $($rest:tt)*)?]
    ) => {
        $crate::__blaze_using_parse! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            user_lts: [$($user_lts)*]
            user_tys: [$($user_tys)*]
            ctx: $ctx
            args: [$($arg : $aty,)*]
            ret: [$($ret)*]
            body: $body
            synth_lts: [$($synth_lts)*]
            slots: [$($slots)* $slot,]
            bounds: [$($bounds)* $crate::context::HasContext<&$clt $cty, $slot> +]
            lets: [$($lets)* let $cname: &$clt $cty = *$crate::context::ctx_get::<__BlazeCx, &$clt $cty, $slot>($ctx);]
            avail_slots: [$($rem_slot,)*]
            avail_lts: [$($avail_lts)*]
            pending: [$($($rest)*)?]
        }
    };

    // `name: &Ty` -> synthesizes an independent lifetime `'__blaze_cxN` so callers can combine
    // capabilities with distinct lifetimes without borrow-checker friction.
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        user_lts: [$($user_lts:tt)*]
        user_tys: [$($user_tys:tt)*]
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        body: $body:block
        synth_lts: [$($synth_lts:tt)*]
        slots: [$($slots:tt)*]
        bounds: [$($bounds:tt)*]
        lets: [$($lets:tt)*]
        avail_slots: [$slot:ident, $($rem_slot:ident,)*]
        avail_lts: [$flt:lifetime, $($rem_lt:lifetime,)*]
        pending: [$cname:ident : &$cty:ty $(, $($rest:tt)*)?]
    ) => {
        $crate::__blaze_using_parse! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            user_lts: [$($user_lts)*]
            user_tys: [$($user_tys)*]
            ctx: $ctx
            args: [$($arg : $aty,)*]
            ret: [$($ret)*]
            body: $body
            synth_lts: [$($synth_lts)* $flt,]
            slots: [$($slots)* $slot,]
            bounds: [$($bounds)* $crate::context::HasContext<&$flt $cty, $slot> +]
            lets: [$($lets)* let $cname: &$flt $cty = *$crate::context::ctx_get::<__BlazeCx, &$flt $cty, $slot>($ctx);]
            avail_slots: [$($rem_slot,)*]
            avail_lts: [$($rem_lt,)*]
            pending: [$($($rest)*)?]
        }
    };

    // `name: Ty` -> copies a `Copy` handle (e.g., `Alloc<'a>`) out of the bundle.
    (
        meta: [$($meta:tt)*]
        vis: [$vis:vis]
        name: $name:ident
        user_lts: [$($user_lts:tt)*]
        user_tys: [$($user_tys:tt)*]
        ctx: $ctx:ident
        args: [$($arg:ident : $aty:ty,)*]
        ret: [$($ret:tt)*]
        body: $body:block
        synth_lts: [$($synth_lts:tt)*]
        slots: [$($slots:tt)*]
        bounds: [$($bounds:tt)*]
        lets: [$($lets:tt)*]
        avail_slots: [$slot:ident, $($rem_slot:ident,)*]
        avail_lts: [$($avail_lts:tt)*]
        pending: [$cname:ident : $cty:ty $(, $($rest:tt)*)?]
    ) => {
        $crate::__blaze_using_parse! {
            meta: [$($meta)*]
            vis: [$vis]
            name: $name
            user_lts: [$($user_lts)*]
            user_tys: [$($user_tys)*]
            ctx: $ctx
            args: [$($arg : $aty,)*]
            ret: [$($ret)*]
            body: $body
            synth_lts: [$($synth_lts)*]
            slots: [$($slots)* $slot,]
            bounds: [$($bounds)* $crate::context::HasContext<$cty, $slot> +]
            lets: [$($lets)* let $cname: $cty = *$crate::context::ctx_get::<__BlazeCx, $cty, $slot>($ctx);]
            avail_slots: [$($rem_slot,)*]
            avail_lts: [$($avail_lts)*]
            pending: [$($($rest)*)?]
        }
    };
}

/// Introduces, extends, or shadows an explicit zero-TLS lexical context bundle on the stack.
///
/// # Forms
/// - Construct a 1..4 capability bundle: `with_context!(ctx = (&cx, alloc, &clock) => { ... })`
/// - Bind an existing [`CxBundle`]: `with_context!(ctx = my_bundle => { ... })`
/// - Shadow one capability by type: `with_context!(ctx => override inner_alloc => { ... })`
/// - Extend a bundle with an extra capability: `with_context!(ctx => add &clock => { ... })`
#[macro_export]
macro_rules! with_context {
    ($ctx:ident => override $val:expr => $body:block) => {{
        let __blaze_cx_shadow = $crate::context::ReplaceContext::replace_context(*$ctx, $val);
        let $ctx = &__blaze_cx_shadow;
        $body
    }};
    ($ctx:ident => add $val:expr => $body:block) => {{
        let __blaze_cx_ext = $crate::context::ExtendContext::extend_context(*$ctx, $val);
        let $ctx = &__blaze_cx_ext;
        $body
    }};
    ($ctx:ident = ($a:expr, $b:expr, $c:expr, $d:expr $(,)?) => $body:block) => {{
        let __blaze_cx_bundle = $crate::context::CxBundle::quad($a, $b, $c, $d);
        let $ctx = &__blaze_cx_bundle;
        $body
    }};
    ($ctx:ident = ($a:expr, $b:expr, $c:expr $(,)?) => $body:block) => {{
        let __blaze_cx_bundle = $crate::context::CxBundle::triple($a, $b, $c);
        let $ctx = &__blaze_cx_bundle;
        $body
    }};
    ($ctx:ident = ($a:expr, $b:expr $(,)?) => $body:block) => {{
        let __blaze_cx_bundle = $crate::context::CxBundle::pair($a, $b);
        let $ctx = &__blaze_cx_bundle;
        $body
    }};
    ($ctx:ident = ($a:expr $(,)?) => $body:block) => {{
        let __blaze_cx_bundle = $crate::context::CxBundle::new($a);
        let $ctx = &__blaze_cx_bundle;
        $body
    }};
    ($ctx:ident = $bundle:expr => $body:block) => {{
        let __blaze_cx_bundle = $bundle;
        let $ctx = &__blaze_cx_bundle;
        $body
    }};
}

/// Invokes a function declared with [`crate::using_fn!`], threading the active lexical context
/// bundle `ctx` as its single hidden leading reference parameter.
#[macro_export]
macro_rules! call_using {
    ($ctx:expr => :: $($path:ident)::+ $(:: < $($turbo:ty),+ $(,)? >)? ( )) => {
        :: $($path)::+ $(:: < $($turbo),+ >)? ($ctx)
    };
    ($ctx:expr => :: $($path:ident)::+ $(:: < $($turbo:ty),+ $(,)? >)? ( $($arg:expr),+ $(,)? )) => {
        :: $($path)::+ $(:: < $($turbo),+ >)? ($ctx, $($arg),+)
    };
    ($ctx:expr => $($path:ident)::+ $(:: < $($turbo:ty),+ $(,)? >)? ( )) => {
        $($path)::+ $(:: < $($turbo),+ >)? ($ctx)
    };
    ($ctx:expr => $($path:ident)::+ $(:: < $($turbo:ty),+ $(,)? >)? ( $($arg:expr),+ $(,)? )) => {
        $($path)::+ $(:: < $($turbo),+ >)? ($ctx, $($arg),+)
    };
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use blaze_own::{Alloc, Erased, Inline, Vec};

    use super::{CxBundle, HasContext, HasContextMut, StandardCx};

    #[derive(Debug, PartialEq, Eq)]
    struct TaskCx {
        request_id: u32,
    }

    #[derive(Debug, PartialEq, Eq)]
    struct VirtualClock {
        now_ms: u32,
    }

    #[derive(Debug, PartialEq, Eq)]
    struct Metrics {
        calls: u32,
    }

    // Layer 3 (leaf): requires only `(Alloc<'a>, &VirtualClock)` — a subset of the caller's bundle.
    crate::using_fn! {
        fn layer3_leaf<'a>(seed: u32) -> u32
        using(alloc: Alloc<'a>, clock: &VirtualClock)
        {
            let mut scratch: Vec<u32, Alloc<'a>> = Vec::with_capacity_in(2, alloc);
            scratch.push(seed);
            scratch.push(clock.now_ms);
            scratch[0].saturating_add(scratch[1])
        }
    }

    // Layer 2 (middle): uses `cx` directly and forwards the entire bundle to `layer3_leaf`.
    crate::using_fn! {
        fn layer2_middle<'a>(base: u32) -> u32
        using(ctx => cx: &TaskCx, _alloc: Alloc<'a>, _clock: &VirtualClock)
        {
            let tagged = base.saturating_add(cx.request_id);
            crate::call_using!(ctx => layer3_leaf(tagged))
        }
    }

    // Layer 1 (entry): threads the single `&__BlazeCx` register parameter across 3 layers.
    crate::using_fn! {
        fn layer1_top<'a>(input: u32) -> u32
        using(ctx => _cx: &TaskCx, _alloc: Alloc<'a>, _clock: &VirtualClock)
        {
            crate::call_using!(ctx => layer2_middle(input.saturating_mul(2)))
        }
    }

    // Non-Copy capability borrowed via `ref` directly from a bundle.
    struct Config {
        scale: u32,
    }

    crate::using_fn! {
        fn scaled(x: u32) -> u32
        using(ref cfg: Config)
        {
            x.saturating_mul(cfg.scale)
        }
    }

    #[test]
    fn three_layer_implicit_context_threading_zero_tls_zero_heap() {
        // One reference to `StandardCx` (`(&Cx, Alloc<'_>, &Clock)`) is a single pointer register.
        assert_eq!(size_of::<&StandardCx<'_>>(), size_of::<usize>());

        // Pure stack-backed allocators: ZERO global heap allocations anywhere in this test!
        let outer_buf = Inline::<256>::new();
        let outer_erased = Erased::new(&outer_buf);
        let outer_alloc = outer_erased.handle();

        let inner_buf = Inline::<256>::new();
        let inner_erased = Erased::new(&inner_buf);
        let inner_alloc = inner_erased.handle();

        let cx = TaskCx { request_id: 7 };
        let clock_a = VirtualClock { now_ms: 100 };
        let clock_b = VirtualClock { now_ms: 500 };

        // 1. 3-layer threading: `input = 5` -> `layer1_top(10)` -> `layer2_middle(17)` -> `layer3_leaf(117)`.
        let result = crate::with_context!(ctx = (&cx, outer_alloc, &clock_a) => {
            crate::call_using!(ctx => layer1_top(5))
        });
        assert_eq!(result, 117);
        assert!(outer_buf.used() > 0);
        assert_eq!(inner_buf.used(), 0);

        // 2. Order-independent bundle layout `(&clock_a, &cx, outer_alloc)` works with the exact
        //    same `using_fn!` definitions without touching a single call site.
        let reordered = crate::with_context!(ctx = (&clock_a, &cx, outer_alloc) => {
            crate::call_using!(ctx => layer1_top(5))
        });
        assert_eq!(reordered, 117);

        // 3. Nested lexical shadowing (`override`) switches both `Alloc` and `&VirtualClock` on
        //    the stack and restores the outer bundle cleanly when the inner scope exits.
        let (before, during, after) = crate::with_context!(ctx = (&cx, outer_alloc, &clock_a) => {
            let b = crate::call_using!(ctx => layer1_top(5));
            let d = crate::with_context!(ctx => override inner_alloc => {
                crate::with_context!(ctx => override &clock_b => {
                    crate::call_using!(ctx => layer1_top(5))
                })
            });
            let a = crate::call_using!(ctx => layer1_top(5));
            (b, d, a)
        });
        assert_eq!(before, 117);
        assert_eq!(during, 517);
        assert_eq!(after, 117);
        assert!(inner_buf.used() > 0);
    }

    #[test]
    fn extend_context_non_copy_ref_and_mutable_projection() {
        let cx = TaskCx { request_id: 3 };
        let buf = Inline::<128>::new();
        let erased = Erased::new(&buf);
        let alloc = erased.handle();
        let clock = VirtualClock { now_ms: 40 };

        // Start with a 2-slot bundle and lexically extend it with `&clock` into a 3-slot bundle.
        let sum = crate::with_context!(ctx = (&cx, alloc) => {
            crate::with_context!(ctx => add &clock => {
                crate::call_using!(ctx => layer1_top(2))
            })
        });
        // (2 * 2) + 3 + 40 = 47
        assert_eq!(sum, 47);

        // Non-Copy `Config` borrowed by `ref` without requiring `Copy` or heap allocation.
        let scaled_val = crate::with_context!(ctx = (Config { scale: 6 }) => {
            crate::call_using!(ctx => scaled(7))
        });
        assert_eq!(scaled_val, 42);

        // Mutable context projection through `HasContextMut` & `CxBundle::split_mut`.
        let mut bundle = CxBundle::pair(&cx, Metrics { calls: 0 });
        assert_eq!(bundle.get::<&TaskCx, _>().request_id, 3);
        bundle.get_mut::<Metrics, _>().calls += 1;
        let (c_ref, m_ref, _, _) = bundle.split_mut();
        assert_eq!(c_ref.request_id, 3);
        m_ref.calls += 4;
        assert_eq!(HasContext::<Metrics, _>::get_context(&bundle).calls, 5);
        HasContextMut::<Metrics, _>::get_context_mut(&mut bundle).calls += 2;
        assert_eq!(bundle.second.calls, 7);
    }
}
