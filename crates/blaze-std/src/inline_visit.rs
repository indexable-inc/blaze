//! Zero-cost, `#![forbid(unsafe_code)]`, `#![no_std]` Guaranteed-Inlined Visitor Control Flow
//! (`bstd::inline_visit`) and Compile-Time Purity Marker Trait ([`PureWitness`]).
//!
//! # Two-Tier Design
//! 1. **Compiler-native `inline fn` non-local closures & `#[blaze::pure]`**
//!    (`blaze_ty::inline_closure`, `blaze_typeck::rules::pure_inline`): guaranteed inlining of
//!    closure parameters with direct-branch `return`/`break`/`continue`/`?` and compiler-minted
//!    `PureProof` witnesses for LIR LICM/CSE and incremental test skipping.
//! 2. **Portable zero-cost Rust surface (this module)**: works today under both Blaze and `rustc`
//!    with **zero `unsafe`**, **zero heap allocation**, **zero `ControlFlow` boxing**, and
//!    **zero indirect calls**:
//!    - [`crate::inline_visit!`]: expands visitor loops directly into the caller's stack frame so
//!      `break`, `break val`, `continue`, `return expr`, and `expr?` all compile to direct local
//!      jumps.
//!    - [`VisitControl`]: zero-allocation `Continue` | `Break(T)` outcome for generic non-macro
//!      visitors such as [`visit_slice`].
//!    - [`PureWitness`] & [`PureToken`]: zero-sized (`0` bytes) compile-time purity marker trait
//!      and token wrapper attesting referential transparency at API boundaries.

#![forbid(unsafe_code)]

use core::fmt;
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::ops::ControlFlow;

/// Zero-cost visitor control-flow outcome for generic non-macro visitors (`#![no_std]`).
///
/// For direct `break`, `continue`, `return`, and `?` inside visitor bodies with zero enum wrapping
/// or closure indirection, prefer [`crate::inline_visit!`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VisitControl<T = ()> {
    /// Continue visiting subsequent elements.
    Continue,
    /// Stop visiting immediately and yield `T` to the caller.
    Break(T),
}

impl<T> VisitControl<T> {
    /// Returns `true` iff this outcome is [`VisitControl::Continue`].
    #[inline(always)]
    pub const fn is_continue(&self) -> bool {
        matches!(self, VisitControl::Continue)
    }

    /// Returns `true` iff this outcome is [`VisitControl::Break`].
    #[inline(always)]
    pub const fn is_break(&self) -> bool {
        matches!(self, VisitControl::Break(_))
    }

    /// Extracts the break payload, returning `None` for [`VisitControl::Continue`].
    #[inline(always)]
    pub fn break_value(self) -> Option<T> {
        match self {
            VisitControl::Continue => None,
            VisitControl::Break(value) => Some(value),
        }
    }

    /// Returns the break payload, or `default` when [`VisitControl::Continue`].
    #[inline(always)]
    pub fn break_or(self, default: T) -> T {
        match self {
            VisitControl::Continue => default,
            VisitControl::Break(value) => value,
        }
    }

    /// Returns the break payload, or computes a fallback lazily on [`VisitControl::Continue`].
    #[inline(always)]
    pub fn break_or_else(self, f: impl FnOnce() -> T) -> T {
        match self {
            VisitControl::Continue => f(),
            VisitControl::Break(value) => value,
        }
    }

    /// Transforms the break payload without touching [`VisitControl::Continue`].
    #[inline(always)]
    pub fn map_break<U>(self, f: impl FnOnce(T) -> U) -> VisitControl<U> {
        match self {
            VisitControl::Continue => VisitControl::Continue,
            VisitControl::Break(value) => VisitControl::Break(f(value)),
        }
    }

    /// Lifts `Some(value)` to [`VisitControl::Break`] and `None` to [`VisitControl::Continue`].
    #[inline(always)]
    pub fn from_option_break(opt: Option<T>) -> Self {
        match opt {
            Some(value) => VisitControl::Break(value),
            None => VisitControl::Continue,
        }
    }

    /// Converts into [`core::ops::ControlFlow`].
    #[inline(always)]
    pub fn into_control_flow(self) -> ControlFlow<T, ()> {
        match self {
            VisitControl::Continue => ControlFlow::Continue(()),
            VisitControl::Break(value) => ControlFlow::Break(value),
        }
    }

    /// Converts from [`core::ops::ControlFlow`].
    #[inline(always)]
    pub fn from_control_flow(cf: ControlFlow<T, ()>) -> Self {
        match cf {
            ControlFlow::Continue(()) => VisitControl::Continue,
            ControlFlow::Break(value) => VisitControl::Break(value),
        }
    }
}

impl<T> From<ControlFlow<T, ()>> for VisitControl<T> {
    #[inline(always)]
    fn from(cf: ControlFlow<T, ()>) -> Self {
        Self::from_control_flow(cf)
    }
}

impl<T> From<VisitControl<T>> for ControlFlow<T, ()> {
    #[inline(always)]
    fn from(vc: VisitControl<T>) -> Self {
        vc.into_control_flow()
    }
}

/// Visits every element of `items` in order, short-circuiting immediately on
/// [`VisitControl::Break`] with zero allocation and guaranteed inline monomorphization.
#[inline(always)]
pub fn visit_slice<T, B>(
    items: &[T],
    mut visitor: impl FnMut(&T) -> VisitControl<B>,
) -> VisitControl<B> {
    for item in items {
        if let VisitControl::Break(found) = visitor(item) {
            return VisitControl::Break(found);
        }
    }
    VisitControl::Continue
}

/// Zero-cost guaranteed-inlined visitor loop macro supporting direct `break`, `break value`,
/// `continue`, non-local `return`, and `?` error propagation with zero `ControlFlow` boxing and
/// zero indirect closure calls.
///
/// # Forms
/// - `inline_visit!(for pat in iter => { ... })` — returns `()` on exhaustion (`break`,
///   `continue`, `return`, `?` all target the enclosing scope directly).
/// - `inline_visit!(for pat in iter => { ... } else default)` — supports `break val` returning
///   `val`, or evaluates `default` when `iter` exhausts.
/// - `inline_visit!('lbl: for pat in iter => { ... })` / `... else default` — labeled loop for
///   nested `break 'lbl` / `continue 'lbl`.
/// - `inline_visit!(for pat in iter, where cond => { ... })` / `... else default` — inline filter
///   guard without an intermediate iterator adaptor.
/// - `inline_visit!(iter, |pat| { ... })` / `... else default` — closure-like syntax expanded
///   inline with zero closure call overhead.
#[macro_export]
macro_rules! inline_visit {
    ($label:lifetime : for $pat:pat in $iter:expr => $body:block else $default:expr) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        $label: loop {
            let ::core::option::Option::Some($pat) =
                ::core::iter::Iterator::next(&mut __blaze_inline_iter)
            else {
                break $label $default;
            };
            $body
        }
    }};
    (for $pat:pat in $iter:expr => $body:block else $default:expr) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        loop {
            let ::core::option::Option::Some($pat) =
                ::core::iter::Iterator::next(&mut __blaze_inline_iter)
            else {
                break $default;
            };
            $body
        }
    }};
    ($label:lifetime : for $pat:pat in $iter:expr, where $guard:expr => $body:block else $default:expr) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        $label: loop {
            let ::core::option::Option::Some($pat) =
                ::core::iter::Iterator::next(&mut __blaze_inline_iter)
            else {
                break $label $default;
            };
            if $guard {
                $body
            }
        }
    }};
    (for $pat:pat in $iter:expr, where $guard:expr => $body:block else $default:expr) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        loop {
            let ::core::option::Option::Some($pat) =
                ::core::iter::Iterator::next(&mut __blaze_inline_iter)
            else {
                break $default;
            };
            if $guard {
                $body
            }
        }
    }};
    ($label:lifetime : for $pat:pat in $iter:expr => $body:block) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        $label: while let ::core::option::Option::Some($pat) =
            ::core::iter::Iterator::next(&mut __blaze_inline_iter)
        {
            $body
        }
    }};
    (for $pat:pat in $iter:expr => $body:block) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        while let ::core::option::Option::Some($pat) =
            ::core::iter::Iterator::next(&mut __blaze_inline_iter)
        {
            $body
        }
    }};
    ($label:lifetime : for $pat:pat in $iter:expr, where $guard:expr => $body:block) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        $label: while let ::core::option::Option::Some($pat) =
            ::core::iter::Iterator::next(&mut __blaze_inline_iter)
        {
            if $guard {
                $body
            }
        }
    }};
    (for $pat:pat in $iter:expr, where $guard:expr => $body:block) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        while let ::core::option::Option::Some($pat) =
            ::core::iter::Iterator::next(&mut __blaze_inline_iter)
        {
            if $guard {
                $body
            }
        }
    }};
    ($iter:expr, |$pat:pat_param| $body:block else $default:expr) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        loop {
            let ::core::option::Option::Some($pat) =
                ::core::iter::Iterator::next(&mut __blaze_inline_iter)
            else {
                break $default;
            };
            $body
        }
    }};
    ($iter:expr, |$pat:pat_param| $body:block) => {{
        let mut __blaze_inline_iter = ::core::iter::IntoIterator::into_iter($iter);
        while let ::core::option::Option::Some($pat) =
            ::core::iter::Iterator::next(&mut __blaze_inline_iter)
        {
            $body
        }
    }};
}

/// Zero-sized compile-time purity marker trait (`#[blaze::pure]` counterpart in `bstd`).
///
/// Implementors are zero-sized (`size_of::<Self>() == 0`), `Copy + Send + Sync + 'static` witness
/// tokens attesting that an associated computation is pure (`EffectSet::PURE`, zero mutable
/// statics, zero capabilities, zero inline asm). APIs such as deterministic caches, memoization
/// points, and incremental test harnesses can require `W: PureWitness` at zero runtime cost.
pub trait PureWitness: Copy + Send + Sync + 'static {
    /// Compile-time attestation that this witness represents `EffectSet::PURE`.
    const IS_PURE: bool = true;

    /// Canonical name of the attested pure computation.
    const NAME: &'static str;

    /// Compile-time assertion that the witness carries zero runtime bytes.
    const ZERO_SIZED: () = assert!(core::mem::size_of::<Self>() == 0);

    /// Constructs the zero-sized witness token.
    fn witness() -> Self;
}

/// Canonical zero-sized (`0` bytes) purity witness carrier for any marker type `Tag`.
///
/// Uses `PhantomData<fn() -> Tag>` so `PureToken<Tag>` is unconditionally `Copy`, `Send`, `Sync`,
/// `Eq`, `Hash`, and `Debug` regardless of `Tag`'s own auto-traits.
#[repr(transparent)]
pub struct PureToken<Tag>(PhantomData<fn() -> Tag>);

impl<Tag> PureToken<Tag> {
    /// Creates the zero-sized token at compile time.
    #[inline(always)]
    pub const fn new() -> Self {
        Self(PhantomData)
    }
}

impl<Tag> Default for PureToken<Tag> {
    #[inline(always)]
    fn default() -> Self {
        Self::new()
    }
}

impl<Tag> Clone for PureToken<Tag> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<Tag> Copy for PureToken<Tag> {}

impl<Tag> PartialEq for PureToken<Tag> {
    #[inline(always)]
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<Tag> Eq for PureToken<Tag> {}

impl<Tag> Hash for PureToken<Tag> {
    #[inline(always)]
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl<Tag> fmt::Debug for PureToken<Tag> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("PureToken")
    }
}

/// Executes `f` inline under a zero-sized [`PureWitness`] attestation, asserting at compile time
/// that `W` occupies zero bytes.
#[inline(always)]
pub fn run_pure<W: PureWitness, R>(_witness: W, f: impl FnOnce() -> R) -> R {
    const { assert!(core::mem::size_of::<W>() == 0) };
    f()
}

/// Visits `items` under a zero-sized [`PureWitness`] attestation with zero allocation.
#[inline(always)]
pub fn visit_pure<W: PureWitness, T, B>(
    _witness: W,
    items: &[T],
    visitor: impl FnMut(&T) -> VisitControl<B>,
) -> VisitControl<B> {
    const { assert!(core::mem::size_of::<W>() == 0) };
    visit_slice(items, visitor)
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;
    use core::ops::ControlFlow;

    use crate::inline_visit::{
        PureToken, PureWitness, VisitControl, run_pure, visit_pure, visit_slice,
    };

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct PureSumWitness;

    impl PureWitness for PureSumWitness {
        const NAME: &'static str = "pure_sum";

        fn witness() -> Self {
            Self
        }
    }

    fn parse_positive(x: i32) -> Result<u32, &'static str> {
        if x < 0 {
            Err("negative")
        } else {
            Ok(x.unsigned_abs())
        }
    }

    fn find_first_over_threshold(items: &[i32], limit: u32) -> Result<Option<u32>, &'static str> {
        let mut running = 0u32;
        crate::inline_visit!(for &x in items => {
            let v = parse_positive(x)?;
            if v == 0 {
                continue;
            }
            running = running.saturating_add(v);
            if running > limit {
                return Ok(Some(running));
            }
        });
        Ok(None)
    }

    #[test]
    fn inline_visit_supports_return_try_continue_and_break_value() {
        // Early non-local `return` exits the enclosing function directly.
        assert_eq!(find_first_over_threshold(&[2, 0, 5, 10], 6), Ok(Some(7)));
        // Early `?` propagates error directly out of the enclosing function.
        assert_eq!(find_first_over_threshold(&[2, -3, 10], 6), Err("negative"));
        // Exhaustion returns cleanly.
        assert_eq!(find_first_over_threshold(&[1, 2, 0, 1], 10), Ok(None));

        // `break value` + `else default` with `where` filter and zero `ControlFlow` boxing.
        let found = crate::inline_visit!(for &n in &[1u32, 3, 4, 8, 12], where (n & 1) == 0 => {
            if n > 5 {
                break Some(n);
            }
        } else None);
        assert_eq!(found, Some(8));

        let missed = crate::inline_visit!(for &n in &[1u32, 3, 5], where (n & 1) == 0 => {
            break Some(n);
        } else None);
        assert_eq!(missed, None);

        // Closure-style form and labeled outer-loop break.
        let matrix: [[u32; 3]; 2] = [[1, 2, 3], [4, 9, 6]];
        let hit = crate::inline_visit!('rows: for row in &matrix => {
            crate::inline_visit!(row, |&cell| {
                if cell == 9 {
                    break 'rows Some(cell);
                }
            });
        } else None);
        assert_eq!(hit, Some(9));
    }

    #[test]
    fn visit_control_and_visit_slice_are_zero_alloc_and_lossless() {
        let res = visit_slice(&[10u32, 20, 30, 40], |&x| {
            if x >= 25 { VisitControl::Break(x) } else { VisitControl::Continue }
        });
        assert!(res.is_break());
        assert!(!res.is_continue());
        assert_eq!(res.break_value(), Some(30));
        assert_eq!(res.map_break(|v| v + 1), VisitControl::Break(31));
        assert_eq!(VisitControl::<u32>::Continue.break_or(99), 99);
        assert_eq!(VisitControl::<u32>::Continue.break_or_else(|| 77), 77);
        assert_eq!(VisitControl::from_option_break(Some(5u32)), VisitControl::Break(5));
        assert_eq!(VisitControl::from_option_break(None::<u32>), VisitControl::Continue);

        let cf: ControlFlow<u32, ()> = VisitControl::Break(42u32).into();
        assert_eq!(cf, ControlFlow::Break(42));
        let back: VisitControl<u32> = cf.into();
        assert_eq!(back, VisitControl::Break(42));
    }

    #[test]
    fn pure_witness_and_token_are_zero_sized() {
        assert_eq!(size_of::<PureSumWitness>(), 0);
        assert_eq!(size_of::<PureToken<PureSumWitness>>(), 0);
        assert!(PureSumWitness::IS_PURE);
        assert_eq!(PureSumWitness::NAME, "pure_sum");

        let tok: PureToken<PureSumWitness> = PureToken::new();
        assert_eq!(tok, PureToken::default());

        let w = PureSumWitness::witness();
        let total = run_pure(w, || 19u32 + 23u32);
        assert_eq!(total, 42);

        let found = visit_pure(w, &[2u32, 4, 6, 8], |&x| {
            if x == 6 { VisitControl::Break(x) } else { VisitControl::Continue }
        });
        assert_eq!(found, VisitControl::Break(6));
    }
}
