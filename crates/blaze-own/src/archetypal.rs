//! ECS / Flecs-style archetypal enum storage: each variant of an enum lives in its own dense,
//! tightly typed [`Vec`](crate::cap::Vec) column addressed by a 4-byte [`ArchetypeHandle`].
//!
//! In a standard Rust `Vec<E>`, every element pays for the largest variant's size and alignment,
//! and sweeping one variant branches on every element's tag. Archetypal storage splits `E` by
//! discriminant:
//!
//! - A 4-byte payload variant lives in `cap::Vec<u32>` — never paying a single byte of padding for a
//!   64-byte sibling variant.
//! - A unit variant stores only a `u32` instance counter — zero bytes per element!
//! - Sweeping all instances of one variant is a branch-free contiguous slice loop
//!   (`store.lit_slice()` / `store.lit_slice_mut()`).
//! - Any heterogeneous reference is a compact 4-byte [`ArchetypeHandle`] packing `(tag: u8, row: u24)`.
//!
//! # Example
//!
//! ```
//! use blaze_own::{ArchetypeHandle, Erased, Inline, archetypal};
//!
//! archetypal! {
//!     pub enum ExprStore, #[derive(Debug, PartialEq, Eq)] ExprRef {
//!         unit {
//!             Empty => push_empty / get_empty / empty_count,
//!         }
//!         tuple {
//!             Lit(u64) => push_lit / get_lit / lit_slice / lit_slice_mut,
//!         }
//!         struct {
//!             #[derive(Clone, Copy, Debug, PartialEq, Eq)]
//!             Call { callee: u32, args: u32 } => push_call / get_call / call_slice / call_slice_mut,
//!         }
//!     }
//! }
//!
//! let arena = Inline::<1024>::new();
//! let erased = Erased::new(&arena);
//! let mut store = ExprStore::new();
//! with alloc = erased.handle() {
//!     let h_empty: ArchetypeHandle = store.push_empty();
//!     let h_lit = store.push_lit(42);
//!     let h_call = store.push_call(7, 3);
//!
//!     assert_eq!(store.len(), 3);
//!     assert_eq!(store.get_lit(h_lit), Some(&42));
//!     assert_eq!(store.get_lit(h_call), None);
//!     assert_eq!(store.get(h_empty), Some(ExprRef::Empty));
//!     assert_eq!(store.get(h_call), Some(ExprRef::Call(&Call { callee: 7, args: 3 })));
//!     assert_eq!(store.lit_slice(), &[42]);
//!     store.free();
//! }
//! ```
//!
//! Unit-only views can outlive the store.
//!
//! ```
//! use blaze_own::{Erased, Inline, archetypal};
//!
//! archetypal! {
//!     pub enum FlagStore, FlagRef {
//!         unit { On => push_on / get_on }
//!     }
//! }
//!
//! let arena = Inline::<64>::new();
//! let erased = Erased::new(&arena);
//! let mut store = FlagStore::new();
//! let on = with alloc = erased.handle() { store.push_on() };
//! let view: Option<FlagRef> = store.get(on);
//! store.drop_in_bump();
//! assert!(matches!(view, Some(FlagRef::On)));
//! ```

use core::{fmt, mem::size_of};

/// Maximum row index representable inside an [`ArchetypeHandle`] (`(1 << 24) - 1 = 16,777,215`).
pub const MAX_ROWS_PER_VARIANT: u32 = (1 << 24) - 1;

/// Maximum number of variants addressable by an [`ArchetypeHandle`] (all 256 byte values).
pub const MAX_VARIANTS: usize = 256;

/// Compact 4-byte handle addressing one element in an archetypal store.
///
/// Bit layout:
/// - Bits `31..24`: `tag: u8` (variant / archetype discriminant, up to 256 variants).
/// - Bits `23..0`: `row: u24` (dense row index within that variant's column, `0..=16_777_215`).
///
/// Ordering handles by `Ord` groups them by `tag` first and then ascending `row`, matching
/// cache-friendly archetype-by-archetype sweeps.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArchetypeHandle(u32);

const _: () = assert!(size_of::<ArchetypeHandle>() == 4);

impl ArchetypeHandle {
    /// Packs `(tag, row)` into a 4-byte handle, returning `None` if `row > MAX_ROWS_PER_VARIANT`.
    #[inline]
    pub const fn new(tag: u8, row: u32) -> Option<Self> {
        if row > MAX_ROWS_PER_VARIANT {
            return None;
        }
        Some(Self((crate::blaze_int::Cast::<u8, u32>::widen(tag) << 24) | row))
    }

    /// Returns the 8-bit variant discriminant.
    #[inline]
    pub const fn tag(self) -> u8 {
        let [tag, ..] = self.0.to_be_bytes();
        tag
    }

    /// Returns the 24-bit dense row index within the variant's column.
    #[inline]
    pub const fn row(self) -> u32 {
        self.0 & MAX_ROWS_PER_VARIANT
    }

    /// Returns the raw packed `u32` representation.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Reconstructs a handle from its raw packed `u32` representation.
    #[inline]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }
}

impl fmt::Debug for ArchetypeHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ArchetypeHandle")
            .field("tag", &self.tag())
            .field("row", &self.row())
            .finish()
    }
}

/// Computes a variant's `u8` discriminant at compile time by locating `target` in `names`.
#[doc(hidden)]
#[inline]
pub const fn __tag_index(names: &[&str], target: &str) -> u8 {
    assert!(names.len() <= MAX_VARIANTS, "archetypal! supports at most 256 variants");
    // A successful lookup is strictly below MAX_VARIANTS, including tag 255.
    crate::blaze_int::Cast::<usize, u8>::narrow_or_stop(crate::soa::index_of(names, target))
}

/// Builds an [`ArchetypeHandle`] for `row` or panics on 24-bit row overflow before mutating storage.
#[doc(hidden)]
#[inline]
#[track_caller]
pub fn __make_handle(tag: u8, row: usize, variant: &'static str) -> ArchetypeHandle {
    let Ok(row_u32) = u32::try_from(row) else {
        __overflow_variant(variant, row);
    };
    match ArchetypeHandle::new(tag, row_u32) {
        Some(handle) => handle,
        None => __overflow_variant(variant, row),
    }
}

#[cold]
#[inline(never)]
#[track_caller]
fn __overflow_variant(variant: &'static str, row: usize) -> ! {
    panic!(
        "blaze_own::archetypal: variant `{variant}` row {row} exceeds MAX_ROWS_PER_VARIANT ({MAX_ROWS_PER_VARIANT})"
    )
}

/// Defines an archetypal enum store with one dense [`Vec`](crate::cap::Vec) column per payload variant
/// and a zero-byte-per-element `u32` counter per unit variant.
///
/// Mirrors [`soa!`](crate::soa!): `macro_rules!` cannot synthesize snake_case method names from
/// variant names, so each variant lists its accessor names after `=>`, grouped into optional
/// `unit { .. }`, `tuple { .. }`, and `struct { .. }` sections:
///
/// - `unit { Empty => push_empty / get_empty / empty_count, }` (or omit `/ empty_count`)
/// - `tuple { Lit(u64) => push_lit / get_lit / lit_slice / lit_slice_mut, }`
/// - `struct { Call { callee: u32, args: u32 } => push_call / get_call / call_slice / call_slice_mut, }`
///
/// Generates:
/// - A payload struct `$vis struct $Variant { $($vis $field: $fty),* }` for each struct variant.
/// - A typed reference view enum `$vis enum $Ref<'a>` (`#[derive(Clone, Copy)]` plus any attributes
///   placed before `$Ref`). Unit-only views have no lifetime because they borrow no payload.
/// - The store `$vis struct $Store` with allocation-free `const fn new()`, `len()`,
///   `is_empty()`, `clear()`, `get(&self, h: ArchetypeHandle) -> Option<$Ref<'_>>`, and the
///   per-variant push, get, and slice accessors.
///
/// Supply the same live allocator for all pushes and for `free()` or `DropWith<Alloc<'_>>`.
/// For bump storage, `drop_in_bump()` runs payload destructors before bulk reclamation.
/// As with [`cap::Vec`](crate::cap::Vec), payloads must support ordinary drop.
#[macro_export]
macro_rules! archetypal {
    // Only payload variants borrow from the store. Keep a unit-only view exhaustive.
    (
        $(#[$store_meta:meta])*
        $vis:vis enum $Store:ident, $(#[$ref_meta:meta])* $Ref:ident {
            unit $units:tt
            $(tuple { $(,)? })?
            $(struct { $(,)? })?
        }
    ) => {
        $crate::archetypal! {
            @emit 'static [] [] []
            $(#[$store_meta])*
            $vis enum $Store, $(#[$ref_meta])* $Ref { unit $units }
        }
    };
    ( $(#[$store_meta:meta])* $vis:vis enum $($body:tt)* ) => {
        $crate::archetypal! {
            @emit 'a [<'a>] [<'static>] [<'_>]
            $(#[$store_meta])*
            $vis enum $($body)*
        }
    };
    (
        @emit $lt:lifetime [$($decl:tt)*] [$($static_args:tt)*] [$($borrow:tt)*]
        $(#[$store_meta:meta])*
        $vis:vis enum $Store:ident, $(#[$ref_meta:meta])* $Ref:ident {
            $(
                unit {
                    $(
                        $(#[$umeta:meta])*
                        $UVariant:ident => $upush:ident / $uget:ident $(/ $ucount:ident)?
                    ),* $(,)?
                }
            )?
            $(
                tuple {
                    $(
                        $(#[$tmeta:meta])*
                        $TVariant:ident ( $tty:ty ) => $tpush:ident / $tget:ident / $tslice:ident / $tslice_mut:ident
                    ),* $(,)?
                }
            )?
            $(
                struct {
                    $(
                        $(#[$smeta:meta])*
                        $SVariant:ident { $($sfield:ident : $sfty:ty),* $(,)? } => $spush:ident / $sget:ident / $sslice:ident / $sslice_mut:ident
                    ),* $(,)?
                }
            )?
        }
    ) => {
        $($(
            $(#[$smeta])*
            $vis struct $SVariant {
                $( pub $sfield: $sfty, )*
            }
        )*)?

        #[doc = concat!("Borrowed reference view of one element in `", stringify!($Store), "`.")]
        #[derive(Clone, Copy)]
        $(#[$ref_meta])*
        $vis enum $Ref $($decl)* {
            $($(
                $(#[$umeta])*
                $UVariant,
            )*)?
            $($(
                $(#[$tmeta])*
                $TVariant(&$lt $tty),
            )*)?
            $($(
                $SVariant(&$lt $SVariant),
            )*)?
        }

        impl $Ref $($static_args)* {
            #[doc(hidden)]
            #[inline(always)]
            const fn __blaze_archetypal_tag(name: &'static str) -> u8 {
                $crate::archetypal::__tag_index(
                    &[
                        $($(stringify!($UVariant),)*)?
                        $($(stringify!($TVariant),)*)?
                        $($(stringify!($SVariant),)*)?
                    ],
                    name,
                )
            }
        }

        $(#[$store_meta])*
        #[blaze::linear]
        $vis struct $Store {
            $($( $uget: u32, )*)?
            $($( $tslice: $crate::cap::Vec<$tty>, )*)?
            $($( $sslice: $crate::cap::Vec<$SVariant>, )*)?
        }

        impl<'a> $crate::DropWith<$crate::Alloc<'a>> for $Store {
            #[inline]
            #[blaze::consumes]
            fn drop_with(self, cx: $crate::Alloc<'a>) {
                with alloc = cx { self.free() }
            }
        }

        impl $Store {
            #[inline]
            $vis const fn new() -> Self {
                Self {
                    $($( $uget: 0, )*)?
                    $($( $tslice: $crate::cap::Vec::new(), )*)?
                    $($( $sslice: $crate::cap::Vec::new(), )*)?
                }
            }

            #[inline]
            #[blaze::consumes]
            $vis fn free(self) using alloc: $crate::Alloc<'_> {
                let _ = alloc;
                let Self { $($( $uget: _, )*)? $($( $tslice, )*)? $($( $sslice, )*)? } = self;
                // Arm every column before running any payload destructor, including on unwind.
                let _columns = (
                    $($( $crate::LinearGuard::new($tslice, |v| $crate::DropWith::drop_with(v, alloc)), )*)?
                    $($( $crate::LinearGuard::new($sslice, |v| $crate::DropWith::drop_with(v, alloc)), )*)?
                );
            }

            #[inline]
            #[blaze::consumes]
            $vis fn drop_in_bump(self) {
                let Self { $($( $uget: _, )*)? $($( $tslice, )*)? $($( $sslice, )*)? } = self;
                let _columns = (
                    $($( $crate::LinearGuard::new($tslice, |v| v.drop_in_bump()), )*)?
                    $($( $crate::LinearGuard::new($sslice, |v| v.drop_in_bump()), )*)?
                );
            }

            #[inline]
            fn __blaze_archetypal_handle(
                &self,
                tag: u8,
                row: usize,
                variant: &'static str,
            ) -> $crate::archetypal::ArchetypeHandle {
                let handle = $crate::archetypal::__make_handle(tag, row, variant);
                // Only filling the last slot of all 256 variants reaches 2^32 rows.
                // Reject that insertion before mutation so len() stays representable.
                if ::core::cfg!(target_pointer_width = "32")
                    && handle.row() == $crate::archetypal::MAX_ROWS_PER_VARIANT
                    && self.len() == usize::MAX
                {
                    ::core::panic!("archetypal length overflow");
                }
                handle
            }

            #[inline]
            $vis fn len(&self) -> usize {
                0usize
                    $($( .saturating_add($crate::blaze_int::Cast::<u32, usize>::widen(self.$uget)) )*)?
                    $($( .saturating_add(self.$tslice.len()) )*)?
                    $($( .saturating_add(self.$sslice.len()) )*)?
            }

            #[inline]
            $vis fn is_empty(&self) -> bool {
                self.len() == 0
            }

            #[inline]
            $vis fn clear(&mut self) {
                $($( self.$uget = 0; )*)?
                $($( self.$tslice.clear(); )*)?
                $($( self.$sslice.clear(); )*)?
            }

            #[inline]
            $vis fn get(&self, h: $crate::archetypal::ArchetypeHandle) -> Option<$Ref $($borrow)*> {
                $($(
                    if h.tag() == const { $Ref::__blaze_archetypal_tag(stringify!($UVariant)) } {
                        return (h.row() < self.$uget).then_some($Ref::$UVariant);
                    }
                )*)?
                $($(
                    if h.tag() == const { $Ref::__blaze_archetypal_tag(stringify!($TVariant)) } {
                        return self.$tslice.get($crate::blaze_int::Cast::<u32, usize>::widen(h.row())).map($Ref::$TVariant);
                    }
                )*)?
                $($(
                    if h.tag() == const { $Ref::__blaze_archetypal_tag(stringify!($SVariant)) } {
                        return self.$sslice.get($crate::blaze_int::Cast::<u32, usize>::widen(h.row())).map($Ref::$SVariant);
                    }
                )*)?
                None
            }

            $($(
                #[inline]
                $vis fn $upush(&mut self) -> $crate::archetypal::ArchetypeHandle using alloc: $crate::Alloc<'_> {
                    let _ = alloc;
                    let row = $crate::blaze_int::Cast::<u32, usize>::widen(self.$uget);
                    let handle = self.__blaze_archetypal_handle(
                        const { $Ref::__blaze_archetypal_tag(stringify!($UVariant)) },
                        row,
                        stringify!($UVariant),
                    );
                    self.$uget += 1;
                    handle
                }

                #[inline]
                $vis fn $uget(&self, h: $crate::archetypal::ArchetypeHandle) -> Option<()> {
                    if h.tag() != const { $Ref::__blaze_archetypal_tag(stringify!($UVariant)) } {
                        return None;
                    }
                    (h.row() < self.$uget).then_some(())
                }

                $(
                    #[inline]
                    $vis fn $ucount(&self) -> u32 {
                        self.$uget
                    }
                )?
            )*)?

            $($(
                #[inline]
                $vis fn $tpush(&mut self, value: $tty) -> $crate::archetypal::ArchetypeHandle
                using alloc: $crate::Alloc<'_>
                {
                    let row = self.$tslice.len();
                    let handle = self.__blaze_archetypal_handle(
                        const { $Ref::__blaze_archetypal_tag(stringify!($TVariant)) },
                        row,
                        stringify!($TVariant),
                    );
                    self.$tslice.push(value);
                    handle
                }

                #[inline]
                $vis fn $tget(&self, h: $crate::archetypal::ArchetypeHandle) -> Option<&$tty> {
                    if h.tag() != const { $Ref::__blaze_archetypal_tag(stringify!($TVariant)) } {
                        return None;
                    }
                    self.$tslice.get($crate::blaze_int::Cast::<u32, usize>::widen(h.row()))
                }

                #[inline]
                $vis fn $tslice(&self) -> &[$tty] {
                    self.$tslice.as_slice()
                }

                #[inline]
                $vis fn $tslice_mut(&mut self) -> &mut [$tty] {
                    self.$tslice.as_mut_slice()
                }
            )*)?

            $($(
                #[inline]
                $vis fn $spush(&mut self, $( $sfield: $sfty ),*) -> $crate::archetypal::ArchetypeHandle
                using alloc: $crate::Alloc<'_>
                {
                    let row = self.$sslice.len();
                    let handle = self.__blaze_archetypal_handle(
                        const { $Ref::__blaze_archetypal_tag(stringify!($SVariant)) },
                        row,
                        stringify!($SVariant),
                    );
                    self.$sslice.push($SVariant { $( $sfield ),* });
                    handle
                }

                #[inline]
                $vis fn $sget(&self, h: $crate::archetypal::ArchetypeHandle) -> Option<&$SVariant> {
                    if h.tag() != const { $Ref::__blaze_archetypal_tag(stringify!($SVariant)) } {
                        return None;
                    }
                    self.$sslice.get($crate::blaze_int::Cast::<u32, usize>::widen(h.row()))
                }

                #[inline]
                $vis fn $sslice(&self) -> &[$SVariant] {
                    self.$sslice.as_slice()
                }

                #[inline]
                $vis fn $sslice_mut(&mut self) -> &mut [$SVariant] {
                    self.$sslice.as_mut_slice()
                }
            )*)?
        }
    };
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use super::*;
    use crate::{Alloc, DropWith, Erased, Inline, cap::Vec, testing};

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct BigPayload {
        bytes: [u8; 64],
    }

    // The crate-root tool attribute prevents local recursion via `$crate::archetypal!`.
    // Test both expansions directly here and the public matchers in the doctests.
    archetypal! {
        @emit 'a [<'a>] [<'static>] [<'_>]
        enum NodeStore, #[derive(Debug, PartialEq, Eq)] NodeRef {
            unit {
                Empty => push_empty / get_empty / empty_count,
            }
            tuple {
                Small(u32) => push_small / get_small / small_slice / small_slice_mut,
                Large(BigPayload) => push_large / get_large / large_slice / large_slice_mut,
            }
            struct {
                #[derive(Clone, Copy, Debug, PartialEq, Eq)]
                Call { callee: u32, args: u32 } => push_call / get_call / call_slice / call_slice_mut,
            }
        }
    }

    #[test]
    fn archetype_handle_size_round_trip_and_overflow() {
        assert_eq!(size_of::<ArchetypeHandle>(), 4);
        assert_eq!(MAX_ROWS_PER_VARIANT, (1 << 24) - 1);

        // Min and max valid bounds across tags.
        for &tag in &[0u8, 1, 127, 255] {
            for &row in &[0u32, 1, 42, MAX_ROWS_PER_VARIANT] {
                let h = ArchetypeHandle::new(tag, row).expect("in-range handle");
                assert_eq!(h.tag(), tag);
                assert_eq!(h.row(), row);
                assert_eq!(ArchetypeHandle::from_raw(h.raw()), h);
            }
            // Refuses any row past 2^24 - 1.
            assert_eq!(ArchetypeHandle::new(tag, MAX_ROWS_PER_VARIANT + 1), None);
            assert_eq!(ArchetypeHandle::new(tag, u32::MAX), None);
        }
    }

    #[test]
    fn archetypal_mixed_unit_small_struct_and_large_variants() {
        let count = testing::Counting::new(testing::heap().alloc());
        let erased = Erased::new(&count);
        with alloc = erased.handle() {
            exercise_mixed_store();
        }
        count.assert_empty();
    }

    fn exercise_mixed_store() using alloc: Alloc<'_> {
        let mut store = NodeStore::new();
        assert!(store.is_empty());
        assert_eq!(store.len(), 0);

        let h_empty_0 = store.push_empty();
        let h_empty_1 = store.push_empty();
        let mut small_handles = Vec::new();
        for v in 0..100u32 {
            small_handles.push(store.push_small(v * 10));
        }
        let h_call = store.push_call(7, 3);
        let h_large = store.push_large(BigPayload { bytes: [0xAB; 64] });

        assert!(!store.is_empty());
        assert_eq!(store.len(), 104);
        assert_eq!(store.empty_count(), 2);

        // Dense per-variant slice layout: 4-byte Small column has zero bloat from 64-byte Large!
        assert_eq!(size_of::<BigPayload>(), 64);
        let smalls: &[u32] = store.small_slice();
        assert_eq!(smalls.len(), 100);
        assert_eq!(core::mem::size_of_val(smalls), 100 * 4);
        let sum: u32 = smalls.iter().copied().sum();
        assert_eq!(sum, (0..100u32).map(|v| v * 10).sum::<u32>());

        // Mutate via slice_mut without touching other variants.
        for x in store.small_slice_mut() {
            *x += 1;
        }
        assert_eq!(store.get_small(small_handles[5]), Some(&51));

        // Typed get() and per-variant get_<variant>() lookups.
        assert_eq!(store.get(h_empty_0), Some(NodeRef::Empty));
        assert_eq!(store.get(h_empty_1), Some(NodeRef::Empty));
        assert_eq!(store.get_empty(h_empty_0), Some(()));
        assert_eq!(store.get_empty(h_call), None);

        assert_eq!(store.get(small_handles[0]), Some(NodeRef::Small(&1)));
        assert_eq!(store.get_small(h_empty_0), None);
        assert_eq!(store.get_small(h_call), None);
        assert_eq!(store.get_small(h_large), None);

        assert_eq!(store.get_call(h_call), Some(&Call { callee: 7, args: 3 }));
        assert_eq!(store.get(h_call), Some(NodeRef::Call(&Call { callee: 7, args: 3 })));
        assert_eq!(store.get_call(small_handles[0]), None);
        assert_eq!(store.call_slice(), &[Call { callee: 7, args: 3 }]);

        assert_eq!(store.get_large(h_large), Some(&BigPayload { bytes: [0xAB; 64] }));
        assert_eq!(store.get(h_large), Some(NodeRef::Large(&BigPayload { bytes: [0xAB; 64] })));
        assert_eq!(store.get_large(h_call), None);
        assert_eq!(store.large_slice().len(), 1);
        store.large_slice_mut().fill(BigPayload { bytes: [0; 64] });
        store.call_slice_mut().fill(Call { callee: 9, args: 4 });
        assert_eq!(store.get_large(h_large), Some(&BigPayload { bytes: [0; 64] }));
        assert_eq!(store.get_call(h_call), Some(&Call { callee: 9, args: 4 }));

        // Out-of-bounds row on valid tag and unknown tag both return None.
        let oob_small = ArchetypeHandle::new(small_handles[0].tag(), 999).unwrap();
        assert_eq!(store.get_small(oob_small), None);
        assert_eq!(store.get(oob_small), None);

        let oob_empty = ArchetypeHandle::new(h_empty_0.tag(), 2).unwrap();
        assert_eq!(store.get_empty(oob_empty), None);
        assert_eq!(store.get(oob_empty), None);

        let unknown_tag = ArchetypeHandle::new(200, 0).unwrap();
        assert_eq!(store.get(unknown_tag), None);

        // Clear resets every column and unit counter.
        store.clear();
        assert!(store.is_empty());
        assert_eq!(store.len(), 0);
        assert_eq!(store.empty_count(), 0);
        assert_eq!(store.get(h_empty_0), None);
        assert_eq!(store.get(small_handles[0]), None);
        small_handles.free();
        store.free();
    }

    #[test]
    fn unit_only_view_outlives_the_store() {
        archetypal! {
            @emit 'static [] [] []
            enum FlagStore, #[derive(Debug, PartialEq, Eq)] FlagRef {
                unit {
                    Off => push_off / get_off,
                    On => push_on / get_on / on_count,
                }
            }
        }
        let count = testing::Counting::new(testing::heap().alloc());
        let erased = Erased::new(&count);
        let mut store = FlagStore::new();
        let (off, on) = with alloc = erased.handle() {
            (store.push_off(), store.push_on())
        };
        assert_eq!(store.len(), 2);
        assert_eq!(store.on_count(), 1);
        assert_eq!(store.get_off(off), Some(()));
        assert_eq!(store.get_on(off), None);
        let view: Option<FlagRef> = store.get(on);
        store.clear();
        assert!(store.is_empty());
        assert_eq!(store.get(on), None);
        store.drop_in_bump();
        assert_eq!(view, Some(FlagRef::On));
        count.assert_empty();
    }

    #[test]
    fn unit_variant_allocates_zero_bytes() {
        let count = testing::Counting::new(testing::heap().alloc());
        let erased = Erased::new(&count);
        let mut store = const { NodeStore::new() };
        with alloc = erased.handle() {
            for _ in 0..10_000 {
                let _ = store.push_empty();
            }
            assert_eq!(store.empty_count(), 10_000);
            assert_eq!(store.len(), 10_000);
            assert_eq!(count.live(), 0);
            store.free();
        }
        count.assert_empty();
    }

    #[test]
    fn contextual_drop_releases_all_columns() {
        let count = testing::Counting::new(testing::heap().alloc());
        let erased = Erased::new(&count);
        let cx = erased.handle();
        let mut store = NodeStore::new();
        with alloc = cx {
            store.push_small(1);
            store.push_large(BigPayload { bytes: [2; 64] });
            store.push_call(3, 4);
        }
        assert_eq!(count.live(), 3);
        store.drop_with(cx);
        count.assert_empty();
    }

    #[test]
    fn bump_drop_leaves_storage_for_bulk_reset() {
        let mut arena = Inline::<4096>::new();
        {
            let erased = Erased::new(&arena);
            let mut store = NodeStore::new();
            with alloc = erased.handle() {
                store.push_small(7);
                store.push_call(8, 9);
            }
            let used = arena.used();
            assert!(used > 0);
            store.drop_in_bump();
            assert_eq!(arena.used(), used);
        }
        arena.reset();
        assert_eq!(arena.used(), 0);
    }

    #[test]
    #[should_panic(expected = "MAX_ROWS_PER_VARIANT")]
    fn make_handle_panics_on_row_overflow() {
        let max = crate::blaze_int::Cast::<u32, usize>::widen(MAX_ROWS_PER_VARIANT);
        let _ = __make_handle(0, max + 1, "Overflow");
    }
}
