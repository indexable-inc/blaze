//! Zero-cost, `#![forbid(unsafe_code)]` **View Types** for Rust & `bstd` (`docs/plan/design/edition.md` §3).
//!
//! # Two-Tier Design
//! 1. **Compiler-native view types** ([`blaze_ty::view_ty`]): `&self.{config, mut cache}` with
//!    single-pointer unchanged ABI, automatic private-method view inference, and `pub` contract
//!    checking.
//! 2. **Portable zero-cost Rust view types & packed SoA bitflags (this module)**: works in ANY
//!    Rust crate today with **zero `unsafe`**, **zero proc macros**, and **zero runtime
//!    allocation** via [`views!`], [`define_view!`], [`packed_flags!`], [`soa_bitflags!`],
//!    [`ProjectView`], [`ProjectViewMut`], and [`DisjointSplit`].
//!
//! # Example
//! ```ignore
//! bstd::views! {
//!     pub struct Engine {
//!         pub config: Config,
//!         pub cache: Cache,
//!         pub metrics: Metrics,
//!     }
//!     views {
//!         pub view ConfigView = { config };
//!         pub view CacheView = { config, mut cache };
//!         pub view MetricsView = { config, mut metrics };
//!     }
//!     splits {
//!         pub fn split_cache_metrics(&mut self) -> (CacheView<'_>, MetricsView<'_>);
//!     }
//! }
//! ```
//!
//! Rust's own borrow checker statically verifies that `split_cache_metrics` borrows `config`
//! shared in both views while borrowing `cache` and `metrics` uniquely and disjointly — zero
//! `unsafe`, zero runtime cost (LLVM/Optimizer scalarizes view structs into direct field pointers in
//! registers).

#![forbid(unsafe_code)]

/// Shared projection from `Self` (a root struct or a wider view) into a narrower view `V`.
pub trait ProjectView<'a, V> {
    fn project_view(&'a self) -> V;
}

/// Unique / mixed-mutability projection from `Self` into a view `V`.
pub trait ProjectViewMut<'a, V> {
    fn project_view_mut(&'a mut self) -> V;
}

/// Zero-cost simultaneous split of `Self` into two disjoint views `(A, B)`.
pub trait DisjointSplit<'a, A, B> {
    fn split_views(&'a mut self) -> (A, B);
}

/// Zero-cost simultaneous split of `Self` into three disjoint views `(A, B, C)`.
pub trait DisjointSplit3<'a, A, B, C> {
    fn split_views3(&'a mut self) -> (A, B, C);
}

/// Declares a struct together with zero-cost borrowed **view types** (`{ a, mut b }`) and
/// compile-time borrow-checked simultaneous disjoint split methods — 100% safe Rust, zero
/// `unsafe`, zero proc-macro overhead.
///
/// # Syntax
/// ```ignore
/// bstd::views! {
///     #[derive(Debug)]
///     pub struct Engine {
///         pub config: Config,
///         pub cache: Cache,
///         pub metrics: Metrics,
///     }
///     views {
///         pub view ConfigView(as_config) = { config: Config };
///         pub view CacheView(as_cache) = { config: Config, mut cache: Cache };
///         pub view MetricsView(as_metrics) = { config: Config, mut metrics: Metrics };
///     }
///     splits {
///         pub fn split_cache_metrics(&mut self) -> (CacheView<'_> = { config, mut cache }, MetricsView<'_> = { config, mut metrics });
///     }
/// }
/// ```
#[macro_export]
macro_rules! views {
    // Entry point: struct + views + optional splits.
    (
        $(#[$smeta:meta])*
        $svis:vis struct $sname:ident {
            $(
                $(#[$fmeta:meta])*
                $fvis:vis $fname:ident : $fty:ty
            ),* $(,)?
        }
        views {
            $(
                $(#[$vmeta:meta])*
                $vvis:vis view $vname:ident ( $vfn:ident ) = {
                    $( $vspec:tt )*
                };
            )*
        }
        $(
            splits {
                $(
                    $(#[$spmeta:meta])*
                    $spvis:vis fn $spfn:ident ( &mut self ) -> (
                        $spa:ident < '_ > = { $( $spa_fields:tt )* },
                        $spb:ident < '_ > = { $( $spb_fields:tt )* } $(,)?
                    );
                )*
            }
        )?
    ) => {
        $(#[$smeta])*
        $svis struct $sname {
            $(
                $(#[$fmeta])*
                $fvis $fname : $fty,
            )*
        }

        $(
            $crate::__views_define_one!(
                $(#[$vmeta])*
                $vvis view $vname ( $vfn ) on $sname = [ $( $vspec )* ]
            );
        )*

        $(
            impl $sname {
                $(
                    $(#[$spmeta])*
                    #[inline]
                    $spvis fn $spfn(&mut self) -> ($spa<'_>, $spb<'_>) {
                        (
                            $crate::__views_construct!(self, $spa, [ $( $spa_fields )* ]),
                            $crate::__views_construct!(self, $spb, [ $( $spb_fields )* ]),
                        )
                    }
                )*
            }

            $(
                impl<'__view> $crate::view::DisjointSplit<'__view, $spa<'__view>, $spb<'__view>> for $sname {
                    #[inline]
                    fn split_views(&'__view mut self) -> ($spa<'__view>, $spb<'__view>) {
                        self.$spfn()
                    }
                }
            )*
        )?
    };
}

/// Internal helper: parse `{ a: A, mut b: B }` entries and emit view struct + projector + trait impl.
#[doc(hidden)]
#[macro_export]
macro_rules! __views_define_one {
    (
        $(#[$vmeta:meta])*
        $vvis:vis view $vname:ident ( $vfn:ident ) on $sname:ident = [ $( $rest:tt )* ]
    ) => {
        $crate::__views_parse_fields!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            vfn: $vfn,
            sname: $sname,
            has_mut: false,
            acc: [],
            rest: [ $( $rest )* ]
        );
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __views_parse_fields {
    // Next field is `mut field: Ty, ...`
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        vfn: $vfn:ident,
        sname: $sname:ident,
        has_mut: $hm:tt,
        acc: [ $( $acc:tt )* ],
        rest: [ mut $f:ident : $ty:ty $(, $( $tail:tt )* )? ]
    ) => {
        $crate::__views_parse_fields!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            vfn: $vfn,
            sname: $sname,
            has_mut: true,
            acc: [ $( $acc )* (mut $f : $ty) ],
            rest: [ $( $( $tail )* )? ]
        );
    };
    // Next field is `field: Ty, ...` (shared)
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        vfn: $vfn:ident,
        sname: $sname:ident,
        has_mut: $hm:tt,
        acc: [ $( $acc:tt )* ],
        rest: [ $f:ident : $ty:ty $(, $( $tail:tt )* )? ]
    ) => {
        $crate::__views_parse_fields!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            vfn: $vfn,
            sname: $sname,
            has_mut: $hm,
            acc: [ $( $acc )* (ref $f : $ty) ],
            rest: [ $( $( $tail )* )? ]
        );
    };
    // Done: shared-only view (`has_mut == false`) -> `&self` projector + `ProjectView`!
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        vfn: $vfn:ident,
        sname: $sname:ident,
        has_mut: false,
        acc: [ $( (ref $f:ident : $ty:ty) )* ],
        rest: []
    ) => {
        $(#[$vmeta])*
        #[derive(Clone, Copy)]
        $vvis struct $vname<'__view> {
            $( pub $f: &'__view $ty, )*
        }

        impl $sname {
            #[inline]
            $vvis fn $vfn(&self) -> $vname<'_> {
                $vname {
                    $( $f: &self.$f, )*
                }
            }
        }

        impl<'__view> $crate::view::ProjectView<'__view, $vname<'__view>> for $sname {
            #[inline]
            fn project_view(&'__view self) -> $vname<'__view> {
                self.$vfn()
            }
        }

        impl<'__view> ::core::convert::From<&'__view $sname> for $vname<'__view> {
            #[inline]
            fn from(root: &'__view $sname) -> Self {
                root.$vfn()
            }
        }
    };
    // Done: unique/mixed view (`has_mut == true`) -> `&mut self` projector + `ProjectViewMut`!
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        vfn: $vfn:ident,
        sname: $sname:ident,
        has_mut: true,
        acc: [ $( ($mode:ident $f:ident : $ty:ty) )* ],
        rest: []
    ) => {
        $(#[$vmeta])*
        $vvis struct $vname<'__view> {
            $( pub $f: $crate::__views_field_ty!($mode '__view $ty), )*
        }

        impl $sname {
            #[inline]
            $vvis fn $vfn(&mut self) -> $vname<'_> {
                $vname {
                    $( $f: $crate::__views_field_expr!($mode self $f), )*
                }
            }
        }

        impl<'__view> $crate::view::ProjectViewMut<'__view, $vname<'__view>> for $sname {
            #[inline]
            fn project_view_mut(&'__view mut self) -> $vname<'__view> {
                self.$vfn()
            }
        }

        impl<'__view> ::core::convert::From<&'__view mut $sname> for $vname<'__view> {
            #[inline]
            fn from(root: &'__view mut $sname) -> Self {
                root.$vfn()
            }
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __views_field_ty {
    (ref $lt:lifetime $ty:ty) => { &$lt $ty };
    (mut $lt:lifetime $ty:ty) => { &$lt mut $ty };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __views_field_expr {
    (ref $self:ident $f:ident) => { &$self.$f };
    (mut $self:ident $f:ident) => { &mut $self.$f };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __views_construct {
    ($self:ident, $vname:ident, [ $( $rest:tt )* ]) => {
        $crate::__views_construct_acc!($self, $vname, [], [ $( $rest )* ])
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __views_construct_acc {
    ($self:ident, $vname:ident, [ $( $acc:tt )* ], [ mut $f:ident $(, $( $tail:tt )* )? ]) => {
        $crate::__views_construct_acc!($self, $vname, [ $( $acc )* $f: &mut $self.$f, ], [ $( $( $tail )* )? ])
    };
    ($self:ident, $vname:ident, [ $( $acc:tt )* ], [ $f:ident $(, $( $tail:tt )* )? ]) => {
        $crate::__views_construct_acc!($self, $vname, [ $( $acc )* $f: &$self.$f, ], [ $( $( $tail )* )? ])
    };
    ($self:ident, $vname:ident, [ $( $acc:tt )* ], []) => {
        $vname { $( $acc )* }
    };
}

// ------------------------------------------------------------------------- `packed_flags!`

/// Defines a zero-cost, `#[repr(transparent)]` packed bitflags newtype over `u8`, `u16`, or
/// `u32` (with zero `unsafe`, zero proc macros, and compile-time bit-width overflow checking).
///
/// Ideal for replacing 3–16 parallel `AVec<bool>` columns with a single compact
/// `UnmanagedSoa` / `FrameSoa` flag column (also exported as [`soa_bitflags!`]).
///
/// # Examples
/// ```ignore
/// // Auto-assigned dense bit positions (`1 << 0`, `1 << 1`, ...):
/// bstd::packed_flags! {
///     pub struct NodeFlags: u8 {
///         VISITED,
///         LIVE,
///         PINNED,
///         DIRTY,
///     }
/// }
///
/// // Explicit bit values or composite masks:
/// bstd::packed_flags! {
///     pub struct PassFlags: u16 {
///         CONST_FOLD = 1 << 0,
///         DCE = 1 << 1,
///         BOTH = (1 << 0) | (1 << 1),
///     }
/// }
/// ```
#[macro_export]
macro_rules! packed_flags {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident : $repr:ty {
            $( $(#[$fmeta:meta])* $flag:ident ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        #[repr(transparent)]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
        $vis struct $name($repr);

        impl $name {
            /// Empty flag set (no bits set).
            pub const EMPTY: Self = Self(0);

            $crate::__packed_flags_auto_consts!($repr, 0u32, $( $(#[$fmeta])* $flag ),+);

            /// Bitwise union of every declared flag.
            pub const ALL: Self = Self(0 $( | Self::$flag.0 )+);

            $crate::__packed_flags_methods!($repr);
        }

        $crate::__packed_flags_ops!($name);
    };

    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident : $repr:ty {
            $( $(#[$fmeta:meta])* $flag:ident = $val:expr ),+ $(,)?
        }
    ) => {
        $(#[$meta])*
        #[repr(transparent)]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
        $vis struct $name($repr);

        impl $name {
            /// Empty flag set (no bits set).
            pub const EMPTY: Self = Self(0);

            $(
                $(#[$fmeta])*
                pub const $flag: Self = Self($val);
            )+

            /// Bitwise union of every declared flag.
            pub const ALL: Self = Self(0 $( | Self::$flag.0 )+);

            $crate::__packed_flags_methods!($repr);
        }

        $crate::__packed_flags_ops!($name);
    };
}

/// Ergonomic alias for [`packed_flags!`], emphasizing its primary use case of collapsing
/// parallel `AVec<bool>` columns into one single compact `UnmanagedSoa` / `FrameSoa` flag column.
#[macro_export]
macro_rules! soa_bitflags {
    ($($tt:tt)*) => {
        $crate::packed_flags!($($tt)*);
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __packed_flags_auto_consts {
    ($repr:ty, $shift:expr, $(#[$fmeta:meta])* $flag:ident) => {
        $(#[$fmeta])*
        pub const $flag: Self = {
            let one: $repr = 1;
            Self(one << ($shift))
        };
    };
    ($repr:ty, $shift:expr, $(#[$fmeta:meta])* $flag:ident, $($rest:tt)+) => {
        $(#[$fmeta])*
        pub const $flag: Self = {
            let one: $repr = 1;
            Self(one << ($shift))
        };
        $crate::__packed_flags_auto_consts!($repr, ($shift) + 1u32, $($rest)+);
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __packed_flags_methods {
    ($repr:ty) => {
        /// Construct a flag set from raw packed bits.
        #[inline]
        pub const fn from_bits(bits: $repr) -> Self {
            Self(bits)
        }

        /// Underlying raw packed bits.
        #[inline]
        pub const fn bits(self) -> $repr {
            self.0
        }

        /// True if no flags are set.
        #[inline]
        pub const fn is_empty(self) -> bool {
            self.0 == 0
        }

        /// True if every bit in `flag` is set in `self`.
        #[inline]
        pub const fn has(self, flag: Self) -> bool {
            (self.0 & flag.0) == flag.0
        }

        /// Set every bit in `flag`.
        #[inline]
        pub const fn set(&mut self, flag: Self) {
            self.0 |= flag.0;
        }

        /// Clear every bit in `flag`.
        #[inline]
        pub const fn clear(&mut self, flag: Self) {
            self.0 &= !flag.0;
        }

        /// Set `flag` when `val` is `true`, or clear it when `val` is `false`.
        #[inline]
        pub const fn set_to(&mut self, flag: Self, val: bool) {
            if val {
                self.0 |= flag.0;
            } else {
                self.0 &= !flag.0;
            }
        }

        /// Flip every bit in `flag`.
        #[inline]
        pub const fn toggle(&mut self, flag: Self) {
            self.0 ^= flag.0;
        }

        /// True if at least one bit in `mask` is set in `self`.
        #[inline]
        pub const fn any(self, mask: Self) -> bool {
            (self.0 & mask.0) != 0
        }

        /// True if every bit in `mask` is set in `self`.
        #[inline]
        pub const fn all(self, mask: Self) -> bool {
            (self.0 & mask.0) == mask.0
        }

        /// Bitwise union (`self | other`).
        #[inline]
        pub const fn union(self, other: Self) -> Self {
            Self(self.0 | other.0)
        }

        /// Bitwise intersection (`self & other`).
        #[inline]
        pub const fn intersect(self, other: Self) -> Self {
            Self(self.0 & other.0)
        }

        /// Bitwise difference (`self & !other`).
        #[inline]
        pub const fn difference(self, other: Self) -> Self {
            Self(self.0 & !other.0)
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __packed_flags_ops {
    ($name:ident) => {
        impl ::core::ops::BitOr for $name {
            type Output = Self;
            #[inline]
            fn bitor(self, rhs: Self) -> Self {
                Self(self.0 | rhs.0)
            }
        }

        impl ::core::ops::BitOrAssign for $name {
            #[inline]
            fn bitor_assign(&mut self, rhs: Self) {
                self.0 |= rhs.0;
            }
        }

        impl ::core::ops::BitAnd for $name {
            type Output = Self;
            #[inline]
            fn bitand(self, rhs: Self) -> Self {
                Self(self.0 & rhs.0)
            }
        }

        impl ::core::ops::BitAndAssign for $name {
            #[inline]
            fn bitand_assign(&mut self, rhs: Self) {
                self.0 &= rhs.0;
            }
        }

        impl ::core::ops::BitXor for $name {
            type Output = Self;
            #[inline]
            fn bitxor(self, rhs: Self) -> Self {
                Self(self.0 ^ rhs.0)
            }
        }

        impl ::core::ops::BitXorAssign for $name {
            #[inline]
            fn bitxor_assign(&mut self, rhs: Self) {
                self.0 ^= rhs.0;
            }
        }

        impl ::core::ops::Not for $name {
            type Output = Self;
            #[inline]
            fn not(self) -> Self {
                Self(!self.0)
            }
        }
    };
}

// ------------------------------------------------------------------------- `define_view!`

/// Declares a zero-overhead borrowed view struct and `.view()` / `.split_view()` projection
/// helper directly on an **existing** owning struct (zero `unsafe`, zero allocation, zero
/// manual field plumbing).
///
/// # Single-View Projection
/// ```ignore
/// bstd::define_view! {
///     pub view StepView on State {
///         mut clobbers: u64,
///         mut heat: u64,
///         walk: u64,
///     }
/// }
/// // Generates `StepView<'a>`, `State::view(&mut self) -> StepView<'_>`, and `ProjectViewMut`.
/// // A custom method name can be supplied as `pub view StepView(as_step) on State { ... }`.
/// // Shared-only views automatically derive `Clone, Copy`, take `&self`, and impl `ProjectView`.
/// ```
///
/// # Disjoint Split Projection
/// ```ignore
/// bstd::define_view! {
///     pub split (MutView, ReadView) on State {
///         left: { mut clobbers: u64, mut heat: u64 },
///         right: { walk: u64, tls_getter: u64 },
///     }
/// }
/// // Generates `MutView<'a>`, `ReadView<'a>`, `State::split_view(&mut self)`, and `DisjointSplit`.
/// // A custom method name can be supplied as `pub split split_hot_cold(Hot, Cold) on State { ... }`.
/// ```
#[macro_export]
macro_rules! define_view {
    // Single view with explicit method name.
    (
        $(#[$vmeta:meta])*
        $vvis:vis view $vname:ident ( $vfn:ident ) on $owner:ty {
            $( $fields:tt )*
        }
    ) => {
        $crate::__define_view_parse!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            vfn: $vfn,
            owner: $owner,
            has_mut: false,
            acc: [],
            rest: [ $( $fields )* ]
        );
    };

    // Single view with default `.view()` projection method.
    (
        $(#[$vmeta:meta])*
        $vvis:vis view $vname:ident on $owner:ty {
            $( $fields:tt )*
        }
    ) => {
        $crate::__define_view_parse!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            vfn: view,
            owner: $owner,
            has_mut: false,
            acc: [],
            rest: [ $( $fields )* ]
        );
    };

    // Disjoint split with explicit method name.
    (
        $(#[$smeta:meta])*
        $svis:vis split $spfn:ident ( $va:ident , $vb:ident ) on $owner:ty {
            left: { $( $fa:tt )* },
            right: { $( $fb:tt )* } $(,)?
        }
    ) => {
        $crate::__define_view_struct_only!(
            meta: [],
            vis: $svis,
            vname: $va,
            has_mut: false,
            acc: [],
            rest: [ $( $fa )* ]
        );
        $crate::__define_view_struct_only!(
            meta: [],
            vis: $svis,
            vname: $vb,
            has_mut: false,
            acc: [],
            rest: [ $( $fb )* ]
        );
        impl $owner {
            $(#[$smeta])*
            #[inline]
            $svis fn $spfn(&mut self) -> ($va<'_>, $vb<'_>) {
                (
                    $crate::__define_view_construct!(self, $va, [], [ $( $fa )* ]),
                    $crate::__define_view_construct!(self, $vb, [], [ $( $fb )* ]),
                )
            }
        }
        impl<'__view> $crate::view::DisjointSplit<'__view, $va<'__view>, $vb<'__view>> for $owner {
            #[inline]
            fn split_views(&'__view mut self) -> ($va<'__view>, $vb<'__view>) {
                self.$spfn()
            }
        }
    };

    // Disjoint split with default `.split_view()` projection method.
    (
        $(#[$smeta:meta])*
        $svis:vis split ( $va:ident , $vb:ident ) on $owner:ty {
            left: { $( $fa:tt )* },
            right: { $( $fb:tt )* } $(,)?
        }
    ) => {
        $crate::define_view! {
            $(#[$smeta])*
            $svis split split_view ( $va , $vb ) on $owner {
                left: { $( $fa )* },
                right: { $( $fb )* },
            }
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __define_view_parse {
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        vfn: $vfn:ident,
        owner: $owner:ty,
        has_mut: $hm:tt,
        acc: [ $( $acc:tt )* ],
        rest: [ mut $f:ident : $ty:ty $(, $( $tail:tt )* )? ]
    ) => {
        $crate::__define_view_parse!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            vfn: $vfn,
            owner: $owner,
            has_mut: true,
            acc: [ $( $acc )* (mut $f : $ty) ],
            rest: [ $( $( $tail )* )? ]
        );
    };
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        vfn: $vfn:ident,
        owner: $owner:ty,
        has_mut: $hm:tt,
        acc: [ $( $acc:tt )* ],
        rest: [ $f:ident : $ty:ty $(, $( $tail:tt )* )? ]
    ) => {
        $crate::__define_view_parse!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            vfn: $vfn,
            owner: $owner,
            has_mut: $hm,
            acc: [ $( $acc )* (ref $f : $ty) ],
            rest: [ $( $( $tail )* )? ]
        );
    };
    // Shared-only view: `Clone, Copy`, `&self` projector, `ProjectView`.
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        vfn: $vfn:ident,
        owner: $owner:ty,
        has_mut: false,
        acc: [ $( (ref $f:ident : $ty:ty) )* ],
        rest: []
    ) => {
        $(#[$vmeta])*
        #[derive(Clone, Copy)]
        $vvis struct $vname<'__view> {
            $( pub $f: &'__view $ty, )*
        }

        impl $owner {
            #[inline]
            $vvis fn $vfn(&self) -> $vname<'_> {
                $vname {
                    $( $f: &self.$f, )*
                }
            }
        }

        impl<'__view> $crate::view::ProjectView<'__view, $vname<'__view>> for $owner {
            #[inline]
            fn project_view(&'__view self) -> $vname<'__view> {
                self.$vfn()
            }
        }
    };
    // Unique/mixed view: `&mut self` projector, `ProjectViewMut`.
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        vfn: $vfn:ident,
        owner: $owner:ty,
        has_mut: true,
        acc: [ $( ($mode:ident $f:ident : $ty:ty) )* ],
        rest: []
    ) => {
        $(#[$vmeta])*
        $vvis struct $vname<'__view> {
            $( pub $f: $crate::__views_field_ty!($mode '__view $ty), )*
        }

        impl $owner {
            #[inline]
            $vvis fn $vfn(&mut self) -> $vname<'_> {
                $vname {
                    $( $f: $crate::__views_field_expr!($mode self $f), )*
                }
            }
        }

        impl<'__view> $crate::view::ProjectViewMut<'__view, $vname<'__view>> for $owner {
            #[inline]
            fn project_view_mut(&'__view mut self) -> $vname<'__view> {
                self.$vfn()
            }
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __define_view_struct_only {
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        has_mut: $hm:tt,
        acc: [ $( $acc:tt )* ],
        rest: [ mut $f:ident : $ty:ty $(, $( $tail:tt )* )? ]
    ) => {
        $crate::__define_view_struct_only!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            has_mut: true,
            acc: [ $( $acc )* (mut $f : $ty) ],
            rest: [ $( $( $tail )* )? ]
        );
    };
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        has_mut: $hm:tt,
        acc: [ $( $acc:tt )* ],
        rest: [ $f:ident : $ty:ty $(, $( $tail:tt )* )? ]
    ) => {
        $crate::__define_view_struct_only!(
            meta: [ $(#[$vmeta])* ],
            vis: $vvis,
            vname: $vname,
            has_mut: $hm,
            acc: [ $( $acc )* (ref $f : $ty) ],
            rest: [ $( $( $tail )* )? ]
        );
    };
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        has_mut: false,
        acc: [ $( (ref $f:ident : $ty:ty) )* ],
        rest: []
    ) => {
        $(#[$vmeta])*
        #[derive(Clone, Copy)]
        $vvis struct $vname<'__view> {
            $( pub $f: &'__view $ty, )*
        }
    };
    (
        meta: [ $(#[$vmeta:meta])* ],
        vis: $vvis:vis,
        vname: $vname:ident,
        has_mut: true,
        acc: [ $( ($mode:ident $f:ident : $ty:ty) )* ],
        rest: []
    ) => {
        $(#[$vmeta])*
        $vvis struct $vname<'__view> {
            $( pub $f: $crate::__views_field_ty!($mode '__view $ty), )*
        }
    };
}

#[doc(hidden)]
#[macro_export]
macro_rules! __define_view_construct {
    ($self:ident, $vname:ident, [ $( $acc:tt )* ], [ mut $f:ident : $ty:ty $(, $( $tail:tt )* )? ]) => {
        $crate::__define_view_construct!($self, $vname, [ $( $acc )* $f: &mut $self.$f, ], [ $( $( $tail )* )? ])
    };
    ($self:ident, $vname:ident, [ $( $acc:tt )* ], [ $f:ident : $ty:ty $(, $( $tail:tt )* )? ]) => {
        $crate::__define_view_construct!($self, $vname, [ $( $acc )* $f: &$self.$f, ], [ $( $( $tail )* )? ])
    };
    ($self:ident, $vname:ident, [ $( $acc:tt )* ], []) => {
        $vname { $( $acc )* }
    };
}

#[cfg(test)]
mod tests {
    use super::{DisjointSplit, ProjectView, ProjectViewMut};

    views! {
        #[derive(Debug, PartialEq, Eq)]
        struct Engine {
            config: u64,
            cache: u64,
            metrics: u64,
        }
        views {
            view ConfigView(as_config) = { config: u64 };
            view CacheView(as_cache) = { config: u64, mut cache: u64 };
            view MetricsView(as_metrics) = { config: u64, mut metrics: u64 };
        }
        splits {
            fn split_cache_metrics(&mut self) -> (
                CacheView<'_> = { config, mut cache },
                MetricsView<'_> = { config, mut metrics },
            );
        }
    }

    impl<'a> CacheView<'a> {
        fn bump_cache(&mut self) {
            *self.cache += *self.config;
        }
        fn as_config(&self) -> ConfigView<'_> {
            ConfigView { config: self.config }
        }
    }

    impl<'a> MetricsView<'a> {
        fn record_hit(&mut self) {
            *self.metrics += *self.config * 2;
        }
    }

    fn read_cfg<'a>(src: &'a impl ProjectView<'a, ConfigView<'a>>) -> u64 {
        *src.project_view().config
    }

    #[test]
    fn disjoint_views_mutate_simultaneously_with_zero_unsafe() {
        let mut engine = Engine { config: 10, cache: 1, metrics: 5 };
        assert_eq!(read_cfg(&engine), 10);

        // Single view projection via trait & method:
        {
            let mut cv: CacheView<'_> = engine.project_view_mut();
            cv.bump_cache();
            assert_eq!(*cv.as_config().config, 10);
        }
        assert_eq!(engine.cache, 11);

        // Simultaneous disjoint split: BOTH views share `&config`, while mutating `cache` and
        // `metrics` concurrently — proven sound by rustc with zero `unsafe`!
        {
            let (mut cache_v, mut metrics_v): (CacheView<'_>, MetricsView<'_>) = engine.split_views();
            cache_v.bump_cache();
            metrics_v.record_hit();
            assert_eq!(*cache_v.config, *metrics_v.config);
        }
        assert_eq!(engine, Engine { config: 10, cache: 21, metrics: 25 });
    }

    packed_flags! {
        struct NodeFlags: u8 {
            VISITED,
            LIVE,
            PINNED,
            DIRTY,
        }
    }

    soa_bitflags! {
        struct PassFlags: u16 {
            FOLD = 1 << 0,
            DCE = 1 << 1,
            LICM = 1 << 2,
            OPT_CORE = (1 << 0) | (1 << 1),
        }
    }

    packed_flags! {
        struct WideFlags: u32 {
            A,
            B,
            C,
        }
    }

    #[test]
    fn packed_flags_and_soa_bitflags_are_transparent_and_exact() {
        assert_eq!(core::mem::size_of::<NodeFlags>(), 1);
        assert_eq!(core::mem::size_of::<PassFlags>(), 2);
        assert_eq!(core::mem::size_of::<WideFlags>(), 4);

        let mut f = NodeFlags::EMPTY;
        assert!(f.is_empty());
        assert!(!f.has(NodeFlags::VISITED));
        assert!(!f.any(NodeFlags::ALL));

        f.set(NodeFlags::VISITED);
        f.set_to(NodeFlags::LIVE, true);
        f.set_to(NodeFlags::PINNED, false);
        assert!(f.has(NodeFlags::VISITED));
        assert!(f.has(NodeFlags::LIVE));
        assert!(!f.has(NodeFlags::PINNED));
        assert!(f.all(NodeFlags::VISITED | NodeFlags::LIVE));
        assert!(!f.all(NodeFlags::VISITED | NodeFlags::DIRTY));
        assert!(f.any(NodeFlags::LIVE | NodeFlags::DIRTY));

        f.clear(NodeFlags::VISITED);
        assert!(!f.has(NodeFlags::VISITED));
        f.toggle(NodeFlags::DIRTY);
        assert_eq!(f, NodeFlags::LIVE | NodeFlags::DIRTY);
        assert_eq!(f.bits(), (1u8 << 1) | (1u8 << 3));

        let mut p = PassFlags::OPT_CORE;
        assert!(p.all(PassFlags::FOLD | PassFlags::DCE));
        assert!(!p.has(PassFlags::LICM));
        p.set_to(PassFlags::DCE, false);
        assert_eq!(p, PassFlags::FOLD);
        assert_eq!(WideFlags::C.bits(), 1u32 << 2);
    }

    #[derive(Debug, PartialEq, Eq)]
    struct RegAllocState {
        clobbers: u64,
        heat: u64,
        walk: u64,
        tls_getter: u64,
    }

    define_view! {
        view AllocStepView on RegAllocState {
            mut clobbers: u64,
            mut heat: u64,
            walk: u64,
        }
    }

    define_view! {
        view AllocReadOnly(as_readonly) on RegAllocState {
            walk: u64,
            tls_getter: u64,
        }
    }

    define_view! {
        split (MutHalf, ReadHalf) on RegAllocState {
            left: { mut clobbers: u64, mut heat: u64 },
            right: { walk: u64, tls_getter: u64 },
        }
    }

    define_view! {
        split split_disjoint_mut(ClobberMut, HeatMut) on RegAllocState {
            left: { mut clobbers: u64, walk: u64 },
            right: { mut heat: u64, walk: u64 },
        }
    }

    #[test]
    fn define_view_zero_copy_projection_and_disjoint_split() {
        let mut st = RegAllocState { clobbers: 3, heat: 7, walk: 10, tls_getter: 2 };
        let clobbers_ptr: *const u64 = &st.clobbers;
        let walk_ptr: *const u64 = &st.walk;

        // Default `.view()` projection is zero-copy and mutates in place.
        {
            let v = st.view();
            assert!(core::ptr::eq(v.clobbers, clobbers_ptr));
            assert!(core::ptr::eq(v.walk, walk_ptr));
            *v.clobbers += *v.walk;
            *v.heat += 1;
        }
        assert_eq!(st.clobbers, 13);
        assert_eq!(st.heat, 8);

        // Shared-only view is `Copy` and borrows `&self`.
        {
            let ro: AllocReadOnly<'_> = st.as_readonly();
            let ro_copy = ro;
            assert_eq!(*ro.walk + *ro_copy.tls_getter, 12);
        }

        // Default `.split_view()` splits `&mut {clobbers, heat}` + `&{walk, tls_getter}`.
        {
            let (mut_half, read_half): (MutHalf<'_>, ReadHalf<'_>) = st.split_view();
            let read_copy = read_half;
            *mut_half.clobbers += *read_half.walk;
            *mut_half.heat += *read_copy.tls_getter;
        }
        assert_eq!(st, RegAllocState { clobbers: 23, heat: 10, walk: 10, tls_getter: 2 });

        // Custom disjoint split allows simultaneous `&mut clobbers` + `&mut heat` sharing `&walk`.
        {
            let (c_view, h_view): (ClobberMut<'_>, HeatMut<'_>) = st.split_disjoint_mut();
            *c_view.clobbers += *c_view.walk;
            *h_view.heat += *h_view.walk;
        }
        assert_eq!(st, RegAllocState { clobbers: 33, heat: 20, walk: 10, tls_getter: 2 });
    }
}
