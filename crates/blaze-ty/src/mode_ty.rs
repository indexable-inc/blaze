//! OxCaml Modal Axes & Mode Crossing (`blaze-ty::mode_ty`, ICFP '24 / POPL '25 / ICFP '26).
//!
//! Models five orthogonal modal axes for lexical region escape (`T in r`), linear resource
//! confinement (`#[blaze::linear]`), and actor isolation (`actors.spawn`):
//!
//! 1. [`Locality`]: `Global <: Local` (lifetime confinement to a lexical `region tmp`).
//! 2. [`Aliasing`]: `Unique <: Aliased` (uniqueness vs shared aliasing).
//! 3. [`Linearity`]: `Many <: Once` (unrestricted reuse vs linear single-use).
//! 4. [`Portability`]: `Portable <: NonPortable` (cross-actor / cross-thread mobility).
//! 5. [`Contention`]: `Uncontended <: Shared <: Contended` (concurrent access discipline).
//!
//! Every type carries a [`ModalKind`] representing a monotone mode-crossing function
//! `cross(m) = m ⊓ bound` on [`Mode`]:
//! - [`ModalKind::POD_SCALAR`] crosses `Locality` (`Local -> Global`), `Portability`, `Linearity`,
//!   and `Contention`, so plain register/POD values (`u32`, `f64`, `bool`, pure `Copy` tuples and
//!   `#[blaze::pod]` structs without references or opaque handles) automatically cross out of
//!   `region tmp` (`T in tmp -> T`).
//! - [`ModalKind::OPAQUE_HANDLE`] and [`ModalKind::LINEAR_RESOURCE`] explicitly block `Locality`
//!   and `Portability` crossing, preventing integer-backed opaque handles (`Fd(u32)`, `SlotId`)
//!   and `#[blaze::linear]` resources from escaping `region tmp` or crossing `actors.spawn`.
//! - [`FieldModality`] (`Inherit`, `GlobalEscape`, `ContendedAtomic`) lets a `Local` struct hold
//!   a `Global` handle field without dragging that handle into `Local`, and lets a `Contended`
//!   struct expose synchronized atomic fields.

use core::fmt;

/// Locality axis: `Global <: Local`.
///
/// A `Global` value outlives every lexical `region tmp` block and may be used where `Local` is
/// expected; a `Local` value cannot escape its lexical region unless its [`ModalKind`] crosses
/// `Locality`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Locality {
    /// Lives beyond the enclosing lexical region (heap, caller region, or value-copied register).
    Global = 0,
    /// Confined to an active lexical `region tmp` scope.
    Local = 1,
}

impl Locality {
    /// Least upper bound in the submoding lattice (`Global ⊔ Local = Local`).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if self.submode(other) { other } else { self }
    }

    /// Greatest lower bound in the submoding lattice (`Global ⊓ Local = Global`).
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        if self.submode(other) { self } else { other }
    }

    /// Submoding check (`self <: target`): `Global <: Local`, never `Local <: Global`.
    #[inline]
    pub const fn submode(self, target: Self) -> bool {
        matches!(self, Self::Global) || matches!(target, Self::Local)
    }

    /// Canonical label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Global => "global",
            Self::Local => "local",
        }
    }
}

impl fmt::Display for Locality {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Aliasing (uniqueness) axis: `Unique <: Aliased`.
///
/// A `Unique` value has no other live references and may be downgraded to `Aliased`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Aliasing {
    /// Sole owning/exclusive reference with zero aliases.
    Unique = 0,
    /// Potentially shared/aliased reference or copyable value.
    Aliased = 1,
}

impl Aliasing {
    /// Least upper bound (`Unique ⊔ Aliased = Aliased`).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if self.submode(other) { other } else { self }
    }

    /// Greatest lower bound (`Unique ⊓ Aliased = Unique`).
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        if self.submode(other) { self } else { other }
    }

    /// Submoding check (`self <: target`): `Unique <: Aliased`.
    #[inline]
    pub const fn submode(self, target: Self) -> bool {
        matches!(self, Self::Unique) || matches!(target, Self::Aliased)
    }

    /// Canonical label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unique => "unique",
            Self::Aliased => "aliased",
        }
    }
}

impl fmt::Display for Aliasing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Linearity axis: `Many <: Once`.
///
/// A `Many` value can be used arbitrarily many times (hence also once); a `Once` linear resource
/// must be consumed at most/exactly once unless its [`ModalKind`] crosses `Linearity`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Linearity {
    /// Unrestricted multi-use value.
    Many = 0,
    /// Linear single-use value (`#[blaze::linear]`, `FnOnce` capture).
    Once = 1,
}

impl Linearity {
    /// Least upper bound (`Many ⊔ Once = Once`).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if self.submode(other) { other } else { self }
    }

    /// Greatest lower bound (`Many ⊓ Once = Many`).
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        if self.submode(other) { self } else { other }
    }

    /// Submoding check (`self <: target`): `Many <: Once`.
    #[inline]
    pub const fn submode(self, target: Self) -> bool {
        matches!(self, Self::Many) || matches!(target, Self::Once)
    }

    /// Canonical label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Many => "many",
            Self::Once => "once",
        }
    }
}

impl fmt::Display for Linearity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Portability axis: `Portable <: NonPortable`.
///
/// A `Portable` value may cross `actors.spawn` / thread boundaries without carrying thread-local
/// or non-portable state.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Portability {
    /// Safe to transfer across `actors.spawn` and thread boundaries.
    Portable = 0,
    /// Pinned to the originating actor/thread (e.g. thread-local handle or `!Send` resource).
    NonPortable = 1,
}

impl Portability {
    /// Least upper bound (`Portable ⊔ NonPortable = NonPortable`).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if self.submode(other) { other } else { self }
    }

    /// Greatest lower bound (`Portable ⊓ NonPortable = Portable`).
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        if self.submode(other) { self } else { other }
    }

    /// Submoding check (`self <: target`): `Portable <: NonPortable`.
    #[inline]
    pub const fn submode(self, target: Self) -> bool {
        matches!(self, Self::Portable) || matches!(target, Self::NonPortable)
    }

    /// Canonical label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Portable => "portable",
            Self::NonPortable => "nonportable",
        }
    }
}

impl fmt::Display for Portability {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Contention axis: `Uncontended <: Shared <: Contended`.
///
/// Controls whether a value may be read or mutated without synchronization across concurrent
/// actors/domains.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Contention {
    /// Exclusively owned by one actor/domain; unsynchronized reads and writes are sound.
    Uncontended = 0,
    /// Immutable reads may happen concurrently across actors/domains; unsynchronized writes are forbidden.
    Shared = 1,
    /// Concurrently reachable with potential mutation; only atomic or mode-crossing reads are sound.
    Contended = 2,
}

impl Contention {
    /// Least upper bound (`Uncontended ⊔ Shared = Shared`, `Shared ⊔ Contended = Contended`).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if self.submode(other) { other } else { self }
    }

    /// Greatest lower bound (`Uncontended ⊓ Shared = Uncontended`, `Shared ⊓ Contended = Shared`).
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        if self.submode(other) { self } else { other }
    }

    /// Submoding check (`self <: target`): `Uncontended <: Shared <: Contended`.
    #[inline]
    pub const fn submode(self, target: Self) -> bool {
        match self {
            Self::Uncontended => true,
            Self::Shared => matches!(target, Self::Shared | Self::Contended),
            Self::Contended => matches!(target, Self::Contended),
        }
    }

    /// Canonical label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Uncontended => "uncontended",
            Self::Shared => "shared",
            Self::Contended => "contended",
        }
    }
}

impl fmt::Display for Contention {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Product of the five orthogonal OxCaml modal axes.
///
/// Forms a bounded distributive lattice under component-wise [`Mode::submode`], [`Mode::join`],
/// and [`Mode::meet`], with strongest (most usable) mode [`Mode::BOTTOM`] and weakest (most
/// constrained) mode [`Mode::TOP`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Mode {
    pub locality: Locality,
    pub aliasing: Aliasing,
    pub linearity: Linearity,
    pub portability: Portability,
    pub contention: Contention,
}

impl Mode {
    /// Strongest possible mode (`Global, Unique, Many, Portable, Uncontended`): submode of every mode.
    pub const BOTTOM: Self = Self {
        locality: Locality::Global,
        aliasing: Aliasing::Unique,
        linearity: Linearity::Many,
        portability: Portability::Portable,
        contention: Contention::Uncontended,
    };

    /// Ordinary global, aliased, multi-use, portable, uncontended value.
    pub const GLOBAL_VALUE: Self = Self {
        locality: Locality::Global,
        aliasing: Aliasing::Aliased,
        linearity: Linearity::Many,
        portability: Portability::Portable,
        contention: Contention::Uncontended,
    };

    /// Region-confined local value (`T in tmp`).
    pub const LOCAL_VALUE: Self = Self {
        locality: Locality::Local,
        aliasing: Aliasing::Aliased,
        linearity: Linearity::Many,
        portability: Portability::Portable,
        contention: Contention::Uncontended,
    };

    /// Unique single-use linear handle (`#[blaze::linear]`): non-portable until proven otherwise.
    pub const LINEAR_UNIQUE: Self = Self {
        locality: Locality::Global,
        aliasing: Aliasing::Unique,
        linearity: Linearity::Once,
        portability: Portability::NonPortable,
        contention: Contention::Uncontended,
    };

    /// Region-confined unique single-use linear handle allocated inside `region tmp`.
    pub const LOCAL_LINEAR_UNIQUE: Self = Self {
        locality: Locality::Local,
        aliasing: Aliasing::Unique,
        linearity: Linearity::Once,
        portability: Portability::NonPortable,
        contention: Contention::Uncontended,
    };

    /// Region-confined non-portable value (e.g. local handle or closure capturing local state).
    pub const LOCAL_NONPORTABLE: Self = Self {
        locality: Locality::Local,
        aliasing: Aliasing::Aliased,
        linearity: Linearity::Many,
        portability: Portability::NonPortable,
        contention: Contention::Uncontended,
    };

    /// Weakest (most constrained) mode (`Local, Aliased, Once, NonPortable, Contended`): every mode
    /// is a submode of `TOP`.
    pub const TOP: Self = Self {
        locality: Locality::Local,
        aliasing: Aliasing::Aliased,
        linearity: Linearity::Once,
        portability: Portability::NonPortable,
        contention: Contention::Contended,
    };

    /// Constructs a [`Mode`] with all five axes explicit.
    #[inline]
    pub const fn new(
        locality: Locality,
        aliasing: Aliasing,
        linearity: Linearity,
        portability: Portability,
        contention: Contention,
    ) -> Self {
        Self { locality, aliasing, linearity, portability, contention }
    }

    /// Replaces the [`Locality`] axis.
    #[inline]
    pub const fn with_locality(self, locality: Locality) -> Self {
        Self { locality, ..self }
    }

    /// Replaces the [`Aliasing`] axis.
    #[inline]
    pub const fn with_aliasing(self, aliasing: Aliasing) -> Self {
        Self { aliasing, ..self }
    }

    /// Replaces the [`Linearity`] axis.
    #[inline]
    pub const fn with_linearity(self, linearity: Linearity) -> Self {
        Self { linearity, ..self }
    }

    /// Replaces the [`Portability`] axis.
    #[inline]
    pub const fn with_portability(self, portability: Portability) -> Self {
        Self { portability, ..self }
    }

    /// Replaces the [`Contention`] axis.
    #[inline]
    pub const fn with_contention(self, contention: Contention) -> Self {
        Self { contention, ..self }
    }

    /// Component-wise least upper bound (`self ⊔ other`).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        Self {
            locality: self.locality.join(other.locality),
            aliasing: self.aliasing.join(other.aliasing),
            linearity: self.linearity.join(other.linearity),
            portability: self.portability.join(other.portability),
            contention: self.contention.join(other.contention),
        }
    }

    /// Component-wise greatest lower bound (`self ⊓ other`).
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        Self {
            locality: self.locality.meet(other.locality),
            aliasing: self.aliasing.meet(other.aliasing),
            linearity: self.linearity.meet(other.linearity),
            portability: self.portability.meet(other.portability),
            contention: self.contention.meet(other.contention),
        }
    }

    /// Component-wise submoding relation (`self <: target`): returns `true` iff a value at `self`
    /// can be used directly where `target` is expected without mode crossing.
    #[inline]
    pub const fn submode(self, target: Self) -> bool {
        self.locality.submode(target.locality)
            && self.aliasing.submode(target.aliasing)
            && self.linearity.submode(target.linearity)
            && self.portability.submode(target.portability)
            && self.contention.submode(target.contention)
    }

    /// Projects a field with [`FieldModality`] out of an enclosing struct at mode `self`.
    #[inline]
    pub const fn apply_field_modality(self, modality: FieldModality) -> Self {
        modality.project(self)
    }
}

impl Default for Mode {
    #[inline]
    fn default() -> Self {
        Self::GLOBAL_VALUE
    }
}

impl fmt::Display for Mode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "mode({}, {}, {}, {}, {})",
            self.locality, self.aliasing, self.linearity, self.portability, self.contention
        )
    }
}

/// Modal annotation on a struct field overriding how the enclosing struct's mode propagates into
/// that field (OxCaml modalities, POPL '25 / ICFP '26).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[repr(u8)]
pub enum FieldModality {
    /// Field inherits the enclosing struct's mode verbatim (default).
    #[default]
    Inherit = 0,
    /// `global_` field modality: field always holds a [`Locality::Global`] value even when the
    /// enclosing struct is [`Locality::Local`], so projecting the field yields a `Global` value
    /// without dragging it into the local region. Constructing the struct requires a `Global`
    /// initializer for this field.
    GlobalEscape = 1,
    /// `atomic` / contended-safe field modality: synchronized atomic access crosses [`Contention`]
    /// to [`Contention::Uncontended`] even when projected from a `Shared` or `Contended` parent.
    ContendedAtomic = 2,
}

impl FieldModality {
    /// Computes the mode of a field projected from an enclosing struct at `parent_mode`.
    #[inline]
    pub const fn project(self, parent_mode: Mode) -> Mode {
        match self {
            Self::Inherit => parent_mode,
            Self::GlobalEscape => parent_mode.with_locality(Locality::Global),
            Self::ContendedAtomic => parent_mode.with_contention(Contention::Uncontended),
        }
    }

    /// Checks whether an initializer of `(value_mode, value_kind)` is valid for a field with this
    /// modality inside a struct constructed at `struct_mode`.
    #[inline]
    pub const fn check_init(
        self,
        struct_mode: Mode,
        value_mode: Mode,
        value_kind: ModalKind,
    ) -> bool {
        // Initialization must justify every guarantee made by projection. Atomic access
        // synchronizes the slot, but cannot revoke existing aliases to its contents.
        value_kind.cross(value_mode).submode(self.project(struct_mode))
    }

    /// Canonical label for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Inherit => "inherit",
            Self::GlobalEscape => "global",
            Self::ContendedAtomic => "contended_atomic",
        }
    }
}

impl fmt::Display for FieldModality {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Monotone mode-crossing function `cross(m) = m ⊓ bound` attached to a type (OxCaml jkinds /
/// modal mode crossing, ICFP '24 / POPL '25 / ICFP '26).
///
/// An axis set to its bottom value (`Global`, `Portable`, `Many`, `Uncontended`, `Unique`) in
/// `bound` means values of this type freely cross that axis; an axis set to its top value blocks
/// crossing on that axis.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ModalKind {
    bound: Mode,
}

impl ModalKind {
    /// Plain-old-data / register value (`u32`, `f64`, `bool`, `char`, `()`, pure `Copy` tuples,
    /// arrays, and `#[blaze::pod]` structs without references or opaque handles):
    /// mode-crosses `Locality` (`Local -> Global`), `Portability` (`NonPortable -> Portable`),
    /// `Linearity` (`Once -> Many`), and `Contention` (`Contended/Shared -> Uncontended`).
    pub const POD_SCALAR: Self = Self {
        bound: Mode {
            locality: Locality::Global,
            aliasing: Aliasing::Aliased,
            linearity: Linearity::Many,
            portability: Portability::Portable,
            contention: Contention::Uncontended,
        },
    };

    /// Opaque integer-backed or nominal handle (`Fd(u32)`, `SlotId`, `#[blaze::handle]`,
    /// `#[blaze::capability]`, references `&'r T`): explicitly **blocks** `Locality`,
    /// `Portability`, `Linearity`, and `Contention` crossing. Opaque storage alone gives no
    /// proof that an explicitly single-use handle is duplicable.
    pub const OPAQUE_HANDLE: Self = Self::NON_CROSSING;

    /// Linear / immovable resource (`#[blaze::linear]`, `#[blaze::immovable]`): blocks crossing on
    /// **all five axes** (`Locality`, `Aliasing`, `Linearity`, `Portability`, `Contention`).
    pub const LINEAR_RESOURCE: Self = Self { bound: Mode::TOP };

    /// Most general conservative kind for unconstrained generic type parameters (`T`) or opaque
    /// types: blocks crossing on all axes.
    pub const NON_CROSSING: Self = Self { bound: Mode::TOP };

    /// Immutable region-borrowed value that is portable/uncontended once global, but blocks
    /// `Locality` crossing (cannot outlive its lexical region).
    pub const LOCAL_IMMUTABLE: Self = Self {
        bound: Mode {
            locality: Locality::Local,
            aliasing: Aliasing::Aliased,
            linearity: Linearity::Many,
            portability: Portability::Portable,
            contention: Contention::Uncontended,
        },
    };

    /// Constructs a [`ModalKind`] directly from its crossing bound [`Mode`].
    #[inline]
    pub const fn from_bound(bound: Mode) -> Self {
        Self { bound }
    }

    /// Underlying crossing bound [`Mode`].
    #[inline]
    pub const fn bound(self) -> Mode {
        self.bound
    }

    /// Applies this kind's monotone mode-crossing function (`mode ⊓ self.bound`).
    ///
    /// Guarantees:
    /// - Soundness (strengthening): `self.cross(m).submode(m)`
    /// - Monotonicity: `m1.submode(m2) => self.cross(m1).submode(self.cross(m2))`
    /// - Idempotence: `self.cross(self.cross(m)) == self.cross(m)`
    #[inline]
    pub const fn cross(self, mode: Mode) -> Mode {
        mode.meet(self.bound)
    }

    /// Combines two field/element kinds for a composite product type (tuple, struct, array, enum):
    /// the product crosses an axis iff *every* constituent crosses that axis (`b1 ⊔ b2`).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        Self { bound: self.bound.join(other.bound) }
    }

    /// Greatest lower bound of two modal kinds (`b1 ⊓ b2`).
    #[inline]
    pub const fn meet(self, other: Self) -> Self {
        Self { bound: self.bound.meet(other.bound) }
    }

    /// Adjusts a field's [`ModalKind`] for its [`FieldModality`] when computing the enclosing
    /// struct's [`ModalKind`]:
    /// - [`FieldModality::Inherit`]: unchanged.
    /// - [`FieldModality::GlobalEscape`]: field is guaranteed global at construction, so it does
    ///   not pin the enclosing struct to `Local`.
    /// - [`FieldModality::ContendedAtomic`]: synchronized atomic access crosses `Contention`.
    #[inline]
    pub const fn for_field(self, modality: FieldModality) -> Self {
        match modality {
            FieldModality::Inherit => self,
            FieldModality::GlobalEscape => {
                Self { bound: self.bound.with_locality(Locality::Global) }
            }
            FieldModality::ContendedAtomic => {
                Self { bound: self.bound.with_contention(Contention::Uncontended) }
            }
        }
    }

    /// Returns `true` iff values of this kind cross `Locality` (`Local -> Global`).
    #[inline]
    pub const fn crosses_locality(self) -> bool {
        matches!(self.bound.locality, Locality::Global)
    }

    /// Returns `true` iff values of this kind cross `Portability` (`NonPortable -> Portable`).
    #[inline]
    pub const fn crosses_portability(self) -> bool {
        matches!(self.bound.portability, Portability::Portable)
    }

    /// Returns `true` iff values of this kind cross `Linearity` (`Once -> Many`).
    #[inline]
    pub const fn crosses_linearity(self) -> bool {
        matches!(self.bound.linearity, Linearity::Many)
    }

    /// Returns `true` iff values of this kind cross `Contention` (`Contended -> Uncontended`).
    #[inline]
    pub const fn crosses_contention(self) -> bool {
        matches!(self.bound.contention, Contention::Uncontended)
    }

    /// Returns `true` iff values of this kind cross `Aliasing` (`Aliased -> Unique`).
    #[inline]
    pub const fn crosses_aliasing(self) -> bool {
        matches!(self.bound.aliasing, Aliasing::Unique)
    }

    /// Kind subsumption: `self` crosses at least every axis that `other` crosses.
    #[inline]
    pub const fn is_subkind_of(self, other: Self) -> bool {
        self.bound.submode(other.bound)
    }
}

impl fmt::Display for ModalKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "kind({})", self.bound)
    }
}

/// Specific modal axis that blocked a value from crossing a region exit or `actors.spawn` boundary.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum ModeCrossBlockReason {
    /// Value is `Locality::Local` and its [`ModalKind`] does not cross `Locality`
    /// (region-borrowed `T in tmp`, opaque handle `Fd(u32)`, or `#[blaze::linear]` resource).
    LocalDoesNotCross = 0,
    /// Value is `Portability::NonPortable` and its [`ModalKind`] does not cross `Portability`
    /// (cannot cross `actors.spawn` / thread isolation boundary).
    NonPortableDoesNotCross = 1,
    /// Value is `Contention::Contended` and its [`ModalKind`] does not cross `Contention`
    /// (cannot cross `actors.spawn` without synchronization).
    ContendedDoesNotCross = 2,
    /// Unsynchronized access cannot remain exclusive when another actor retains aliases.
    AliasedUncontended = 3,
}

impl fmt::Display for ModeCrossBlockReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::LocalDoesNotCross => {
                f.write_str("local value cannot cross out of lexical region (modal kind blocks locality crossing)")
            }
            Self::NonPortableDoesNotCross => {
                f.write_str("non-portable value cannot cross `actors.spawn` (modal kind blocks portability crossing)")
            }
            Self::ContendedDoesNotCross => {
                f.write_str("contended value cannot cross `actors.spawn` (modal kind blocks contention crossing)")
            }
            Self::AliasedUncontended => {
                f.write_str("aliased value cannot retain unsynchronized write access across actors")
            }
        }
    }
}

/// Verdict returned by [`can_escape_region`] and [`can_cross_actor_spawn`].
#[must_use]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ModeCrossVerdict {
    /// Value already satisfied the target modal boundary without needing mode crossing.
    AlreadyPermitted { effective: Mode },
    /// Value crossed one or more modal axes via its [`ModalKind`] (e.g. `POD_SCALAR` crossing
    /// `Local -> Global` out of `region tmp`).
    Crossed { from: Mode, to: Mode },
    /// Boundary crossing refused because the type's [`ModalKind`] blocks crossing the required axis.
    Rejected { mode: Mode, kind: ModalKind, reason: ModeCrossBlockReason },
}

impl ModeCrossVerdict {
    /// Returns `true` iff the value is permitted to cross the boundary (either directly or via
    /// mode crossing).
    #[inline]
    pub const fn is_allowed(self) -> bool {
        matches!(self, Self::AlreadyPermitted { .. } | Self::Crossed { .. })
    }

    /// Returns `true` iff the value succeeded specifically by crossing at least one modal axis.
    #[inline]
    pub const fn is_crossed(self) -> bool {
        matches!(self, Self::Crossed { .. })
    }

    /// Returns `true` iff the boundary crossing was rejected.
    #[inline]
    pub const fn is_rejected(self) -> bool {
        matches!(self, Self::Rejected { .. })
    }

    /// Resulting [`Mode`] after the boundary if permitted, or `None` if rejected.
    #[inline]
    pub const fn effective_mode(self) -> Option<Mode> {
        match self {
            Self::AlreadyPermitted { effective } => Some(effective),
            Self::Crossed { to, .. } => Some(to),
            Self::Rejected { .. } => None,
        }
    }

    /// Blocking reason if rejected, or `None` if permitted.
    #[inline]
    pub const fn rejection_reason(self) -> Option<ModeCrossBlockReason> {
        match self {
            Self::Rejected { reason, .. } => Some(reason),
            Self::AlreadyPermitted { .. } | Self::Crossed { .. } => None,
        }
    }
}

impl fmt::Display for ModeCrossVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::AlreadyPermitted { effective } => write!(f, "permitted ({effective})"),
            Self::Crossed { from, to } => write!(f, "mode-crossed ({from} -> {to})"),
            Self::Rejected { mode, kind, reason } => {
                write!(f, "rejected {mode} with {kind}: {reason}")
            }
        }
    }
}

/// Checks whether a value of `(mode, kind)` can escape a lexical `region tmp` block (`T in tmp -> T`).
///
/// - A value already at [`Locality::Global`] is permitted directly ([`ModeCrossVerdict::AlreadyPermitted`]).
/// - A [`Locality::Local`] value whose [`ModalKind`] crosses `Locality` (such as
///   [`ModalKind::POD_SCALAR`]) crosses `Local -> Global` cleanly ([`ModeCrossVerdict::Crossed`]).
/// - A [`Locality::Local`] value whose [`ModalKind`] blocks `Locality` (such as
///   [`ModalKind::OPAQUE_HANDLE`] or [`ModalKind::LINEAR_RESOURCE`]) is rejected with
///   [`ModeCrossBlockReason::LocalDoesNotCross`].
#[inline]
pub const fn can_escape_region(mode: Mode, kind: ModalKind) -> ModeCrossVerdict {
    let crossed = kind.cross(mode);
    if matches!(mode.locality, Locality::Global) {
        return ModeCrossVerdict::AlreadyPermitted { effective: crossed };
    }
    if matches!(crossed.locality, Locality::Global) {
        ModeCrossVerdict::Crossed { from: mode, to: crossed }
    } else {
        ModeCrossVerdict::Rejected {
            mode,
            kind,
            reason: ModeCrossBlockReason::LocalDoesNotCross,
        }
    }
}

/// Checks whether a value of `(mode, kind)` can cross an `actors.spawn` isolation boundary.
///
/// Crossing `actors.spawn` requires the post-crossing mode to be:
/// 1. [`Locality::Global`] (cannot reference caller's lexical `region tmp`),
/// 2. [`Portability::Portable`] (cannot capture non-portable handles or thread-local state), and
/// 3. immutable-shared, uniquely transferred, or safe to access without synchronization
///    by virtue of its kind (e.g. a copied scalar).
#[inline]
pub const fn can_cross_actor_spawn(mode: Mode, kind: ModalKind) -> ModeCrossVerdict {
    let crossed = kind.cross(mode);
    if !matches!(crossed.locality, Locality::Global) {
        return ModeCrossVerdict::Rejected {
            mode,
            kind,
            reason: ModeCrossBlockReason::LocalDoesNotCross,
        };
    }
    if !matches!(crossed.portability, Portability::Portable) {
        return ModeCrossVerdict::Rejected {
            mode,
            kind,
            reason: ModeCrossBlockReason::NonPortableDoesNotCross,
        };
    }
    if matches!(crossed.contention, Contention::Contended) {
        return ModeCrossVerdict::Rejected {
            mode,
            kind,
            reason: ModeCrossBlockReason::ContendedDoesNotCross,
        };
    }

    if matches!(crossed.contention, Contention::Uncontended)
        && matches!(crossed.aliasing, Aliasing::Aliased)
        && !kind.crosses_contention()
    {
        return ModeCrossVerdict::Rejected {
            mode,
            kind,
            reason: ModeCrossBlockReason::AliasedUncontended,
        };
    }

    let already_ok = matches!(mode.locality, Locality::Global)
        && matches!(mode.portability, Portability::Portable)
        && (matches!(mode.contention, Contention::Shared)
            || (matches!(mode.contention, Contention::Uncontended)
                && (matches!(mode.aliasing, Aliasing::Unique) || kind.crosses_contention())));
    if already_ok {
        ModeCrossVerdict::AlreadyPermitted { effective: crossed }
    } else {
        ModeCrossVerdict::Crossed { from: mode, to: crossed }
    }
}

/// Checks whether projecting a field with `(field_modality, field_kind)` from an enclosing struct
/// at `parent_mode` can escape a lexical `region tmp` block.
#[inline]
pub const fn can_project_field_escape_region(
    parent_mode: Mode,
    field_modality: FieldModality,
    field_kind: ModalKind,
) -> ModeCrossVerdict {
    let field_mode = field_modality.project(parent_mode);
    can_escape_region(field_mode, field_kind)
}

#[cfg(test)]
mod tests {
    use super::{
        Aliasing, Contention, FieldModality, Linearity, Locality, ModalKind, Mode,
        ModeCrossBlockReason, ModeCrossVerdict, Portability, can_cross_actor_spawn,
        can_escape_region, can_project_field_escape_region,
    };

    #[test]
    fn atomic_slot_cannot_launder_contention_of_a_handle() {
        let atomic = FieldModality::ContendedAtomic;
        let parent = Mode::GLOBAL_VALUE.with_contention(Contention::Contended);
        for contention in [Contention::Shared, Contention::Contended] {
            let value = Mode::GLOBAL_VALUE.with_contention(contention);
            assert!(!atomic.check_init(parent, value, ModalKind::OPAQUE_HANDLE));
            assert!(atomic.check_init(parent, value, ModalKind::POD_SCALAR));
        }
        assert!(atomic.check_init(parent, Mode::GLOBAL_VALUE, ModalKind::OPAQUE_HANDLE));
    }

    #[test]
    fn opaque_handle_keeps_single_use_across_region_exit_and_field_init() {
        let once = Mode::GLOBAL_VALUE.with_linearity(Linearity::Once);
        let kind = ModalKind::OPAQUE_HANDLE;
        assert_eq!(can_escape_region(once, kind).effective_mode(), Some(once));
        assert!(!FieldModality::Inherit.check_init(Mode::GLOBAL_VALUE, once, kind));
        assert!(FieldModality::Inherit.check_init(once, once, kind));
    }

    #[test]
    fn actor_transfer_preserves_exclusive_access() {
        let kind = ModalKind::OPAQUE_HANDLE;
        let aliased = Mode::GLOBAL_VALUE;
        assert_eq!(
            can_cross_actor_spawn(aliased, kind).rejection_reason(),
            Some(ModeCrossBlockReason::AliasedUncontended)
        );
        let unique = aliased.with_aliasing(Aliasing::Unique);
        let grants_uniqueness = ModalKind::from_bound(Mode::TOP.with_aliasing(Aliasing::Unique));
        assert_eq!(
            can_cross_actor_spawn(aliased, grants_uniqueness),
            ModeCrossVerdict::Crossed { from: aliased, to: unique }
        );
        let shared = aliased.with_contention(Contention::Shared);
        assert!(can_cross_actor_spawn(unique, kind).is_allowed());
        assert!(can_cross_actor_spawn(shared, kind).is_allowed());
        assert!(can_cross_actor_spawn(aliased, ModalKind::POD_SCALAR).is_allowed());
    }

    #[test]
    fn mode_lattice_submode_join_and_meet_laws() {
        let samples = [
            Mode::BOTTOM,
            Mode::GLOBAL_VALUE,
            Mode::LOCAL_VALUE,
            Mode::LINEAR_UNIQUE,
            Mode::LOCAL_LINEAR_UNIQUE,
            Mode::LOCAL_NONPORTABLE,
            Mode::TOP,
        ];

        for &a in &samples {
            assert!(a.submode(a), "reflexivity failed for {a}");
            assert!(Mode::BOTTOM.submode(a), "BOTTOM must be <= {a}");
            assert!(a.submode(Mode::TOP), "{a} must be <= TOP");
            assert_eq!(a.join(a), a);
            assert_eq!(a.meet(a), a);

            for &b in &samples {
                assert_eq!(a.join(b), b.join(a), "join commutativity");
                assert_eq!(a.meet(b), b.meet(a), "meet commutativity");
                assert!(a.submode(a.join(b)));
                assert!(b.submode(a.join(b)));
                assert!(a.meet(b).submode(a));
                assert!(a.meet(b).submode(b));
                if a.submode(b) && b.submode(a) {
                    assert_eq!(a, b, "antisymmetry");
                }
            }
        }

        // Exact axis ordering checks.
        assert!(Locality::Global.submode(Locality::Local));
        assert!(!Locality::Local.submode(Locality::Global));
        assert!(Aliasing::Unique.submode(Aliasing::Aliased));
        assert!(!Aliasing::Aliased.submode(Aliasing::Unique));
        assert!(Linearity::Many.submode(Linearity::Once));
        assert!(!Linearity::Once.submode(Linearity::Many));
        assert!(Portability::Portable.submode(Portability::NonPortable));
        assert!(!Portability::NonPortable.submode(Portability::Portable));
        assert!(Contention::Uncontended.submode(Contention::Shared));
        assert!(Contention::Shared.submode(Contention::Contended));
        assert!(Contention::Uncontended.submode(Contention::Contended));
        assert!(!Contention::Contended.submode(Contention::Shared));
    }

    #[test]
    fn pod_scalar_and_tuple_auto_cross_out_of_region_while_opaque_and_linear_are_rejected() {
        // POD scalar (`u32`, `f64`, `bool`) crosses `Local -> Global` cleanly.
        let v_u32 = can_escape_region(Mode::LOCAL_VALUE, ModalKind::POD_SCALAR);
        assert!(v_u32.is_allowed());
        assert!(v_u32.is_crossed());
        assert_eq!(
            v_u32.effective_mode().map(|m| m.locality),
            Some(Locality::Global)
        );

        // Pure POD tuple `(u32, f64)` = `POD_SCALAR.join(POD_SCALAR)` also crosses cleanly.
        let pod_tuple_kind = ModalKind::POD_SCALAR.join(ModalKind::POD_SCALAR);
        assert_eq!(pod_tuple_kind, ModalKind::POD_SCALAR);
        assert!(can_escape_region(Mode::LOCAL_VALUE, pod_tuple_kind).is_crossed());

        // Opaque handle `Fd(u32)` / `SlotId` blocks Locality crossing -> REJECTED!
        let v_fd = can_escape_region(Mode::LOCAL_VALUE, ModalKind::OPAQUE_HANDLE);
        assert!(v_fd.is_rejected());
        assert_eq!(v_fd.rejection_reason(), Some(ModeCrossBlockReason::LocalDoesNotCross));

        // Tuple containing an opaque handle `(u32, Fd)` blocks Locality crossing -> REJECTED!
        let mixed_tuple_kind = ModalKind::POD_SCALAR.join(ModalKind::OPAQUE_HANDLE);
        assert!(!mixed_tuple_kind.crosses_locality());
        assert!(!mixed_tuple_kind.crosses_portability());
        assert_eq!(
            can_escape_region(Mode::LOCAL_VALUE, mixed_tuple_kind).rejection_reason(),
            Some(ModeCrossBlockReason::LocalDoesNotCross)
        );

        // Linear resource `#[blaze::linear]` allocated in `region tmp` blocks Locality -> REJECTED!
        let v_lin_region =
            can_escape_region(Mode::LOCAL_LINEAR_UNIQUE, ModalKind::LINEAR_RESOURCE);
        assert!(v_lin_region.is_rejected());
        assert_eq!(
            v_lin_region.rejection_reason(),
            Some(ModeCrossBlockReason::LocalDoesNotCross)
        );
    }

    #[test]
    fn actor_spawn_crossing_accepts_pod_and_rejects_opaque_nonportable_and_linear() {
        // POD crosses even from `LOCAL_NONPORTABLE` or `TOP` because POD crosses all 4 axes.
        let v_pod = can_cross_actor_spawn(Mode::TOP, ModalKind::POD_SCALAR);
        assert!(v_pod.is_allowed());
        assert!(v_pod.is_crossed());
        assert_eq!(
            v_pod.effective_mode(),
            Some(Mode::GLOBAL_VALUE)
        );

        // Local opaque handle rejected for locality.
        let v_local_fd = can_cross_actor_spawn(Mode::LOCAL_VALUE, ModalKind::OPAQUE_HANDLE);
        assert_eq!(
            v_local_fd.rejection_reason(),
            Some(ModeCrossBlockReason::LocalDoesNotCross)
        );

        // Global non-portable opaque handle rejected for portability.
        let non_portable_global = Mode::GLOBAL_VALUE.with_portability(Portability::NonPortable);
        let v_np_fd = can_cross_actor_spawn(non_portable_global, ModalKind::OPAQUE_HANDLE);
        assert_eq!(
            v_np_fd.rejection_reason(),
            Some(ModeCrossBlockReason::NonPortableDoesNotCross)
        );

        // Linear unique resource (`NonPortable`) rejected across `actors.spawn`.
        let v_lin = can_cross_actor_spawn(Mode::LINEAR_UNIQUE, ModalKind::LINEAR_RESOURCE);
        assert_eq!(
            v_lin.rejection_reason(),
            Some(ModeCrossBlockReason::NonPortableDoesNotCross)
        );

        // Global portable contended opaque handle rejected for contention.
        let contended_global = Mode::GLOBAL_VALUE.with_contention(Contention::Contended);
        let v_cont = can_cross_actor_spawn(contended_global, ModalKind::OPAQUE_HANDLE);
        assert_eq!(
            v_cont.rejection_reason(),
            Some(ModeCrossBlockReason::ContendedDoesNotCross)
        );
    }

    #[test]
    fn field_modality_global_escape_preserves_global_handle_inside_local_struct() {
        // A `local` struct `LocalFrameCtx` has two opaque handle fields:
        // - `scratch_fd: Fd` (`FieldModality::Inherit`) -> dragged into `Local`, cannot escape.
        // - `global_sock: Fd` (`FieldModality::GlobalEscape`) -> stays `Global`, escapes cleanly!
        let local_struct_mode = Mode::LOCAL_VALUE;

        let inherited_mode = local_struct_mode.apply_field_modality(FieldModality::Inherit);
        assert_eq!(inherited_mode.locality, Locality::Local);
        assert_eq!(
            can_project_field_escape_region(
                local_struct_mode,
                FieldModality::Inherit,
                ModalKind::OPAQUE_HANDLE,
            )
            .rejection_reason(),
            Some(ModeCrossBlockReason::LocalDoesNotCross)
        );

        let escaped_mode = local_struct_mode.apply_field_modality(FieldModality::GlobalEscape);
        assert_eq!(escaped_mode.locality, Locality::Global);
        let verdict = can_project_field_escape_region(
            local_struct_mode,
            FieldModality::GlobalEscape,
            ModalKind::OPAQUE_HANDLE,
        );
        assert!(verdict.is_allowed());
        assert!(!verdict.is_crossed(), "field is already Global via GlobalEscape");

        // Construction soundness: cannot smuggle a `Local` opaque handle into a `GlobalEscape` field,
        // while a `Global` handle or a mode-crossing `Local` POD value is accepted.
        assert!(!FieldModality::GlobalEscape.check_init(
            local_struct_mode,
            Mode::LOCAL_VALUE,
            ModalKind::OPAQUE_HANDLE,
        ));
        assert!(FieldModality::GlobalEscape.check_init(
            local_struct_mode,
            Mode::GLOBAL_VALUE,
            ModalKind::OPAQUE_HANDLE,
        ));
        assert!(FieldModality::GlobalEscape.check_init(
            local_struct_mode,
            Mode::LOCAL_VALUE,
            ModalKind::POD_SCALAR,
        ));

        // `ContendedAtomic` exposes uncontended access on a contended parent struct.
        let contended_parent = Mode::GLOBAL_VALUE.with_contention(Contention::Contended);
        let atomic_mode = contended_parent.apply_field_modality(FieldModality::ContendedAtomic);
        assert_eq!(atomic_mode.contention, Contention::Uncontended);
        assert!(
            ModalKind::OPAQUE_HANDLE
                .for_field(FieldModality::ContendedAtomic)
                .crosses_contention()
        );
    }

    #[test]
    fn modal_kind_cross_is_monotone_idempotent_and_distributive() {
        let kinds = [
            ModalKind::POD_SCALAR,
            ModalKind::LOCAL_IMMUTABLE,
            ModalKind::OPAQUE_HANDLE,
            ModalKind::LINEAR_RESOURCE,
        ];
        let modes = [
            Mode::BOTTOM,
            Mode::GLOBAL_VALUE,
            Mode::LOCAL_VALUE,
            Mode::LINEAR_UNIQUE,
            Mode::LOCAL_LINEAR_UNIQUE,
            Mode::TOP,
        ];

        for &k in &kinds {
            for &m in &modes {
                let c = k.cross(m);
                // Strengthening & idempotence.
                assert!(c.submode(m));
                assert_eq!(k.cross(c), c);
                // Monotonicity.
                for &m2 in &modes {
                    if m.submode(m2) {
                        assert!(k.cross(m).submode(k.cross(m2)));
                    }
                }
            }
            // Product distributivity: (k1 ⊔ k2).cross(m) == k1.cross(m) ⊔ k2.cross(m).
            for &k2 in &kinds {
                for &m in &modes {
                    assert_eq!(k.join(k2).cross(m), k.cross(m).join(k2.cross(m)));
                }
            }
        }
    }
}
