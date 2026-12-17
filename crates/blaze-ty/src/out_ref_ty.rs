//! Definite-initialization types for `&out T` and `&out [T]` (`blaze-ty::out_ref_ty`).
//!
//! Models write-only uninitialized output references at the type level:
//!
//! - [`OutRefTy`]: `&out T` ([`OutRefTy::Single`]) or `&out [T]` ([`OutRefTy::Slice`]).
//! - [`FieldInitMask`]: 128-bit per-field initialization bitmask for piecewise `&out Struct` /
//!   tuple initialization (up to [`MAX_TRACKED_FIELDS`] fields).
//! - [`InitState`]: per-path initialization state (`Uninit`, `Init`, `PartialSlice`,
//!   `PartialFields`, `MovedOut`).
//! - [`OutRefError`] & [`InitPathVerdict`]: typed definite-init diagnostics and path verdicts.
//! - [`PlacementKind`] & [`PlacementProof`]: Rule-74 (`verify-once`) sealed witness certifying
//!   zero-copy direct-slot placement into a verified `&out` destination.
//! - [`join_states`]: linear definite-init branch join (no hidden drop flags: branches must agree
//!   on whether an `&out` target holds a live value).
//! - [`UnwindDropPlan`]: exact cleanup plan for an unwind edge so partially or fully initialized
//!   `&out` targets never leak when a callee unwinds before returning to its caller.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_int::Cast;

use crate::ids::Ty;

/// Type of a write-only output reference parameter (`&out T` or `&out [T]`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum OutRefTy {
    /// `&out T`: a single uninitialized slot of type `T`.
    Single(Ty),
    /// `&out [T]`: an uninitialized slice whose elements have type `T`.
    Slice(Ty),
}

impl OutRefTy {
    /// The underlying value/element type `T`.
    #[inline]
    pub const fn elem_ty(self) -> Ty {
        match self {
            OutRefTy::Single(ty) | OutRefTy::Slice(ty) => ty,
        }
    }

    /// Returns `true` iff this is a single-slot `&out T`.
    #[inline]
    pub const fn is_single(self) -> bool {
        matches!(self, OutRefTy::Single(_))
    }

    /// Returns `true` iff this is a slice `&out [T]`.
    #[inline]
    pub const fn is_slice(self) -> bool {
        matches!(self, OutRefTy::Slice(_))
    }

    /// The entry initialization state for an `&out` parameter.
    #[inline]
    pub const fn entry_state(self) -> InitState {
        InitState::Uninit
    }

    /// Extracts an [`OutRefTy`] from an interned [`Ty`] if it is `TyKind::OutRef(_, inner)`.
    ///
    /// `&out [T]` becomes [`OutRefTy::Slice`]; any other `&out T` becomes [`OutRefTy::Single`].
    pub fn from_ty(tys: &crate::Tys<'_>, ty: Ty) -> Option<Self> {
        let crate::TyKind::OutRef(_, inner) = tys.ty_kind(ty) else {
            return None;
        };
        Some(if let crate::TyKind::Slice(elem) = tys.ty_kind(inner) {
            OutRefTy::Slice(elem)
        } else {
            OutRefTy::Single(inner)
        })
    }

    /// Interns this [`OutRefTy`] back into `tys` at lifetime `region`.
    pub fn to_ty(self, tys: &mut crate::Tys<'_>, region: crate::Region) -> Ty {
        let inner = match self {
            OutRefTy::Single(t) => t,
            OutRefTy::Slice(elem) => tys.slice(elem),
        };
        tys.out_ref(region, inner)
    }
}

impl fmt::Display for OutRefTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OutRefTy::Single(ty) => write!(f, "&out ty#{}", ty.index()),
            OutRefTy::Slice(ty) => write!(f, "&out [ty#{}]", ty.index()),
        }
    }
}

/// Maximum number of struct/tuple fields tracked bitwise by [`FieldInitMask`].
pub const MAX_TRACKED_FIELDS: u8 = 128;

#[inline]
const fn full_field_bits(field_count: u8) -> u128 {
    if field_count == 0 {
        0
    } else if field_count >= MAX_TRACKED_FIELDS {
        u128::MAX
    } else {
        (1u128 << field_count) - 1
    }
}

/// Bitwise per-field initialization tracker for piecewise `&out Struct` / `&out Tuple`
/// initialization (supports `0..=128` fields with zero heap allocation).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FieldInitMask {
    bits: u128,
    field_count: u8,
}

impl FieldInitMask {
    /// Creates an empty mask (all `field_count` fields uninitialized), or `None` if
    /// `field_count > MAX_TRACKED_FIELDS`.
    #[inline]
    pub const fn empty(field_count: u8) -> Option<Self> {
        if field_count > MAX_TRACKED_FIELDS {
            None
        } else {
            Some(Self { bits: 0, field_count })
        }
    }

    /// Creates a full mask (all `field_count` fields initialized), or `None` if
    /// `field_count > MAX_TRACKED_FIELDS`.
    #[inline]
    pub const fn all(field_count: u8) -> Option<Self> {
        if field_count > MAX_TRACKED_FIELDS {
            None
        } else {
            Some(Self { bits: full_field_bits(field_count), field_count })
        }
    }

    /// Total number of tracked fields in the struct/tuple.
    #[inline]
    pub const fn field_count(self) -> u8 {
        self.field_count
    }

    /// Raw 128-bit mask of initialized fields (bit `i` = field `i`).
    #[inline]
    pub const fn raw_bits(self) -> u128 {
        self.bits
    }

    /// Number of currently initialized fields.
    #[inline]
    pub const fn initialized_count(self) -> u32 {
        self.bits.count_ones()
    }

    /// Returns `true` iff zero fields are currently initialized.
    #[inline]
    pub const fn is_empty(self) -> bool {
        self.bits == 0
    }

    /// Returns `true` iff every tracked field `0..field_count` is initialized.
    #[inline]
    pub const fn is_full(self) -> bool {
        self.field_count > 0 && self.bits == full_field_bits(self.field_count)
    }

    /// Returns `true` iff field `field` is within bounds and currently initialized.
    #[inline]
    pub const fn is_field_init(self, field: u8) -> bool {
        field < self.field_count && (self.bits & (1u128 << field)) != 0
    }

    /// Marks field `field` as initialized; refuses out-of-range or already-initialized fields
    /// with [`OutRefError::DoubleInitWithoutDrop`].
    #[inline]
    pub const fn set_field(self, field: u8) -> Result<Self, OutRefError> {
        if field >= self.field_count {
            return Err(OutRefError::DoubleInitWithoutDrop);
        }
        let bit = 1u128 << field;
        if (self.bits & bit) != 0 {
            return Err(OutRefError::DoubleInitWithoutDrop);
        }
        Ok(Self { bits: self.bits | bit, field_count: self.field_count })
    }

    /// Marks an initialized field `field` as moved-out/uninitialized; refuses uninitialized or
    /// out-of-range fields with [`OutRefError::ReadBeforeInit`].
    #[inline]
    pub const fn clear_field(self, field: u8) -> Result<Self, OutRefError> {
        if field >= self.field_count {
            return Err(OutRefError::ReadBeforeInit);
        }
        let bit = 1u128 << field;
        if (self.bits & bit) == 0 {
            return Err(OutRefError::ReadBeforeInit);
        }
        Ok(Self { bits: self.bits & !bit, field_count: self.field_count })
    }

    /// Returns the lowest-indexed field that is still uninitialized, or `None` if all fields are
    /// initialized.
    #[inline]
    pub const fn first_uninit_field(self) -> Option<u8> {
        let missing = full_field_bits(self.field_count) & !self.bits;
        if missing == 0 {
            None
        } else {
            let tz = missing.trailing_zeros();
            if tz < 128 { Some(tz.to_le_bytes()[0]) } else { None }
        }
    }

    /// Returns an iterator yielding initialized field indices in ascending declaration order.
    #[inline]
    pub const fn iter_initialized(self) -> FieldInitIter {
        FieldInitIter { remaining: self.bits }
    }
}

/// Ascending iterator over initialized field indices in a [`FieldInitMask`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldInitIter {
    remaining: u128,
}

impl Iterator for FieldInitIter {
    type Item = u8;

    #[inline]
    fn next(&mut self) -> Option<u8> {
        if self.remaining == 0 {
            return None;
        }
        let tz = self.remaining.trailing_zeros();
        // The mask is a nonzero u128, so its lowest set bit lies in 0..128.
        let idx = Cast::<u32, u8>::truncate(tz);
        self.remaining &= self.remaining - 1;
        Some(idx)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = Cast::<u32, usize>::widen(self.remaining.count_ones());
        (n, Some(n))
    }
}

impl ExactSizeIterator for FieldInitIter {}

/// Kind of proven zero-copy `&out` placement witnessed by [`PlacementProof`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PlacementKind {
    /// Whole-slot direct placement (`*dst = expr` or forwarding `&out dst` to a callee).
    WholeSlot,
    /// Piecewise field-by-field placement into a struct/tuple `&out T` (all `field_count` fields
    /// proven initialized once each via [`FieldInitMask`]).
    PiecewiseFields { field_count: u8 },
    /// Slice placement (`&out [T]`).
    Slice,
}

/// Rule-74 (`verify-once`) sealed witness proving that an `&out` target has passed
/// definite-initialization verification (`InitState::Init`) and may be lowered directly into its
/// caller-provided destination slot with zero intermediate stack copy.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PlacementProof {
    elem_ty: Ty,
    kind: PlacementKind,
    _sealed: (),
}

impl PlacementProof {
    /// Certifies a whole-slot or slice `&out` placement once `final_state` reaches
    /// [`InitState::Init`].
    #[inline]
    pub const fn certify(ty: OutRefTy, final_state: InitState) -> Result<Self, OutRefError> {
        match check_exit_state(ty, final_state) {
            InitPathVerdict::DefinitelyInit => Ok(Self {
                elem_ty: ty.elem_ty(),
                kind: if ty.is_slice() { PlacementKind::Slice } else { PlacementKind::WholeSlot },
                _sealed: (),
            }),
            InitPathVerdict::InProgress(_) => Err(OutRefError::NotInitializedOnExit),
            InitPathVerdict::Rejected(err) => Err(err),
        }
    }

    /// Certifies a piecewise field-by-field `&out Struct` / `&out Tuple` placement once every
    /// bit in `mask` is initialized (`mask.is_full()`).
    #[inline]
    pub const fn certify_piecewise(ty: OutRefTy, mask: FieldInitMask) -> Result<Self, OutRefError> {
        if !ty.is_single() {
            return Err(OutRefError::PartialSliceUninitOnExit);
        }
        if !mask.is_full() {
            return Err(OutRefError::NotInitializedOnExit);
        }
        Ok(Self {
            elem_ty: ty.elem_ty(),
            kind: PlacementKind::PiecewiseFields { field_count: mask.field_count() },
            _sealed: (),
        })
    }

    /// The target value/element type proven placed directly into the destination slot.
    #[inline]
    pub const fn elem_ty(self) -> Ty {
        self.elem_ty
    }

    /// How the destination slot was proven initialized.
    #[inline]
    pub const fn kind(self) -> PlacementKind {
        self.kind
    }

    /// Returns `true` iff this proof certifies piecewise field-by-field initialization.
    #[inline]
    pub const fn is_piecewise(self) -> bool {
        matches!(self.kind, PlacementKind::PiecewiseFields { .. })
    }

    /// Always `true` for a minted [`PlacementProof`]: downstream lowering may write directly into
    /// the `&out` destination slot without allocating an intermediate stack copy.
    #[inline]
    pub const fn allows_direct_slot_lowering(self) -> bool {
        true
    }
}

/// Initialization state of an `&out T` or `&out [T]` place along one control-flow path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum InitState {
    /// No elements have been initialized yet.
    Uninit,
    /// The single slot or entire slice is definitely initialized.
    Init,
    /// An `&out [T]` slice whose prefix `[0..initialized_prefix]` is definitely initialized and
    /// whose remaining tail is still uninitialized.
    PartialSlice { initialized_prefix: u32 },
    /// An `&out Struct` / `&out Tuple` whose strict subset of fields in the mask is definitely
    /// initialized while the remaining fields are still uninitialized.
    PartialFields(FieldInitMask),
    /// Previously initialized, then moved out; must be re-initialized before normal exit.
    MovedOut,
}

impl InitState {
    const fn fits_target(self, ty: OutRefTy) -> bool {
        match self {
            Self::PartialFields(_) => ty.is_single(),
            Self::PartialSlice { .. } => ty.is_slice(),
            Self::Init | Self::MovedOut | Self::Uninit => true,
        }
    }

    /// Returns `true` iff the place is definitely fully initialized and readable.
    #[inline]
    pub const fn is_init(self) -> bool {
        matches!(self, InitState::Init)
    }

    /// Returns `true` iff the place currently owns no live initialized values.
    #[inline]
    pub const fn is_unoccupied(self) -> bool {
        match self {
            InitState::Uninit | InitState::MovedOut => true,
            InitState::PartialSlice { initialized_prefix } => initialized_prefix == 0,
            InitState::PartialFields(mask) => mask.is_empty(),
            InitState::Init => false,
        }
    }

    /// Canonicalizes empty partial states to `Uninit` and full [`FieldInitMask`]s to `Init`.
    #[inline]
    pub const fn normalize(self) -> Self {
        match self {
            InitState::PartialSlice { initialized_prefix: 0 } => InitState::Uninit,
            InitState::PartialFields(mask) => {
                if mask.is_full() {
                    InitState::Init
                } else if mask.is_empty() {
                    InitState::Uninit
                } else {
                    InitState::PartialFields(mask)
                }
            }
            InitState::Init | InitState::Uninit | InitState::MovedOut
            | InitState::PartialSlice { .. } => self,
        }
    }
}

impl fmt::Display for InitState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            InitState::Uninit => f.write_str("uninit"),
            InitState::Init => f.write_str("init"),
            InitState::PartialSlice { initialized_prefix } => {
                write!(f, "partial-slice({initialized_prefix})")
            }
            InitState::PartialFields(_) => f.write_str("partial-fields"),
            InitState::MovedOut => f.write_str("moved-out"),
        }
    }
}

/// Typed definite-initialization errors for `&out T` and `&out [T]`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum OutRefError {
    /// An `&out` parameter was not definitely initialized on normal exit (or disagreed across a
    /// linear branch join).
    NotInitializedOnExit,
    /// Attempted to read or borrow an `&out` place before it was definitely initialized.
    ReadBeforeInit,
    /// Attempted to initialize an `&out` place that is already initialized without dropping or
    /// moving out first.
    DoubleInitWithoutDrop,
    /// An `&out [T]` slice was only partially initialized on exit or had mismatched initialized
    /// prefix lengths across a branch join.
    PartialSliceUninitOnExit,
    /// Attempted to let an `&out` reference escape (store/capture/return) while still uninitialized.
    EscapesUninit,
}

impl fmt::Display for OutRefError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OutRefError::NotInitializedOnExit => {
                f.write_str("&out parameter is not definitely initialized on all exit paths")
            }
            OutRefError::ReadBeforeInit => {
                f.write_str("cannot read or borrow &out parameter before definite initialization")
            }
            OutRefError::DoubleInitWithoutDrop => {
                f.write_str("cannot re-initialize &out parameter that is already initialized without dropping or moving out")
            }
            OutRefError::PartialSliceUninitOnExit => {
                f.write_str("&out slice has an uninitialized tail on exit or mismatched prefix across branches")
            }
            OutRefError::EscapesUninit => {
                f.write_str("&out parameter cannot escape before it is definitely initialized")
            }
        }
    }
}

/// Verdict for a single initialization transition, join, or exit check.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum InitPathVerdict {
    /// The place is definitely initialized (`InitState::Init`).
    DefinitelyInit,
    /// The transition succeeded and leaves the place in `state` (not yet fully initialized).
    InProgress(InitState),
    /// The path violated definite-initialization rules.
    Rejected(OutRefError),
}

blaze_own::enum_from!(InitPathVerdict {
    Rejected(OutRefError),
});

impl InitPathVerdict {
    /// Returns `true` iff this verdict proves full initialization.
    #[inline]
    pub const fn is_definitely_init(self) -> bool {
        matches!(self, InitPathVerdict::DefinitelyInit)
    }

    /// Returns the error if this verdict was rejected.
    #[inline]
    pub const fn error(self) -> Option<OutRefError> {
        match self {
            InitPathVerdict::Rejected(err) => Some(err),
            InitPathVerdict::DefinitelyInit | InitPathVerdict::InProgress(_) => None,
        }
    }
}

/// Cleanup action required on an unwind edge for one `&out` parameter.
///
/// Because the caller still considers the backing storage uninitialized until normal return,
/// any callee unwind must drop whatever the callee has already written into the `&out` target.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum UnwindDropPlan {
    /// Nothing has been initialized (or the value was moved out): no drop needed on unwind.
    None,
    /// `&out T` is currently `Init`: drop the single initialized `T` on unwind.
    DropSingle { elem_ty: Ty },
    /// `&out [T]` has `count > 0` initialized prefix elements: drop `[0..count]` on unwind.
    DropSlicePrefix { elem_ty: Ty, count: u32 },
    /// `&out Struct` / `&out Tuple` has a strict subset of fields initialized: drop ONLY the
    /// fields whose bit is set in `mask` on unwind (never uninitialized fields!).
    DropFields { elem_ty: Ty, mask: FieldInitMask },
    /// `&out [T]` is fully `Init`: drop every element in the slice on unwind.
    DropWholeSlice { elem_ty: Ty },
}

impl UnwindDropPlan {
    /// Computes the exact unwind cleanup plan for `ty` in `state`.
    #[inline]
    pub const fn for_state(ty: OutRefTy, state: InitState) -> Self {
        // Normalizing a full field mask would otherwise authorize dropping an entire slice.
        assert!(state.fits_target(ty), "incompatible &out state for unwind cleanup");
        match (ty, state.normalize()) {
            (_, InitState::Uninit | InitState::MovedOut) => UnwindDropPlan::None,
            (OutRefTy::Single(elem_ty), InitState::Init) => UnwindDropPlan::DropSingle { elem_ty },
            (OutRefTy::Slice(elem_ty), InitState::Init) => {
                UnwindDropPlan::DropWholeSlice { elem_ty }
            }
            (OutRefTy::Slice(elem_ty), InitState::PartialSlice { initialized_prefix }) => {
                UnwindDropPlan::DropSlicePrefix { elem_ty, count: initialized_prefix }
            }
            (OutRefTy::Single(elem_ty), InitState::PartialFields(mask)) => {
                UnwindDropPlan::DropFields { elem_ty, mask }
            }
            (OutRefTy::Single(_), InitState::PartialSlice { .. })
            | (OutRefTy::Slice(_), InitState::PartialFields(_)) => {
                panic!("incompatible &out state for unwind cleanup")
            }
        }
    }

    /// Returns `true` iff unwinding in this state requires running drop glue.
    #[inline]
    pub const fn needs_drop(self) -> bool {
        !matches!(self, UnwindDropPlan::None)
    }

    /// Returns the number of initialized slice elements to drop if this is a partial-slice plan.
    #[inline]
    pub const fn slice_prefix_len(self) -> Option<u32> {
        match self {
            UnwindDropPlan::DropSlicePrefix { count, .. } => Some(count),
            UnwindDropPlan::None
            | UnwindDropPlan::DropSingle { .. }
            | UnwindDropPlan::DropFields { .. }
            | UnwindDropPlan::DropWholeSlice { .. } => None,
        }
    }

    /// Returns the bitmask of initialized fields to drop if this is a partial-fields plan.
    #[inline]
    pub const fn field_mask(self) -> Option<FieldInitMask> {
        match self {
            UnwindDropPlan::DropFields { mask, .. } => Some(mask),
            UnwindDropPlan::None
            | UnwindDropPlan::DropSingle { .. }
            | UnwindDropPlan::DropSlicePrefix { .. }
            | UnwindDropPlan::DropWholeSlice { .. } => None,
        }
    }
}

/// Linear definite-initialization join for two converging control-flow branches (`if`/`else`,
/// `match` arms).
///
/// Unlike ambient Rust locals, `&out` references carry no hidden runtime drop flags: both branches
/// must agree on whether a live value (or the same slice prefix length / field initialization mask)
/// has been written.
///
/// - `(Init, Init)` -> `Ok(Init)`
/// - `(Uninit | MovedOut, Uninit | MovedOut)` -> `Ok(MovedOut)` if both `MovedOut`, else `Ok(Uninit)`
/// - `(PartialSlice { n }, PartialSlice { n })` -> `Ok(PartialSlice { n })` (or `Uninit` when `n == 0`)
/// - `(PartialFields(m), PartialFields(m))` -> `Ok(PartialFields(m))`
/// - One branch `Init` and the other `Uninit`/`MovedOut` -> `Err(OutRefError::NotInitializedOnExit)`
/// - Any mismatched `PartialFields` combination -> `Err(OutRefError::NotInitializedOnExit)`
/// - Any mismatched `PartialSlice` combination -> `Err(OutRefError::PartialSliceUninitOnExit)`
pub const fn join_states(lhs: InitState, rhs: InitState) -> Result<InitState, OutRefError> {
    if let (InitState::PartialFields(a), InitState::PartialFields(b)) = (lhs, rhs) {
        if a.field_count() != b.field_count() {
            return Err(OutRefError::NotInitializedOnExit);
        }
    }
    match (lhs.normalize(), rhs.normalize()) {
        (InitState::Init, InitState::Init) => Ok(InitState::Init),
        (InitState::Uninit, InitState::Uninit) => Ok(InitState::Uninit),
        (InitState::MovedOut, InitState::MovedOut) => Ok(InitState::MovedOut),
        (InitState::Uninit, InitState::MovedOut) | (InitState::MovedOut, InitState::Uninit) => {
            Ok(InitState::Uninit)
        }
        (
            InitState::PartialSlice { initialized_prefix: a },
            InitState::PartialSlice { initialized_prefix: b },
        ) => {
            if a == b {
                Ok(InitState::PartialSlice { initialized_prefix: a })
            } else {
                Err(OutRefError::PartialSliceUninitOnExit)
            }
        }
        (InitState::PartialFields(a), InitState::PartialFields(b)) => {
            if a.raw_bits() == b.raw_bits() {
                Ok(InitState::PartialFields(a))
            } else {
                Err(OutRefError::NotInitializedOnExit)
            }
        }
        (InitState::PartialSlice { .. }, _) | (_, InitState::PartialSlice { .. }) => {
            Err(OutRefError::PartialSliceUninitOnExit)
        }
        (InitState::PartialFields(_), _) | (_, InitState::PartialFields(_)) => {
            Err(OutRefError::NotInitializedOnExit)
        }
        (InitState::Init, InitState::Uninit | InitState::MovedOut)
        | (InitState::Uninit | InitState::MovedOut, InitState::Init) => {
            Err(OutRefError::NotInitializedOnExit)
        }
    }
}

/// Checks a full write into an `&out T` or `&out [T]` place.
///
/// Writing into an already-initialized slot (or a non-empty partial slice / partial fields)
/// without first dropping or moving out is refused with [`OutRefError::DoubleInitWithoutDrop`].
pub const fn transition_write_full(state: InitState) -> Result<InitState, OutRefError> {
    match state.normalize() {
        InitState::Uninit | InitState::MovedOut => Ok(InitState::Init),
        InitState::Init | InitState::PartialSlice { .. } | InitState::PartialFields(_) => {
            Err(OutRefError::DoubleInitWithoutDrop)
        }
    }
}

/// Checks a Rust-level assignment `*dst = val` into an `&out T` or `&out [T]` place.
///
/// - In `Uninit` or `MovedOut`: performs a raw initializing write (`-> Init`, no drop of garbage).
/// - In `Init`: performs a drop-and-overwrite on the promoted `&mut T` view (`-> Init`).
/// - In `PartialSlice` or `PartialFields`: refused with [`OutRefError::DoubleInitWithoutDrop`].
pub const fn transition_assign(state: InitState) -> Result<InitState, OutRefError> {
    match state.normalize() {
        InitState::Uninit | InitState::MovedOut | InitState::Init => Ok(InitState::Init),
        InitState::PartialSlice { .. } | InitState::PartialFields(_) => {
            Err(OutRefError::DoubleInitWithoutDrop)
        }
    }
}

/// Checks piecewise initialization of field `field` (of `field_count` total fields) on an
/// `&out Struct` / `&out Tuple`.
///
/// - Refuses slices, out-of-range fields, or double-initialization of an already-initialized field
///   with [`OutRefError::DoubleInitWithoutDrop`].
/// - Automatically promotes to [`InitState::Init`] as soon as the last uninitialized field bit is
///   set.
pub const fn transition_write_field(
    ty: OutRefTy,
    state: InitState,
    field: u8,
    field_count: u8,
) -> Result<InitState, OutRefError> {
    if !ty.is_single() || field_count == 0 || field >= field_count || field_count > MAX_TRACKED_FIELDS {
        return Err(OutRefError::DoubleInitWithoutDrop);
    }
    match state {
        InitState::Uninit | InitState::MovedOut => {
            let Some(empty) = FieldInitMask::empty(field_count) else {
                return Err(OutRefError::DoubleInitWithoutDrop);
            };
            match empty.set_field(field) {
                Ok(next) => Ok(InitState::PartialFields(next).normalize()),
                Err(err) => Err(err),
            }
        }
        InitState::PartialFields(mask) => {
            if mask.field_count() != field_count {
                return Err(OutRefError::DoubleInitWithoutDrop);
            }
            match mask.set_field(field) {
                Ok(next) => Ok(InitState::PartialFields(next).normalize()),
                Err(err) => Err(err),
            }
        }
        InitState::Init | InitState::PartialSlice { .. } => Err(OutRefError::DoubleInitWithoutDrop),
    }
}

/// Checks a Rust-level field assignment `(*dst).field = val` / `dst.field = val` on an
/// `&out Struct` / `&out Tuple` (symmetric with [`transition_assign`]).
///
/// - In `Uninit`, `MovedOut`, or `PartialFields`: delegates to [`transition_write_field`] so
///   piecewise field initialization promotes to [`InitState::Init`] once all fields are written
///   and still refuses double-initialization of an already-initialized field while partially
///   initialized.
/// - In `Init`: performs a normal drop-and-overwrite on the promoted `&mut T` field (`-> Init`).
pub const fn transition_assign_field(
    ty: OutRefTy,
    state: InitState,
    field: u8,
    field_count: u8,
) -> Result<InitState, OutRefError> {
    if !ty.is_single() || field_count == 0 || field >= field_count || field_count > MAX_TRACKED_FIELDS {
        return Err(OutRefError::DoubleInitWithoutDrop);
    }
    if let InitState::PartialFields(mask) = state {
        if mask.field_count() != field_count {
            return Err(OutRefError::DoubleInitWithoutDrop);
        }
    }
    if matches!(state.normalize(), InitState::Init) {
        return Ok(InitState::Init);
    }
    transition_write_field(ty, state, field, field_count)
}

/// Checks reading or borrowing field `field` of an `&out Struct` / `&out Tuple`.
///
/// Succeeds if the whole target is [`InitState::Init`] or if `field` is already initialized in
/// [`InitState::PartialFields`]; refuses uninitialized fields with [`OutRefError::ReadBeforeInit`].
pub const fn check_read_field(state: InitState, field: u8) -> Result<(), OutRefError> {
    match state {
        InitState::Init => Ok(()),
        InitState::PartialFields(mask) if mask.is_field_init(field) => Ok(()),
        InitState::Uninit
        | InitState::MovedOut
        | InitState::PartialSlice { .. }
        | InitState::PartialFields(_) => Err(OutRefError::ReadBeforeInit),
    }
}

/// Checks moving field `field` out of an `&out Struct` / `&out Tuple` (`field_count` total fields).
pub const fn transition_move_out_field(
    state: InitState,
    field: u8,
    field_count: u8,
) -> Result<InitState, OutRefError> {
    if field_count == 0 || field >= field_count || field_count > MAX_TRACKED_FIELDS {
        return Err(OutRefError::ReadBeforeInit);
    }
    match state {
        InitState::Init => {
            let Some(full) = FieldInitMask::all(field_count) else {
                return Err(OutRefError::ReadBeforeInit);
            };
            match full.clear_field(field) {
                Ok(next) => {
                    if next.is_empty() {
                        Ok(InitState::MovedOut)
                    } else {
                        Ok(InitState::PartialFields(next))
                    }
                }
                Err(err) => Err(err),
            }
        }
        InitState::PartialFields(mask) => {
            if mask.field_count() != field_count {
                return Err(OutRefError::ReadBeforeInit);
            }
            match mask.clear_field(field) {
                Ok(next) => {
                    if next.is_empty() {
                        Ok(InitState::MovedOut)
                    } else {
                        Ok(InitState::PartialFields(next))
                    }
                }
                Err(err) => Err(err),
            }
        }
        InitState::Uninit | InitState::MovedOut | InitState::PartialSlice { .. } => {
            Err(OutRefError::ReadBeforeInit)
        }
    }
}

/// Checks appending `count` initialized elements to an `&out [T]` slice prefix.
///
/// Refuses double-init if the slice is already `Init` or if used on a non-slice `&out T`.
pub const fn transition_write_slice_prefix(
    ty: OutRefTy,
    state: InitState,
    count: u32,
) -> Result<InitState, OutRefError> {
    if !ty.is_slice() || !state.fits_target(ty) {
        return Err(OutRefError::DoubleInitWithoutDrop);
    }
    match state.normalize() {
        InitState::Uninit | InitState::MovedOut => {
            if count == 0 {
                Ok(InitState::Uninit)
            } else {
                Ok(InitState::PartialSlice { initialized_prefix: count })
            }
        }
        InitState::PartialSlice { initialized_prefix } => {
            match initialized_prefix.checked_add(count) {
                Some(next) => Ok(InitState::PartialSlice { initialized_prefix: next }),
                None => Err(OutRefError::DoubleInitWithoutDrop),
            }
        }
        InitState::Init | InitState::PartialFields(_) => Err(OutRefError::DoubleInitWithoutDrop),
    }
}

/// Finalizes an `&out [T]` slice when `expected_len` elements have been written.
pub const fn transition_finish_slice(
    ty: OutRefTy,
    state: InitState,
    expected_len: u32,
) -> Result<InitState, OutRefError> {
    if !ty.is_slice() || !state.fits_target(ty) {
        return Err(OutRefError::PartialSliceUninitOnExit);
    }
    match state.normalize() {
        InitState::Init => Ok(InitState::Init),
        InitState::Uninit | InitState::MovedOut => {
            if expected_len == 0 {
                Ok(InitState::Init)
            } else {
                Err(OutRefError::PartialSliceUninitOnExit)
            }
        }
        InitState::PartialSlice { initialized_prefix } => {
            if initialized_prefix == expected_len {
                Ok(InitState::Init)
            } else {
                Err(OutRefError::PartialSliceUninitOnExit)
            }
        }
        InitState::PartialFields(_) => Err(OutRefError::PartialSliceUninitOnExit),
    }
}

/// Checks a read/borrow of an `&out` place.
pub const fn check_read(state: InitState) -> Result<(), OutRefError> {
    match state.normalize() {
        InitState::Init => Ok(()),
        InitState::Uninit
        | InitState::MovedOut
        | InitState::PartialSlice { .. }
        | InitState::PartialFields(_) => Err(OutRefError::ReadBeforeInit),
    }
}

/// Checks moving the value out of an `&out` place (`Init` -> `MovedOut`).
pub const fn transition_move_out(state: InitState) -> Result<InitState, OutRefError> {
    match state.normalize() {
        InitState::Init => Ok(InitState::MovedOut),
        InitState::Uninit
        | InitState::MovedOut
        | InitState::PartialSlice { .. }
        | InitState::PartialFields(_) => Err(OutRefError::ReadBeforeInit),
    }
}

/// Checks dropping an initialized `&out` place in-place so it may be re-initialized (`Init`,
/// `PartialSlice`, or `PartialFields` -> `Uninit`).
pub const fn transition_drop_in_place(state: InitState) -> Result<InitState, OutRefError> {
    match state.normalize() {
        InitState::Init | InitState::PartialSlice { .. } | InitState::PartialFields(_) => {
            Ok(InitState::Uninit)
        }
        InitState::Uninit | InitState::MovedOut => Err(OutRefError::ReadBeforeInit),
    }
}

/// Checks whether an `&out` place may escape (capture/store/return) in `state`.
pub const fn check_escape(state: InitState) -> Result<(), OutRefError> {
    match state.normalize() {
        InitState::Init => Ok(()),
        InitState::Uninit
        | InitState::MovedOut
        | InitState::PartialSlice { .. }
        | InitState::PartialFields(_) => Err(OutRefError::EscapesUninit),
    }
}

/// Evaluates the final exit verdict for `ty` on a normal return path.
pub const fn check_exit_state(ty: OutRefTy, state: InitState) -> InitPathVerdict {
    if !state.fits_target(ty) {
        return InitPathVerdict::Rejected(OutRefError::NotInitializedOnExit);
    }
    match (ty, state.normalize()) {
        (_, InitState::Init) => InitPathVerdict::DefinitelyInit,
        (OutRefTy::Slice(_), InitState::PartialSlice { .. }) => {
            InitPathVerdict::Rejected(OutRefError::PartialSliceUninitOnExit)
        }
        (
            _,
            InitState::Uninit
            | InitState::MovedOut
            | InitState::PartialSlice { .. }
            | InitState::PartialFields(_),
        ) => InitPathVerdict::Rejected(OutRefError::NotInitializedOnExit),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        InitPathVerdict, InitState, OutRefError, OutRefTy, UnwindDropPlan, check_escape,
        check_exit_state, check_read, join_states, transition_drop_in_place,
        transition_finish_slice, transition_move_out, transition_write_full,
        transition_write_slice_prefix,
    };
    use crate::ids::{Ty, UintTy};

    fn full_fields(count: u8) -> InitState {
        let Some(mask) = super::FieldInitMask::all(count) else {
            panic!("invalid field count {count}");
        };
        InitState::PartialFields(mask)
    }

    #[test]
    fn full_field_masks_do_not_prove_slice_initialization() {
        let slice = OutRefTy::Slice(Ty::uint(UintTy::U32));
        let fields = full_fields(1);
        assert!(super::PlacementProof::certify(slice, fields).is_err());
        assert!(transition_finish_slice(slice, fields, 7).is_err());
    }

    #[test]
    #[should_panic(expected = "incompatible &out state")]
    fn unwind_never_drops_slice_from_field_mask() {
        let slice = OutRefTy::Slice(Ty::uint(UintTy::U32));
        let fields = full_fields(1);
        UnwindDropPlan::for_state(slice, fields);
    }

    #[test]
    fn full_masks_retain_field_bounds_until_validated() {
        let single = OutRefTy::Single(Ty::uint(UintTy::U32));
        let one = full_fields(1);
        let two = full_fields(2);
        assert!(join_states(one, two).is_err());
        assert!(super::check_read_field(one, 1).is_err());
        assert!(super::transition_assign_field(single, one, 1, 2).is_err());
        assert!(super::transition_move_out_field(one, 1, 2).is_err());
    }

    #[test]
    fn normal_init_single_and_slice() {
        let u64_ty = Ty::uint(UintTy::U64);
        let single = OutRefTy::Single(u64_ty);
        assert!(single.is_single());
        assert!(!single.is_slice());
        assert_eq!(single.elem_ty(), u64_ty);

        let s0 = single.entry_state();
        assert_eq!(s0, InitState::Uninit);
        assert_eq!(
            check_exit_state(single, s0),
            InitPathVerdict::Rejected(OutRefError::NotInitializedOnExit)
        );

        let s1 = transition_write_full(s0);
        assert_eq!(s1, Ok(InitState::Init));
        assert_eq!(check_read(InitState::Init), Ok(()));
        assert_eq!(check_escape(InitState::Init), Ok(()));
        assert_eq!(check_exit_state(single, InitState::Init), InitPathVerdict::DefinitelyInit);

        // Slice initialized incrementally across prefix writes, then finalized.
        let slice = OutRefTy::Slice(u64_ty);
        assert!(slice.is_slice());
        let p1 = transition_write_slice_prefix(slice, slice.entry_state(), 2);
        assert_eq!(p1, Ok(InitState::PartialSlice { initialized_prefix: 2 }));
        let p2 = transition_write_slice_prefix(slice, InitState::PartialSlice { initialized_prefix: 2 }, 3);
        assert_eq!(p2, Ok(InitState::PartialSlice { initialized_prefix: 5 }));
        // Incomplete slice refused on exit.
        assert_eq!(
            check_exit_state(slice, InitState::PartialSlice { initialized_prefix: 5 }),
            InitPathVerdict::Rejected(OutRefError::PartialSliceUninitOnExit)
        );
        // Wrong finish length refused.
        assert_eq!(
            transition_finish_slice(slice, InitState::PartialSlice { initialized_prefix: 5 }, 6),
            Err(OutRefError::PartialSliceUninitOnExit)
        );
        // Exact finish length yields `Init`.
        let done = transition_finish_slice(slice, InitState::PartialSlice { initialized_prefix: 5 }, 5);
        assert_eq!(done, Ok(InitState::Init));
        assert_eq!(check_exit_state(slice, InitState::Init), InitPathVerdict::DefinitelyInit);
    }

    #[test]
    fn branch_merge_both_init_succeeds_and_one_uninit_is_refused() {
        assert_eq!(join_states(InitState::Init, InitState::Init), Ok(InitState::Init));
        assert_eq!(join_states(InitState::Uninit, InitState::Uninit), Ok(InitState::Uninit));
        assert_eq!(join_states(InitState::MovedOut, InitState::MovedOut), Ok(InitState::MovedOut));
        assert_eq!(join_states(InitState::Uninit, InitState::MovedOut), Ok(InitState::Uninit));

        // One branch initialized, the other uninitialized -> refused!
        assert_eq!(
            join_states(InitState::Init, InitState::Uninit),
            Err(OutRefError::NotInitializedOnExit)
        );
        assert_eq!(
            join_states(InitState::Uninit, InitState::Init),
            Err(OutRefError::NotInitializedOnExit)
        );
        assert_eq!(
            join_states(InitState::Init, InitState::MovedOut),
            Err(OutRefError::NotInitializedOnExit)
        );

        // Partial slice branch joins: matching prefix merges, mismatch refused.
        assert_eq!(
            join_states(
                InitState::PartialSlice { initialized_prefix: 4 },
                InitState::PartialSlice { initialized_prefix: 4 }
            ),
            Ok(InitState::PartialSlice { initialized_prefix: 4 })
        );
        assert_eq!(
            join_states(
                InitState::PartialSlice { initialized_prefix: 2 },
                InitState::PartialSlice { initialized_prefix: 4 }
            ),
            Err(OutRefError::PartialSliceUninitOnExit)
        );
        assert_eq!(
            join_states(InitState::PartialSlice { initialized_prefix: 1 }, InitState::Uninit),
            Err(OutRefError::PartialSliceUninitOnExit)
        );
        assert_eq!(
            join_states(InitState::PartialSlice { initialized_prefix: 0 }, InitState::Uninit),
            Ok(InitState::Uninit)
        );
    }

    #[test]
    fn double_init_without_drop_is_refused_but_allowed_after_move_or_drop() {
        assert_eq!(transition_write_full(InitState::Init), Err(OutRefError::DoubleInitWithoutDrop));
        assert_eq!(
            transition_write_full(InitState::PartialSlice { initialized_prefix: 2 }),
            Err(OutRefError::DoubleInitWithoutDrop)
        );

        let moved = transition_move_out(InitState::Init);
        assert_eq!(moved, Ok(InitState::MovedOut));
        assert_eq!(transition_write_full(InitState::MovedOut), Ok(InitState::Init));

        let dropped = transition_drop_in_place(InitState::Init);
        assert_eq!(dropped, Ok(InitState::Uninit));
        assert_eq!(transition_write_full(InitState::Uninit), Ok(InitState::Init));
    }

    #[test]
    fn read_before_init_and_escape_uninit_are_refused() {
        assert_eq!(check_read(InitState::Uninit), Err(OutRefError::ReadBeforeInit));
        assert_eq!(check_read(InitState::MovedOut), Err(OutRefError::ReadBeforeInit));
        assert_eq!(
            check_read(InitState::PartialSlice { initialized_prefix: 3 }),
            Err(OutRefError::ReadBeforeInit)
        );

        assert_eq!(check_escape(InitState::Uninit), Err(OutRefError::EscapesUninit));
        assert_eq!(check_escape(InitState::MovedOut), Err(OutRefError::EscapesUninit));
        assert_eq!(
            check_escape(InitState::PartialSlice { initialized_prefix: 1 }),
            Err(OutRefError::EscapesUninit)
        );
    }

    #[test]
    fn unwind_drop_plan_covers_single_and_slice_prefix() {
        let elem = Ty::uint(UintTy::U32);
        let single = OutRefTy::Single(elem);
        let slice = OutRefTy::Slice(elem);

        assert_eq!(UnwindDropPlan::for_state(single, InitState::Uninit), UnwindDropPlan::None);
        assert_eq!(UnwindDropPlan::for_state(single, InitState::MovedOut), UnwindDropPlan::None);
        assert_eq!(
            UnwindDropPlan::for_state(single, InitState::Init),
            UnwindDropPlan::DropSingle { elem_ty: elem }
        );

        assert_eq!(UnwindDropPlan::for_state(slice, InitState::Uninit), UnwindDropPlan::None);
        assert_eq!(
            UnwindDropPlan::for_state(slice, InitState::PartialSlice { initialized_prefix: 0 }),
            UnwindDropPlan::None
        );
        let prefix_plan =
            UnwindDropPlan::for_state(slice, InitState::PartialSlice { initialized_prefix: 3 });
        assert_eq!(prefix_plan, UnwindDropPlan::DropSlicePrefix { elem_ty: elem, count: 3 });
        assert!(prefix_plan.needs_drop());
        assert_eq!(prefix_plan.slice_prefix_len(), Some(3));

        assert_eq!(
            UnwindDropPlan::for_state(slice, InitState::Init),
            UnwindDropPlan::DropWholeSlice { elem_ty: elem }
        );
    }

    #[test]
    fn field_init_mask_tracks_up_to_128_fields_and_rejects_double_init() -> Result<(), OutRefError> {
        use super::{
            FieldInitMask, MAX_TRACKED_FIELDS, check_read_field, transition_move_out_field,
            transition_write_field,
        };

        assert!(FieldInitMask::empty(MAX_TRACKED_FIELDS).is_some());
        assert!(FieldInitMask::empty(MAX_TRACKED_FIELDS + 1).is_none());

        let elem = Ty::uint(UintTy::U64);
        let single = OutRefTy::Single(elem);

        // 3-field struct initialized out of order: field 2, then field 0, then field 1.
        let s1 = transition_write_field(single, InitState::Uninit, 2, 3)?;
        let InitState::PartialFields(m1) = s1 else {
            panic!("expected PartialFields, got {s1:?}");
        };
        assert_eq!(m1.initialized_count(), 1);
        assert!(m1.is_field_init(2));
        assert!(!m1.is_field_init(0));
        assert_eq!(m1.first_uninit_field(), Some(0));
        assert_eq!(check_read_field(s1, 2), Ok(()));
        assert_eq!(check_read_field(s1, 0), Err(OutRefError::ReadBeforeInit));
        assert_eq!(check_read(s1), Err(OutRefError::ReadBeforeInit));
        assert_eq!(check_escape(s1), Err(OutRefError::EscapesUninit));

        // Double-init of field 2 is refused.
        assert_eq!(
            transition_write_field(single, s1, 2, 3),
            Err(OutRefError::DoubleInitWithoutDrop)
        );

        // Partial unwind plan drops ONLY field 2 (not 0 or 1).
        let uw1 = UnwindDropPlan::for_state(single, s1);
        assert_eq!(uw1, UnwindDropPlan::DropFields { elem_ty: elem, mask: m1 });
        assert!(uw1.needs_drop());
        assert_eq!(uw1.field_mask(), Some(m1));
        assert!(m1.iter_initialized().eq([2]));

        // Initialize field 0 -> fields {0, 2} initialized, field 1 still missing.
        let s2 = transition_write_field(single, s1, 0, 3)?;
        let InitState::PartialFields(m2) = s2 else {
            panic!("expected PartialFields, got {s2:?}");
        };
        assert_eq!(m2.first_uninit_field(), Some(1));
        assert!(m2.iter_initialized().eq([0, 2]));
        assert_eq!(
            check_exit_state(single, s2),
            InitPathVerdict::Rejected(OutRefError::NotInitializedOnExit)
        );
        // Matching partial field masks join cleanly; mismatched masks are rejected.
        assert_eq!(join_states(s2, s2), Ok(s2));
        assert_eq!(join_states(s1, s2), Err(OutRefError::NotInitializedOnExit));

        // Initialize final field 1 -> automatically promotes to `InitState::Init`!
        let s3 = transition_write_field(single, s2, 1, 3)?;
        assert_eq!(s3, InitState::Init);
        assert_eq!(check_exit_state(single, s3), InitPathVerdict::DefinitelyInit);
        assert_eq!(
            transition_write_field(single, s3, 0, 3),
            Err(OutRefError::DoubleInitWithoutDrop)
        );

        // Moving out field 1 returns to `PartialFields({0, 2})`.
        let s4 = transition_move_out_field(s3, 1, 3)?;
        assert_eq!(s4, s2);

        // 128-field boundary: initialize all 128 fields one by one.
        let mut cur = InitState::Uninit;
        for f in 0..MAX_TRACKED_FIELDS {
            cur = transition_write_field(single, cur, f, MAX_TRACKED_FIELDS)?;
        }
        assert_eq!(cur, InitState::Init);
        Ok(())
    }

    #[test]
    fn placement_proof_certifies_whole_slice_and_piecewise_only_when_complete() -> Result<(), OutRefError> {
        use super::{FieldInitMask, PlacementKind, PlacementProof};

        let elem = Ty::uint(UintTy::U64);
        let single = OutRefTy::Single(elem);
        let slice = OutRefTy::Slice(elem);

        // Uninit / partial states cannot mint a PlacementProof.
        assert_eq!(
            PlacementProof::certify(single, InitState::Uninit),
            Err(OutRefError::NotInitializedOnExit)
        );
        let Some(empty) = FieldInitMask::empty(2) else { panic!("two fields must fit") };
        let partial = empty.set_field(0)?;
        assert_eq!(
            PlacementProof::certify(single, InitState::PartialFields(partial)),
            Err(OutRefError::NotInitializedOnExit)
        );
        assert_eq!(
            PlacementProof::certify_piecewise(single, partial),
            Err(OutRefError::NotInitializedOnExit)
        );

        // Completed whole-slot, slice, and piecewise states mint sealed Rule-74 PlacementProofs.
        let whole_proof = PlacementProof::certify(single, InitState::Init)?;
        assert_eq!(whole_proof.elem_ty(), elem);
        assert_eq!(whole_proof.kind(), PlacementKind::WholeSlot);
        assert!(!whole_proof.is_piecewise());
        assert!(whole_proof.allows_direct_slot_lowering());

        let slice_proof = PlacementProof::certify(slice, InitState::Init)?;
        assert_eq!(slice_proof.kind(), PlacementKind::Slice);

        let full = partial.set_field(1)?;
        let pw_proof = PlacementProof::certify_piecewise(single, full)?;
        assert_eq!(pw_proof.elem_ty(), elem);
        assert_eq!(pw_proof.kind(), PlacementKind::PiecewiseFields { field_count: 2 });
        assert!(pw_proof.is_piecewise());
        assert!(pw_proof.allows_direct_slot_lowering());
        Ok(())
    }
}
