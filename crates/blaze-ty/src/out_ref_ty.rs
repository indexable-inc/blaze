//! Definite-initialization types for `&out T` and `&out [T]` (`blaze-ty::out_ref_ty`).
//!
//! Models write-only uninitialized output references at the type level:
//!
//! - [`OutRefTy`]: `&out T` ([`OutRefTy::Single`]) or `&out [T]` ([`OutRefTy::Slice`]).
//! - [`InitState`]: per-path initialization state (`Uninit`, `Init`, `PartialSlice`, `MovedOut`).
//! - [`OutRefError`] & [`InitPathVerdict`]: typed definite-init diagnostics and path verdicts.
//! - [`join_states`]: linear definite-init branch join (no hidden drop flags: branches must agree
//!   on whether an `&out` target holds a live value).
//! - [`UnwindDropPlan`]: exact cleanup plan for an unwind edge so partially or fully initialized
//!   `&out` targets never leak when a callee unwinds before returning to its caller.

#![forbid(unsafe_code)]

use core::fmt;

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
        match tys.ty_kind(inner) {
            crate::TyKind::Slice(elem) => Some(OutRefTy::Slice(elem)),
            _ => Some(OutRefTy::Single(inner)),
        }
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
    /// Previously initialized, then moved out; must be re-initialized before normal exit.
    MovedOut,
}

impl InitState {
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
            InitState::Init => false,
        }
    }

    /// Canonicalizes `PartialSlice { initialized_prefix: 0 }` to `Uninit`.
    #[inline]
    pub const fn normalize(self) -> Self {
        match self {
            InitState::PartialSlice { initialized_prefix: 0 } => InitState::Uninit,
            other => other,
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
    /// `&out [T]` is fully `Init`: drop every element in the slice on unwind.
    DropWholeSlice { elem_ty: Ty },
}

impl UnwindDropPlan {
    /// Computes the exact unwind cleanup plan for `ty` in `state`.
    #[inline]
    pub const fn for_state(ty: OutRefTy, state: InitState) -> Self {
        match (ty, state.normalize()) {
            (_, InitState::Uninit | InitState::MovedOut) => UnwindDropPlan::None,
            (OutRefTy::Single(elem_ty), InitState::Init) => UnwindDropPlan::DropSingle { elem_ty },
            (OutRefTy::Slice(elem_ty), InitState::Init) => {
                UnwindDropPlan::DropWholeSlice { elem_ty }
            }
            (OutRefTy::Slice(elem_ty), InitState::PartialSlice { initialized_prefix }) => {
                UnwindDropPlan::DropSlicePrefix { elem_ty, count: initialized_prefix }
            }
            // Defensive: a single-slot `&out T` cannot hold a partial slice; treat non-zero
            // partial prefix on a single slot conservatively as needing drop of `elem_ty`.
            (OutRefTy::Single(elem_ty), InitState::PartialSlice { .. }) => {
                UnwindDropPlan::DropSingle { elem_ty }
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
            | UnwindDropPlan::DropWholeSlice { .. } => None,
        }
    }
}

/// Linear definite-initialization join for two converging control-flow branches (`if`/`else`,
/// `match` arms).
///
/// Unlike ambient Rust locals, `&out` references carry no hidden runtime drop flags: both branches
/// must agree on whether a live value (or the same slice prefix length) has been written.
///
/// - `(Init, Init)` -> `Ok(Init)`
/// - `(Uninit | MovedOut, Uninit | MovedOut)` -> `Ok(MovedOut)` if both `MovedOut`, else `Ok(Uninit)`
/// - `(PartialSlice { n }, PartialSlice { n })` -> `Ok(PartialSlice { n })` (or `Uninit` when `n == 0`)
/// - One branch `Init` and the other `Uninit`/`MovedOut` -> `Err(OutRefError::NotInitializedOnExit)`
/// - Any mismatched `PartialSlice` combination -> `Err(OutRefError::PartialSliceUninitOnExit)`
pub const fn join_states(lhs: InitState, rhs: InitState) -> Result<InitState, OutRefError> {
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
        (InitState::PartialSlice { .. }, _) | (_, InitState::PartialSlice { .. }) => {
            Err(OutRefError::PartialSliceUninitOnExit)
        }
        (InitState::Init, InitState::Uninit | InitState::MovedOut)
        | (InitState::Uninit | InitState::MovedOut, InitState::Init) => {
            Err(OutRefError::NotInitializedOnExit)
        }
    }
}

/// Checks a full write into an `&out T` or `&out [T]` place.
///
/// Writing into an already-initialized slot (or a non-empty partial slice) without first dropping
/// or moving out is refused with [`OutRefError::DoubleInitWithoutDrop`].
pub const fn transition_write_full(state: InitState) -> Result<InitState, OutRefError> {
    match state.normalize() {
        InitState::Uninit | InitState::MovedOut => Ok(InitState::Init),
        InitState::Init | InitState::PartialSlice { .. } => Err(OutRefError::DoubleInitWithoutDrop),
    }
}

/// Checks a Rust-level assignment `*dst = val` into an `&out T` or `&out [T]` place.
///
/// - In `Uninit` or `MovedOut`: performs a raw initializing write (`-> Init`, no drop of garbage).
/// - In `Init`: performs a drop-and-overwrite on the promoted `&mut T` view (`-> Init`).
/// - In `PartialSlice`: refused with [`OutRefError::DoubleInitWithoutDrop`].
pub const fn transition_assign(state: InitState) -> Result<InitState, OutRefError> {
    match state.normalize() {
        InitState::Uninit | InitState::MovedOut | InitState::Init => Ok(InitState::Init),
        InitState::PartialSlice { .. } => Err(OutRefError::DoubleInitWithoutDrop),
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
    if !ty.is_slice() {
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
        InitState::Init => Err(OutRefError::DoubleInitWithoutDrop),
    }
}

/// Finalizes an `&out [T]` slice when `expected_len` elements have been written.
pub const fn transition_finish_slice(
    ty: OutRefTy,
    state: InitState,
    expected_len: u32,
) -> Result<InitState, OutRefError> {
    if !ty.is_slice() {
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
    }
}

/// Checks a read/borrow of an `&out` place.
pub const fn check_read(state: InitState) -> Result<(), OutRefError> {
    match state.normalize() {
        InitState::Init => Ok(()),
        InitState::Uninit | InitState::MovedOut | InitState::PartialSlice { .. } => {
            Err(OutRefError::ReadBeforeInit)
        }
    }
}

/// Checks moving the value out of an `&out` place (`Init` -> `MovedOut`).
pub const fn transition_move_out(state: InitState) -> Result<InitState, OutRefError> {
    match state.normalize() {
        InitState::Init => Ok(InitState::MovedOut),
        InitState::Uninit | InitState::MovedOut | InitState::PartialSlice { .. } => {
            Err(OutRefError::ReadBeforeInit)
        }
    }
}

/// Checks dropping an initialized `&out` place in-place so it may be re-initialized (`Init` or
/// `PartialSlice` -> `Uninit`).
pub const fn transition_drop_in_place(state: InitState) -> Result<InitState, OutRefError> {
    match state.normalize() {
        InitState::Init | InitState::PartialSlice { .. } => Ok(InitState::Uninit),
        InitState::Uninit | InitState::MovedOut => Err(OutRefError::ReadBeforeInit),
    }
}

/// Checks whether an `&out` place may escape (capture/store/return) in `state`.
pub const fn check_escape(state: InitState) -> Result<(), OutRefError> {
    match state.normalize() {
        InitState::Init => Ok(()),
        InitState::Uninit | InitState::MovedOut | InitState::PartialSlice { .. } => {
            Err(OutRefError::EscapesUninit)
        }
    }
}

/// Evaluates the final exit verdict for `ty` on a normal return path.
pub const fn check_exit_state(ty: OutRefTy, state: InitState) -> InitPathVerdict {
    match (ty, state.normalize()) {
        (_, InitState::Init) => InitPathVerdict::DefinitelyInit,
        (OutRefTy::Slice(_), InitState::PartialSlice { .. }) => {
            InitPathVerdict::Rejected(OutRefError::PartialSliceUninitOnExit)
        }
        (_, InitState::Uninit | InitState::MovedOut | InitState::PartialSlice { .. }) => {
            InitPathVerdict::Rejected(OutRefError::NotInitializedOnExit)
        }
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
}
