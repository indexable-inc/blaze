//! Type-checker rule for partial-borrow view types (`&mut S.{a, b}` and `&S.{c}`).
//!
//! Eliminates 15-field `Sink` / split-context wrapper structs (such as `CachedHitSink`) by
//! verifying partial-borrow view contracts directly in the type checker:
//!
//! 1. **Body field-access checking** ([`check_view_field_access`] / [`ViewScope::check_field_access`]):
//!    Inside a function taking `state: &mut S.{clobbers, heat}`, every read or write `state.f`
//!    must target a field `f` present in `state`'s [`FieldSet`], and any write (`ViewMut::Mut`)
//!    requires the view itself to be [`ViewMut::Mut`].
//! 2. **Call-site auto-narrowing & pairwise disjointness** ([`check_view_call_args`] /
//!    [`ViewScope::check_call`]):
//!    - Automatically narrows `&mut S` (`FieldSet::ALL`) to any `&mut S.{...}` or `&S.{...}`,
//!      and `&S` (`FieldSet::ALL`) to any `&S.{...}`, rejecting any invalid widening or
//!      `&S -> &mut S.{...}` escalation with [`ViewCheckError::InvalidNarrowing`].
//!    - Verifies every pair of arguments borrowing the same base place is non-conflicting via
//!      [`PlaceViewTy::conflicts_with`], allowing disjoint `&mut` views and overlapping `&` views
//!      simultaneously while rejecting overlapping `&mut` borrows with [`ViewCheckError::ViewConflict`].
//! 3. **Lexical scope tracking** ([`ViewScope`]):
//!    Tracks active view bindings per local place in an explicit `Alloc<'a>` with zero recursion
//!    and zero ambient state.

#![forbid(unsafe_code)]

use core::fmt;

use blaze_own::{Alloc, Vec};
use blaze_ty::view_ty::{FieldSet, PlaceViewTy, ViewMut};

use crate::ids::PatId;

/// Root place identifier for a local variable whose partial views are tracked at call sites.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BasePlaceId(pub u32);

impl BasePlaceId {
    /// Constructs a [`BasePlaceId`] from a body local [`PatId`].
    #[inline]
    pub const fn of_pat(pat: PatId) -> Self {
        Self(pat.0)
    }
}

/// Typed diagnostic emitted when a partial-borrow view access, narrowing, or call fails verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ViewCheckError {
    /// Accessed field `field` is outside the view's permitted [`FieldSet`].
    FieldOutsideView { field: u16, allowed: FieldSet },
    /// Two arguments borrowing the same base place conflict on `overlap` fields.
    ViewConflict { param_a: u16, param_b: u16, overlap: FieldSet },
    /// Caller's view `have` cannot soundly narrow/reborrow into callee's expected `want`.
    InvalidNarrowing { have: PlaceViewTy, want: PlaceViewTy },
    /// Attempted mutable write/borrow of `field` through a shared view (`&S.{...}`).
    MutFromShared { field: u16 },
}

impl fmt::Display for ViewCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::FieldOutsideView { field, allowed } => write!(
                f,
                "field #{field} is outside partial view (view permits {} fields)",
                allowed.count()
            ),
            Self::ViewConflict { param_a, param_b, overlap } => write!(
                f,
                "conflicting partial views between parameter #{param_a} and parameter #{param_b} ({} overlapping fields)",
                overlap.count()
            ),
            Self::InvalidNarrowing { have, want } => write!(
                f,
                "cannot narrow view {:?} (struct #{}, {} fields) to {:?} (struct #{}, {} fields)",
                have.mutability,
                have.struct_id,
                have.fields.count(),
                want.mutability,
                want.struct_id,
                want.fields.count()
            ),
            Self::MutFromShared { field } => {
                write!(f, "cannot mutably access field #{field} through a shared view `&S.{{...}}`")
            }
        }
    }
}

impl core::error::Error for ViewCheckError {}

/// Checks that accessing `field` with permission `access` (`ViewMut::Shared` read or
/// `ViewMut::Mut` write/mut-borrow) is legal through `view`.
#[inline]
pub const fn check_view_field_access(
    view: &PlaceViewTy,
    field: u16,
    access: ViewMut,
) -> Result<(), ViewCheckError> {
    if !view.fields.contains(field) {
        return Err(ViewCheckError::FieldOutsideView { field, allowed: view.fields });
    }
    if matches!(access, ViewMut::Mut) && matches!(view.mutability, ViewMut::Shared) {
        return Err(ViewCheckError::MutFromShared { field });
    }
    Ok(())
}

/// One view-typed argument passed at a call site.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ViewCallArg {
    /// Zero-based parameter index in the callee signature.
    pub param_idx: u16,
    /// Root place being borrowed by this argument.
    pub base_place: BasePlaceId,
    /// View currently held on `base_place` by the caller (e.g. `PlaceViewTy::whole_mut` for `&mut S`).
    pub caller_view: PlaceViewTy,
    /// View required by the callee parameter (e.g. `&mut S.{clobbers, heat}` or `&S.{walk}`).
    pub target_view: PlaceViewTy,
}

/// Verifies every view-typed argument at a call site:
///
/// 1. Checks that each argument's `caller_view` can soundly narrow to `target_view` (including
///    auto-narrowing `&mut S` (`FieldSet::ALL`) to any `&mut S.{...}` or `&S.{...}`).
/// 2. Checks that every pair of arguments borrowing the same `base_place` is non-conflicting
///    under [`PlaceViewTy::conflicts_with`].
pub fn check_view_call_args(args: &[ViewCallArg]) -> Result<(), ViewCheckError> {
    // Pass 1: validate narrowing / auto-narrowing for every argument.
    for arg in args {
        if !arg.caller_view.can_narrow_to(&arg.target_view) {
            return Err(ViewCheckError::InvalidNarrowing {
                have: arg.caller_view,
                want: arg.target_view,
            });
        }
    }

    // Pass 2: verify pairwise non-conflict across arguments sharing a base place.
    for (i, arg_a) in args.iter().enumerate() {
        for arg_b in args.get(i + 1..).unwrap_or(&[]) {
            if arg_a.base_place == arg_b.base_place
                && arg_a.target_view.conflicts_with(&arg_b.target_view)
            {
                let overlap = arg_a.target_view.fields.intersect(arg_b.target_view.fields);
                return Err(ViewCheckError::ViewConflict {
                    param_a: arg_a.param_idx,
                    param_b: arg_b.param_idx,
                    overlap,
                });
            }
        }
    }

    Ok(())
}

/// Lexical checkpoint returned by [`ViewScope::push_scope`] and restored by [`ViewScope::pop_scope`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ViewScopeMark(usize);

#[derive(Clone, Copy, Debug)]
struct ViewBinding {
    place: BasePlaceId,
    view: PlaceViewTy,
}

/// Call-site target descriptor referencing a local bound inside a [`ViewScope`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScopedCallArg {
    pub param_idx: u16,
    pub base_place: BasePlaceId,
    pub target_view: PlaceViewTy,
}

/// Flow- and scope-tracked partial-borrow view environment for one function body.
///
/// Tracks the active [`PlaceViewTy`] for each bound local place (parameters, split sub-views,
/// and whole `&S`/`&mut S` bindings), checking body field accesses, narrowing reborrows, and
/// multi-argument partial-borrow calls in an explicit `Alloc<'a>`.
#[derive(Debug)]
pub struct ViewScope<'a> {
    bindings: Vec<ViewBinding, Alloc<'a>>,
}

impl<'a> ViewScope<'a> {
    /// Creates an empty view scope backed by `alloc`.
    #[inline]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { bindings: Vec::new_in(alloc) }
    }

    /// Opens a nested lexical scope checkpoint.
    #[inline]
    pub fn push_scope(&self) -> ViewScopeMark {
        ViewScopeMark(self.bindings.len())
    }

    /// Closes a lexical scope checkpoint, discarding bindings pushed since `mark`.
    #[inline]
    pub fn pop_scope(&mut self, mark: ViewScopeMark) {
        self.bindings.truncate(mark.0);
    }

    /// Binds `place` to partial view `view` in the current lexical scope (shadowing any outer binding).
    #[inline]
    pub fn bind_place(&mut self, place: BasePlaceId, view: PlaceViewTy) {
        self.bindings.push(ViewBinding { place, view });
    }

    /// Binds `place` to a whole mutable struct `&mut S` (`FieldSet::ALL`), enabling automatic
    /// narrowing to any `&mut S.{...}` or `&S.{...}` at call sites.
    #[inline]
    pub fn bind_whole_mut(&mut self, place: BasePlaceId, struct_id: u32) {
        self.bind_place(place, PlaceViewTy::whole_mut(struct_id));
    }

    /// Binds `place` to a whole shared struct `&S` (`FieldSet::ALL`), enabling automatic
    /// narrowing to any `&S.{...}` at call sites.
    #[inline]
    pub fn bind_whole_shared(&mut self, place: BasePlaceId, struct_id: u32) {
        self.bind_place(place, PlaceViewTy::whole_shared(struct_id));
    }

    /// Looks up the innermost active [`PlaceViewTy`] for `place`.
    #[inline]
    pub fn lookup(&self, place: BasePlaceId) -> Option<PlaceViewTy> {
        for entry in self.bindings.as_slice().iter().rev() {
            if entry.place == place {
                return Some(entry.view);
            }
        }
        None
    }

    /// Verifies a direct field read (`ViewMut::Shared`) or write (`ViewMut::Mut`) on `place.field`.
    pub fn check_field_access(
        &self,
        place: BasePlaceId,
        field: u16,
        access: ViewMut,
    ) -> Result<(), ViewCheckError> {
        let Some(view) = self.lookup(place) else {
            return Err(ViewCheckError::FieldOutsideView { field, allowed: FieldSet::EMPTY });
        };
        check_view_field_access(&view, field, access)
    }

    /// Verifies that `place` can be narrowed/reborrowed to `target`, returning `target` on success.
    pub fn check_narrow(
        &self,
        place: BasePlaceId,
        target: PlaceViewTy,
    ) -> Result<PlaceViewTy, ViewCheckError> {
        let have = self
            .lookup(place)
            .unwrap_or_else(|| PlaceViewTy::shared(target.struct_id, FieldSet::EMPTY));
        if !have.can_narrow_to(&target) {
            return Err(ViewCheckError::InvalidNarrowing { have, want: target });
        }
        Ok(target)
    }

    /// Splits `place`'s active view into two disjoint sub-views bound to `left_place` and
    /// `right_place` in the current scope (`left` gets `left_fields`, `right` gets the remainder).
    pub fn split_place(
        &mut self,
        place: BasePlaceId,
        left_place: BasePlaceId,
        left_fields: FieldSet,
        right_place: BasePlaceId,
    ) -> Result<(PlaceViewTy, PlaceViewTy), ViewCheckError> {
        let Some(have) = self.lookup(place) else {
            return Err(ViewCheckError::InvalidNarrowing {
                have: PlaceViewTy::shared(0, FieldSet::EMPTY),
                want: PlaceViewTy::shared(0, left_fields),
            });
        };
        let Some((left, right)) = have.split(left_fields) else {
            return Err(ViewCheckError::InvalidNarrowing {
                have,
                want: PlaceViewTy::new(have.struct_id, have.mutability, left_fields),
            });
        };
        self.bind_place(left_place, left);
        self.bind_place(right_place, right);
        Ok((left, right))
    }

    /// Checks a call site whose arguments borrow places tracked in `self`, verifying auto-narrowing
    /// and pairwise non-conflict across all arguments using `scratch` for staging.
    pub fn check_call(
        &self,
        call_args: &[ScopedCallArg],
        scratch: Alloc<'_>,
    ) -> Result<(), ViewCheckError> {
        let mut staged: Vec<ViewCallArg, Alloc<'_>> = Vec::with_capacity_in(call_args.len(), scratch);
        for &arg in call_args {
            let caller_view = self
                .lookup(arg.base_place)
                .unwrap_or_else(|| PlaceViewTy::shared(arg.target_view.struct_id, FieldSet::EMPTY));
            staged.push(ViewCallArg {
                param_idx: arg.param_idx,
                base_place: arg.base_place,
                caller_view,
                target_view: arg.target_view,
            });
        }
        check_view_call_args(staged.as_slice())
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_ty::view_ty::{FieldSet, PlaceViewTy, ViewMut};

    use super::*;

    // ExportState fields mirroring the CachedHitSink split scenario:
    const EXPORT_STATE: u32 = 100;
    const F_CLOBBERS: u16 = 0;
    const F_HEAT: u16 = 1;
    const F_FLAGS: u16 = 2;
    const F_WALK: u16 = 3;
    const F_TLS_GETTER: u16 = 4;
    const F_CODEGEN_OPTS: u16 = 5;

    #[test]
    fn cached_hit_sink_scenario_splits_export_state_with_zero_conflict_and_auto_narrows() {
        let h = heap();
        let alloc = h.alloc();
        let mut scope = ViewScope::new_in(alloc);

        // Caller holds `&mut ExportState` (`FieldSet::ALL`).
        let state = BasePlaceId::of_pat(PatId(1));
        scope.bind_whole_mut(state, EXPORT_STATE);

        // Callee takes:
        //   param 0: `&mut ExportState.{clobbers, heat, flags}`
        //   param 1: `&ExportState.{walk, tls_getter}`
        //   param 2: `&ExportState.{walk, codegen_opts}` (overlapping shared `walk` is legal!)
        let mut_fields = FieldSet::from_fields(&[F_CLOBBERS, F_HEAT, F_FLAGS]);
        let ro_walk_tls = FieldSet::from_fields(&[F_WALK, F_TLS_GETTER]);
        let ro_walk_opts = FieldSet::from_fields(&[F_WALK, F_CODEGEN_OPTS]);

        let view_mut_sink = PlaceViewTy::unique(EXPORT_STATE, mut_fields);
        let view_ro_walk = PlaceViewTy::shared(EXPORT_STATE, ro_walk_tls);
        let view_ro_opts = PlaceViewTy::shared(EXPORT_STATE, ro_walk_opts);

        // Call-site check auto-narrows `&mut ExportState` to all three disjoint/shared-overlap views!
        assert_eq!(
            scope.check_call(
                &[
                    ScopedCallArg { param_idx: 0, base_place: state, target_view: view_mut_sink },
                    ScopedCallArg { param_idx: 1, base_place: state, target_view: view_ro_walk },
                    ScopedCallArg { param_idx: 2, base_place: state, target_view: view_ro_opts },
                ],
                alloc,
            ),
            Ok(())
        );

        // Inside the callee body: verify permitted reads/writes and reject out-of-view & shared writes.
        let mut callee_scope = ViewScope::new_in(alloc);
        let p_mut = BasePlaceId::of_pat(PatId(10));
        let p_ro = BasePlaceId::of_pat(PatId(11));
        callee_scope.bind_place(p_mut, view_mut_sink);
        callee_scope.bind_place(p_ro, view_ro_walk);

        assert_eq!(callee_scope.check_field_access(p_mut, F_CLOBBERS, ViewMut::Mut), Ok(()));
        assert_eq!(callee_scope.check_field_access(p_mut, F_HEAT, ViewMut::Mut), Ok(()));
        assert_eq!(callee_scope.check_field_access(p_mut, F_FLAGS, ViewMut::Shared), Ok(()));
        assert_eq!(callee_scope.check_field_access(p_ro, F_WALK, ViewMut::Shared), Ok(()));
        assert_eq!(callee_scope.check_field_access(p_ro, F_TLS_GETTER, ViewMut::Shared), Ok(()));

        // Out-of-view read on `p_mut.walk` is rejected!
        assert_eq!(
            callee_scope.check_field_access(p_mut, F_WALK, ViewMut::Shared),
            Err(ViewCheckError::FieldOutsideView { field: F_WALK, allowed: mut_fields })
        );
        // Out-of-view read on `p_ro.codegen_opts` is rejected!
        assert_eq!(
            callee_scope.check_field_access(p_ro, F_CODEGEN_OPTS, ViewMut::Shared),
            Err(ViewCheckError::FieldOutsideView { field: F_CODEGEN_OPTS, allowed: ro_walk_tls })
        );
        // Write through shared view `p_ro.walk` is rejected!
        assert_eq!(
            callee_scope.check_field_access(p_ro, F_WALK, ViewMut::Mut),
            Err(ViewCheckError::MutFromShared { field: F_WALK })
        );
    }

    #[test]
    fn rejects_overlapping_mut_borrows_and_invalid_narrowing() {
        let h = heap();
        let alloc = h.alloc();
        let mut scope = ViewScope::new_in(alloc);

        let state_a = BasePlaceId::of_pat(PatId(1));
        let state_b = BasePlaceId::of_pat(PatId(2));
        let ro_state = BasePlaceId::of_pat(PatId(3));

        scope.bind_whole_mut(state_a, EXPORT_STATE);
        scope.bind_whole_mut(state_b, EXPORT_STATE);
        scope.bind_whole_shared(ro_state, EXPORT_STATE);

        let v_clobbers_heat = PlaceViewTy::unique(
            EXPORT_STATE,
            FieldSet::from_fields(&[F_CLOBBERS, F_HEAT]),
        );
        let v_heat_flags = PlaceViewTy::unique(
            EXPORT_STATE,
            FieldSet::from_fields(&[F_HEAT, F_FLAGS]),
        );
        let v_heat_shared = PlaceViewTy::shared(EXPORT_STATE, FieldSet::singleton(F_HEAT));

        // 1. Overlapping `&mut` + `&mut` on the same base place -> ViewConflict naming `F_HEAT`!
        assert_eq!(
            scope.check_call(
                &[
                    ScopedCallArg { param_idx: 0, base_place: state_a, target_view: v_clobbers_heat },
                    ScopedCallArg { param_idx: 1, base_place: state_a, target_view: v_heat_flags },
                ],
                alloc,
            ),
            Err(ViewCheckError::ViewConflict {
                param_a: 0,
                param_b: 1,
                overlap: FieldSet::singleton(F_HEAT),
            })
        );

        // 2. Overlapping `&mut` + `&` on the same base place -> ViewConflict naming `F_HEAT`!
        assert_eq!(
            scope.check_call(
                &[
                    ScopedCallArg { param_idx: 0, base_place: state_a, target_view: v_clobbers_heat },
                    ScopedCallArg { param_idx: 1, base_place: state_a, target_view: v_heat_shared },
                ],
                alloc,
            ),
            Err(ViewCheckError::ViewConflict {
                param_a: 0,
                param_b: 1,
                overlap: FieldSet::singleton(F_HEAT),
            })
        );

        // 3. Same overlapping `&mut` views on DIFFERENT base places (`state_a` vs `state_b`) -> OK!
        assert_eq!(
            scope.check_call(
                &[
                    ScopedCallArg { param_idx: 0, base_place: state_a, target_view: v_clobbers_heat },
                    ScopedCallArg { param_idx: 1, base_place: state_b, target_view: v_heat_flags },
                ],
                alloc,
            ),
            Ok(())
        );

        // 4. Escalating `&ExportState` (`Shared`) to `&mut ExportState.{...}` -> InvalidNarrowing!
        assert_eq!(
            scope.check_call(
                &[ScopedCallArg {
                    param_idx: 0,
                    base_place: ro_state,
                    target_view: v_clobbers_heat,
                }],
                alloc,
            ),
            Err(ViewCheckError::InvalidNarrowing {
                have: PlaceViewTy::whole_shared(EXPORT_STATE),
                want: v_clobbers_heat,
            })
        );

        // 5. Partial view cannot widen to a field outside its own FieldSet.
        let mark = scope.push_scope();
        let partial = BasePlaceId::of_pat(PatId(4));
        scope.bind_place(partial, v_clobbers_heat);
        assert_eq!(
            scope.check_narrow(partial, v_heat_flags),
            Err(ViewCheckError::InvalidNarrowing {
                have: v_clobbers_heat,
                want: v_heat_flags,
            })
        );
        // Narrowing `&mut {clobbers, heat}` to `&{heat}` succeeds.
        assert_eq!(scope.check_narrow(partial, v_heat_shared), Ok(v_heat_shared));

        // 6. Splitting a partial view in scope produces two disjoint sub-bindings.
        let left_p = BasePlaceId::of_pat(PatId(5));
        let right_p = BasePlaceId::of_pat(PatId(6));
        let split_res = scope.split_place(partial, left_p, FieldSet::singleton(F_CLOBBERS), right_p);
        let Ok((left_v, right_v)) = split_res else {
            panic!("valid view split must succeed");
        };
        assert_eq!(left_v, PlaceViewTy::unique(EXPORT_STATE, FieldSet::singleton(F_CLOBBERS)));
        assert_eq!(right_v, PlaceViewTy::unique(EXPORT_STATE, FieldSet::singleton(F_HEAT)));
        assert_eq!(scope.check_field_access(left_p, F_CLOBBERS, ViewMut::Mut), Ok(()));
        assert_eq!(scope.check_field_access(right_p, F_HEAT, ViewMut::Mut), Ok(()));
        assert_eq!(
            scope.check_field_access(left_p, F_HEAT, ViewMut::Shared),
            Err(ViewCheckError::FieldOutsideView {
                field: F_HEAT,
                allowed: FieldSet::singleton(F_CLOBBERS),
            })
        );

        scope.pop_scope(mark);
        assert_eq!(scope.lookup(partial), None);
    }
}
