//! What the solver asks of the term arena (solve.md, "The seams"): blaze-ty implements it; the
//! tests' arena (`testing::TestTys`) is its model. Every operation is iterative in the arena
//! (no recursion on a term's depth) and allocates only in the arena's own pools.

use blaze_own::{Alloc, Vec};

use crate::error::SolveError;
use crate::term::{Def, FnPtrHeader, Flags, List, Markers, Ty, TyKind, VarKind};

/// How `Tys::unify` treats an alias.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relate {
    /// A non-rigid alias (`Rigid::No`) against a term other than itself is deferred: the
    /// solver emits `Projection { alias, term: fresh }` and relates `fresh` with the other side
    /// (rustc_type_ir relate/solver_relating.rs, the `IsRigid::No` arms of `tys`). A rigid
    /// alias relates by structure, a variable binding to it.
    Lazy,
    /// Every alias, rigid or not, relates by structure and nothing is deferred: how a
    /// response's values are applied (rustc_next_trait_solver canonical/mod.rs,
    /// `ResponseRelating` in `unify_query_var_values`: "always structurally relate aliases").
    Structural,
}

/// Signature data independent of ABI and of which slots occur in the body.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FnBinder {
    pub bound_vars: u16,
    pub effects: Option<u16>,
}

/// The arena of terms with its inference table.
///
/// Contracts the solver relies on:
/// - Constructors hash-cons the full term, including function binders and region scopes.
///   Handle equality is term equality for terms without inference variables. Comparing
///   `kind` alone can miss those distinctions.
/// - `kind` is one level, unresolved: a bound variable is still `Infer`; `shallow_resolve`
///   follows bindings at the top.
/// - `unify` is structural: variables bind (with the occurs check; an int variable binds only
///   to an integer type or int variable, a float one likewise), region bindings depend on
///   `REGIONS_BIND`, `Error` relates to
///   anything, and with `Relate::Lazy`, where one side is a non-rigid alias and the other is
///   not the identical term, the pair (alias first) is pushed to `deferred` and counted as
///   related (see [`Relate`]). On `Ok(false)` nothing stays bound (the arena rolls back its
///   own partial work) and `deferred` is as it was.
/// - `flags` sets `HAS_NON_RIGID_ALIAS` for a term holding an alias with `Rigid::No`.
/// - Every binding of a variable (to a term or to another variable) appends the variable's
///   index to the binding log; `rollback_to` truncates the log with the bindings.
/// - Snapshots nest in stack order: `commit` of the latest first; `rollback_to` of the latest,
///   or of an older one, which closes every snapshot opened after it (the unwind of a stop).
pub trait Tys {
    /// A snapshot of the inference table and the binding log.
    type Snapshot: Copy;

    /// Whether region inference variables (`VarKind::Region`) can ever be bound in this arena.
    /// When `false`, every region
    /// variable forever canonicalizes to `ReErased` with no entry in `Canon::orig`, so goals
    /// with only region variables are eligible for the plain canonical-input memo.
    const REGIONS_BIND: bool = true;

    fn kind(&self, t: Ty) -> TyKind;
    fn flags(&self, t: Ty) -> Flags;
    /// Logical index of a bound or placeholder slot, without its sort or arena-local escape.
    fn slot_index(&self, _original: Ty, slot: u32) -> u32 {
        slot & !crate::term::CONST_SLOT
    }

    /// Construct a non-region variable from its portable index and sort.
    fn mk_slot(&mut self, bound: bool, level: u32, index: u32, konst: bool) -> Result<Ty, SolveError> {
        if index >= crate::term::CONST_SLOT {
            return Err(SolveError::Limit(crate::error::Limit::Arena));
        }
        let slot = if konst { index | crate::term::CONST_SLOT } else { index };
        self.mk(if bound { TyKind::Bound(level, slot) } else { TyKind::Placeholder(level, slot) })
    }

    /// Canonical parameters must be independent of arena row allocation.
    fn region_param(&self, _original: Ty, index: u32) -> (Option<Def>, u32) {
        (None, index)
    }
    fn mk_region_param(&mut self, scope: Option<Def>, index: u32) -> Result<Ty, SolveError> {
        if scope.is_some() {
            return Err(SolveError::Malformed(crate::error::bad_pred()));
        }
        self.mk(TyKind::ReParam(index))
    }

    fn fn_binder(&self, _ptr: Ty) -> FnBinder {
        FnBinder::default()
    }
    fn mk_fn_ptr(&mut self, io: List, h: FnPtrHeader, binder: FnBinder) -> Result<Ty, SolveError> {
        if binder != FnBinder::default() {
            return Err(SolveError::Malformed(crate::error::bad_pred()));
        }
        self.mk(TyKind::FnPtr(io, h))
    }

    /// Rebuilds a bound variable at a new De Bruijn index, keeping its original term sort.
    fn reindex_bound(&mut self, original: Ty, depth: u32, var: u32) -> Result<Ty, SolveError> {
        if matches!(self.kind(original), TyKind::ReBound(..)) {
            self.mk(TyKind::ReBound(depth, var))
        } else {
            self.mk(TyKind::Bound(depth, var))
        }
    }
    /// Moves the free bound variables of an argument under `by` new binders.
    /// An arena with separate term sorts can preserve the sort using its own shifter.
    fn shift_in(&mut self, scratch: &mut crate::fold::Scratch<'_>, t: Ty, by: u32) -> Result<Ty, SolveError>
    where
        Self: Sized,
    {
        crate::fold::fold_at_depth(self, scratch, t, |tys, _, x, depth| {
            if !tys.flags(x).has(Flags::HAS_BOUND) {
                return Ok(Some(x));
            }
            if let TyKind::Bound(d, i) | TyKind::ReBound(d, i) = tys.kind(x) {
                if d >= depth {
                    let d = d.checked_add(by).ok_or(SolveError::Limit(crate::error::Limit::Walk))?;
                    return Ok(Some(tys.reindex_bound(x, d, i)?));
                }
            }
            Ok(None)
        })
    }
    /// The marker answers kept on `t` (solve.md (c)).
    fn markers(&self, t: Ty) -> Markers;
    fn set_markers(&mut self, t: Ty, m: Markers);
    /// The `i`th term of `l`; `i < l.len`.
    fn list_get(&self, l: List, i: u32) -> Ty;

    fn mk(&mut self, k: TyKind) -> Result<Ty, SolveError>;
    fn mk_list(&mut self, items: &[Ty]) -> Result<List, SolveError>;
    /// A new unbound variable of `kind`, as a term.
    fn fresh(&mut self, kind: VarKind) -> Result<Ty, SolveError>;
    /// `t` with a bound variable at its top replaced by its value, repeatedly.
    fn shallow_resolve(&self, t: Ty) -> Ty;
    /// Relates `a` and `b` (see the trait's contracts). With `Relate::Structural` an alias is
    /// related to another term by its structure like any other term, and nothing is deferred
    /// (the reference's `StructurallyRelateAliases::Yes`, used to apply a response).
    fn unify(&mut self, a: Ty, b: Ty, how: Relate, deferred: &mut Vec<(Ty, Ty), Alloc<'_>>) -> Result<bool, SolveError>;

    fn snapshot(&mut self) -> Self::Snapshot;
    fn rollback_to(&mut self, s: Self::Snapshot);
    fn commit(&mut self, s: Self::Snapshot);

    /// The binding log's length.
    fn bindings_len(&self) -> u32;
    /// The variable index bound at position `i` of the binding log.
    fn binding(&self, i: u32) -> u32;
    /// One past the largest variable index made so far.
    fn var_count(&self) -> u32;
}

#[cfg(test)]
#[test]
fn shifting_free_regions_preserves_sort_and_checks_depth() {
    let mut tys = crate::testing::tys::TestTys::new();
    let mut scratch = crate::fold::Scratch::new_in(blaze_own::testing::heap().alloc());
    let region = tys.mk(TyKind::ReBound(0, 3)).unwrap();
    let shifted = tys.shift_in(&mut scratch, region, 2).unwrap();
    assert_eq!(tys.kind(shifted), TyKind::ReBound(2, 3));
    assert_eq!(tys.shift_in(&mut scratch, shifted, u32::MAX), Err(SolveError::Limit(crate::error::Limit::Walk)));

    let ty = tys.mk(TyKind::Bool).unwrap();
    let local = tys.mk(TyKind::Ref(region, ty, crate::term::Mutbl::Not)).unwrap();
    let outer = tys.mk(TyKind::Ref(shifted, ty, crate::term::Mutbl::Not)).unwrap();
    let sig = tys.mk_list(&[local, outer]).unwrap();
    let ptr = tys.mk(TyKind::FnPtr(sig, crate::term::FnPtrHeader::RUST)).unwrap();
    let moved = tys.shift_in(&mut scratch, ptr, 1).unwrap();
    let TyKind::FnPtr(list, _) = tys.kind(moved) else { panic!("shift changed the binder") };
    assert_eq!(tys.list_get(list, 0), local);
    let TyKind::Ref(r, _, _) = tys.kind(tys.list_get(list, 1)) else { panic!("shift changed the reference") };
    assert_eq!(tys.kind(r), TyKind::ReBound(3, 3));
}
