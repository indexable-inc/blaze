//! Safe, Movable, `Pin`-Free `'self` Self-Referential Struct Verifier (`blaze-borrow::self_ref`).
//!
//! Enables zero-`unsafe`, freely movable self-referential structs in Blaze — such as
//! `struct ParsedFile { bytes: Box<[u8]>, tokens: Vec<&'self str>, cursor: usize }` — by
//! statically verifying three orthogonal soundness invariants:
//!
//! 1. **Stable-Address Backing Check:**
//!    - Raw absolute-address `'self` references (`&'self T`, `&'self str`, `Vec<&'self T>`) are
//!      accepted ONLY when targeting a [`BackingKind::HeapStable`] owner field (`Box<[T]>`,
//!      `Vec<T>`, `String`, `Arena`, `VirtualStackAlloc`, `TenantMemorySlice`, or
//!      `#[blaze::stable_backing]`), because moving the struct moves only the pointer word while
//!      the pointee stays at a fixed address.
//!    - Offset-relative pointers (`RelPtr<'self, T>`) are accepted against both
//!      [`BackingKind::HeapStable`] and [`BackingKind::RelPtrSlab`] owners.
//!    - Raw `'self` references into [`BackingKind::InlineMovable`] stack-inline arrays/structs are
//!      statically refused ([`SelfRefError::UnstableInlineBacking`]).
//! 2. **Acyclic Dependency Graph & Canonical Topological Drop Order:**
//!    - Computes a deterministic drop schedule ([`VerifiedSelfRefPlan::drop_order`]) via Kahn's
//!      algorithm where **every `'self`-dependent field drops strictly before its backing owner**.
//!    - Rejects any direct or transitive self-referential cycle (`a -> ... -> a`) with
//!      [`SelfRefError::CyclicSelfDependency`].
//! 3. **View-Type Owner Immutability ([`check_self_field_access`]):**
//!    - Integrates directly with [`FieldSet`] and [`FieldView`] (`blaze_typeck`): permits shared
//!      reads (`&self.owner`, `&self.dependent`), mutable borrows of unrelated or non-owner fields
//!      (`&mut self.cursor`), and whole-struct moves (no `Pin`!), while statically refusing
//!      `&mut self.owner` or moving `self.owner` out while any `'self` dependent exists
//!      ([`SelfRefError::OwnerMutatedWhileBorrowed`]).

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_typeck::{FieldSet, FieldView};

/// 0-based struct field index within a `'self`-referential struct (`0..256`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FieldIdx(pub u16);

impl FieldIdx {
    /// Constructs a [`FieldIdx`] from its 0-based position.
    #[inline]
    pub const fn new(index: u16) -> Self {
        Self(index)
    }

    /// Raw 0-based field position.
    #[inline]
    pub const fn index(self) -> u16 {
        self.0
    }
}

impl fmt::Display for FieldIdx {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "field#{}", self.0)
    }
}

/// Address-stability classification of a struct field that may serve as a `'self` owner.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BackingKind {
    /// Address-stable heap or virtual-memory slab owner (`Box<[T]>`, `Vec<T>`, `String`, `Arena`,
    /// `VirtualStackAlloc`, `TenantMemorySlice`, or `#[blaze::stable_backing]`).
    /// Bitwise-moving the struct leaves the backing buffer's virtual address unchanged.
    HeapStable,
    /// Inline slab accessed exclusively via base-relative offsets (`RelPtr<'self, T>`).
    /// Moving the struct moves the slab and offsets together, keeping every relative offset valid.
    RelPtrSlab,
    /// Ordinary stack-inline array or struct (`[u8; N]`, inline aggregate).
    /// Moving the struct relocates its bytes; raw `&'self` references into it are REFUSED.
    InlineMovable,
}

/// Form of `'self` reference stored in a dependent field.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SelfBorrowKind {
    /// Raw absolute-address reference (`&'self T`, `&'self str`, `Vec<&'self T>`).
    /// Sound ONLY when targeting a [`BackingKind::HeapStable`] owner field.
    RawRef,
    /// Base-relative offset pointer (`RelPtr<'self, T>`).
    /// Sound against both [`BackingKind::HeapStable`] and [`BackingKind::RelPtrSlab`] owners.
    RelPtr,
}

/// Specification of one field in a self-referential struct.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SelfRefFieldSpec {
    /// 0-based field index (must form a permutation of `0..fields.len()`).
    pub index: FieldIdx,
    /// Address-stability classification of this field's storage.
    pub backing: BackingKind,
    /// Whether this field has a non-trivial destructor.
    pub needs_drop: bool,
}

/// One `'self` borrow dependency from `dependent` into backing owner `owner`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SelfRefEdge {
    /// Field holding the `'self` borrow (e.g. `tokens: Vec<&'self str>`).
    pub dependent: FieldIdx,
    /// Backing owner field borrowed by `dependent` (e.g. `bytes: Box<[u8]>`).
    pub owner: FieldIdx,
    /// Whether the borrow is a raw absolute `&'self` reference or a relative `RelPtr<'self, T>`.
    pub borrow_kind: SelfBorrowKind,
}

/// Complete specification of a candidate `'self`-referential struct submitted to
/// [`verify_self_ref_struct`].
#[derive(Clone, Copy, Debug)]
pub struct SelfRefStructSpec<'s> {
    /// Unique struct definition identifier (for diagnostics and region-lattice linkage).
    pub struct_id: u32,
    /// All fields of the struct (`0..fields.len()`, at most `FieldSet::MAX_FIELDS = 256`).
    pub fields: &'s [SelfRefFieldSpec],
    /// All `'self` borrow dependencies between fields of this struct.
    pub edges: &'s [SelfRefEdge],
}

/// Error emitted when a `'self`-referential struct or field access violates soundness.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SelfRefError {
    /// Allocation of the bounded drop schedule failed.
    DropOrderAllocation { count: usize, cause: blaze_own::AllocFailure },
    /// Struct has more fields than [`FieldSet::MAX_FIELDS`] (256).
    TooManyFields { count: usize, max: u16 },
    /// Field index in [`SelfRefStructSpec::fields`] is duplicated or out of range `0..len`.
    InvalidFieldSpec { field: FieldIdx },
    /// Dependency edge references a field index not declared in [`SelfRefStructSpec::fields`].
    UnknownField { field: FieldIdx },
    /// `'self` borrow targets a field whose [`BackingKind`] cannot keep pointers valid across moves.
    UnstableInlineBacking {
        dependent: FieldIdx,
        owner: FieldIdx,
        backing: BackingKind,
        borrow_kind: SelfBorrowKind,
    },
    /// Self-referential dependency graph contains a cycle (`a -> ... -> a` or self-edge `a -> a`).
    CyclicSelfDependency { cycle_field: FieldIdx },
    /// Attempted `&mut self.owner` or partial move of `self.owner` while `'self` dependents exist.
    OwnerMutatedWhileBorrowed { owner: FieldIdx, dependent_fields: FieldSet },
    /// Attempted `&mut self.dependent` on a `'self`-dependent field (which would allow
    /// `core::mem::swap` or `core::mem::take` to detach it from its owner and cause UAF).
    DependentMutated { dependent: FieldIdx, owner_fields: FieldSet },
    /// Attempted to partially move a `'self`-dependent field out of its owning struct.
    DependentMovedOut { dependent: FieldIdx, owner_fields: FieldSet },
}

impl fmt::Display for SelfRefError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            SelfRefError::DropOrderAllocation { count, cause } => {
                write!(f, "could not allocate drop order for {count} fields: {cause}")
            }
            SelfRefError::TooManyFields { count, max } => {
                write!(f, "self-referential struct has {count} fields, exceeding max {max}")
            }
            SelfRefError::InvalidFieldSpec { field } => {
                write!(f, "invalid or duplicate field specification for {field}")
            }
            SelfRefError::UnknownField { field } => {
                write!(f, "self-referential edge references unknown {field}")
            }
            SelfRefError::UnstableInlineBacking { dependent, owner, backing, borrow_kind } => {
                write!(
                    f,
                    "{dependent} cannot hold {borrow_kind:?} into {owner} with {backing:?} backing — use a heap-stable backing (Box/Vec/String/Arena) or RelPtr<'self, T> on a RelPtrSlab"
                )
            }
            SelfRefError::CyclicSelfDependency { cycle_field } => {
                write!(f, "cyclic `'self` field dependency involving {cycle_field}")
            }
            SelfRefError::OwnerMutatedWhileBorrowed { owner, .. } => {
                write!(
                    f,
                    "cannot mutably borrow or move out `'self` owner {owner} while dependent fields borrow it"
                )
            }
            SelfRefError::DependentMutated { dependent, .. } => {
                write!(
                    f,
                    "cannot take `&mut` reference to `'self`-dependent {dependent} — `mem::swap`/`mem::take` could detach it from its owner"
                )
            }
            SelfRefError::DependentMovedOut { dependent, .. } => {
                write!(
                    f,
                    "cannot move `'self`-dependent {dependent} out of its owning struct"
                )
            }
        }
    }
}

/// Verified movability, field-role sets, and canonical drop plan for a `'self` struct.
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedSelfRefPlan {
    /// Struct definition identifier.
    pub struct_id: u32,
    /// `true` iff the whole struct may be moved freely by value without `Pin`.
    pub is_movable: bool,
    /// All fields of the struct (`0..n_fields`).
    pub all_fields: FieldSet,
    /// Backing owner fields borrowed by at least one `'self` dependent (locked from `&mut` / move).
    pub owner_fields: FieldSet,
    /// Dependent fields carrying at least one `'self` borrow into an owner field.
    pub dependent_fields: FieldSet,
    /// Fields that are neither `'self` owners nor dependents (freely `&mut`-accessible).
    pub unrelated_fields: FieldSet,
    /// Canonical drop schedule: EVERY dependent field appears strictly before its owner(s).
    pub drop_order: Vec<FieldIdx>,
}

impl VerifiedSelfRefPlan {
    /// Returns the maximal view-type permission (`FieldView`) safely derivable from `&mut Self`:
    /// all fields are readable, while only unrelated fields (neither `'self` owners nor `'self`
    /// dependents) are writable so neither owner mutation nor `mem::swap`/`mem::take` detachment
    /// of a `'self` dependent can occur.
    #[inline]
    pub const fn safe_mutable_view(&self) -> FieldView {
        FieldView::new(self.all_fields, self.unrelated_fields)
    }

    /// Returns the drop position (`0..drop_order.len()`) of `field`, if present.
    pub fn drop_position(&self, field: FieldIdx) -> Option<usize> {
        self.drop_order.as_slice().iter().position(|&f| f == field)
    }
}

/// One field-level or whole-struct access checked against a [`VerifiedSelfRefPlan`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SelfFieldAccess {
    /// Partial-borrow view access (`&self.{owner, dep, mut cursor}`), integrated with [`FieldView`].
    View(FieldView),
    /// Shared read borrow of one field (`&self.f`).
    SharedField(FieldIdx),
    /// Mutable borrow of one field (`&mut self.f`).
    MutField(FieldIdx),
    /// Partial move of one field out of the struct (`let x = self.f;`).
    MoveField(FieldIdx),
    /// Moving the entire self-referential struct by value (`let moved = self;`).
    MoveWholeStruct,
}

/// Statically verifies a candidate `'self`-referential struct specification:
///
/// 1. Validates stable-address backing for every `'self` borrow edge
///    (`RawRef` requires `HeapStable`; `RelPtr` requires `HeapStable | RelPtrSlab`).
/// 2. Validates acyclicity of the `'self` dependency graph and computes a deterministic
///    topological [`VerifiedSelfRefPlan::drop_order`] where every dependent drops strictly before
///    every backing owner it borrows.
/// 3. Computes [`VerifiedSelfRefPlan::owner_fields`], [`VerifiedSelfRefPlan::dependent_fields`],
///    and [`VerifiedSelfRefPlan::unrelated_fields`] for zero-cost view-type access checking.
///
/// Shared access keeps the drop schedule paired with its original allocator. Callers
/// cannot dismiss the guard or swap schedules between plans from different allocators.
pub fn verify_self_ref_struct<'a>(
    spec: &SelfRefStructSpec<'_>,
    alloc: Alloc<'a>,
) -> Result<impl core::ops::Deref<Target = VerifiedSelfRefPlan> + 'a, SelfRefError> {
    const MAX_FIELDS_USIZE: usize = 256;
    let n = spec.fields.len();
    if n > MAX_FIELDS_USIZE {
        return Err(SelfRefError::TooManyFields { count: n, max: FieldSet::MAX_FIELDS });
    }
    let Ok(n_u16) = u16::try_from(n) else {
        return Err(SelfRefError::TooManyFields { count: n, max: FieldSet::MAX_FIELDS });
    };

    let mut seen = FieldSet::EMPTY;
    let mut backings = [BackingKind::InlineMovable; MAX_FIELDS_USIZE];
    for f in spec.fields {
        if f.index.0 >= n_u16 || seen.contains(f.index.0) {
            return Err(SelfRefError::InvalidFieldSpec { field: f.index });
        }
        seen = seen.with(f.index.0);
        backings[usize::from(f.index.0)] = f.backing;
    }

    let mut owner_fields = FieldSet::EMPTY;
    let mut dependent_fields = FieldSet::EMPTY;
    let mut dep_to_owners = [FieldSet::EMPTY; MAX_FIELDS_USIZE];
    let mut in_degree = [0u16; MAX_FIELDS_USIZE];

    for edge in spec.edges {
        if !seen.contains(edge.dependent.0) {
            return Err(SelfRefError::UnknownField { field: edge.dependent });
        }
        if !seen.contains(edge.owner.0) {
            return Err(SelfRefError::UnknownField { field: edge.owner });
        }
        if edge.dependent == edge.owner {
            return Err(SelfRefError::CyclicSelfDependency { cycle_field: edge.dependent });
        }

        let owner_backing = backings[usize::from(edge.owner.0)];
        let backing_ok = match edge.borrow_kind {
            SelfBorrowKind::RawRef => matches!(owner_backing, BackingKind::HeapStable),
            SelfBorrowKind::RelPtr => {
                matches!(owner_backing, BackingKind::HeapStable | BackingKind::RelPtrSlab)
            }
        };
        if !backing_ok {
            return Err(SelfRefError::UnstableInlineBacking {
                dependent: edge.dependent,
                owner: edge.owner,
                backing: owner_backing,
                borrow_kind: edge.borrow_kind,
            });
        }

        let dep_ix = usize::from(edge.dependent.0);
        let own_ix = usize::from(edge.owner.0);
        if !dep_to_owners[dep_ix].contains(edge.owner.0) {
            dep_to_owners[dep_ix] = dep_to_owners[dep_ix].with(edge.owner.0);
            in_degree[own_ix] = in_degree[own_ix].saturating_add(1);
            owner_fields = owner_fields.with(edge.owner.0);
            dependent_fields = dependent_fields.with(edge.dependent.0);
        }
    }

    // Kahn's algorithm with deterministic lowest-FieldIdx tie-breaking:
    // A field with `in_degree == 0` has no remaining live dependents and is safe to drop next.
    let mut remaining = seen;
    let mut ready = seen.difference(owner_fields);
    let order = with alloc = alloc { Vec::<FieldIdx>::try_with_capacity(n) }
        .map_err(|cause| SelfRefError::DropOrderAllocation { count: n, cause })?;
    let mut drop_order = LinearGuard::new(order, move |order: Vec<FieldIdx>| order.drop_with(alloc));

    while let Some(field) = ready.first_set() {
        let bit = FieldSet::singleton(field);
        ready = ready.difference(bit);
        remaining = remaining.difference(bit);
        with alloc = alloc { drop_order.push(FieldIdx(field)); }

        // Release prerequisites on every owner borrowed by `field`.
        let mut rem_owners = dep_to_owners[usize::from(field)];
        while let Some(owner_idx) = rem_owners.first_set() {
            rem_owners = rem_owners.difference(FieldSet::singleton(owner_idx));
            let own_slot = usize::from(owner_idx);
            in_degree[own_slot] = in_degree[own_slot].saturating_sub(1);
            if in_degree[own_slot] == 0 {
                ready = ready.with(owner_idx);
            }
        }
    }
    if let Some(field) = remaining.first_set() {
        return Err(SelfRefError::CyclicSelfDependency { cycle_field: FieldIdx(field) });
    }

    let unrelated_fields = seen.difference(owner_fields.union(dependent_fields));

    let plan = VerifiedSelfRefPlan {
        struct_id: spec.struct_id,
        is_movable: true,
        all_fields: seen,
        owner_fields,
        dependent_fields,
        unrelated_fields,
        drop_order: LinearGuard::dismiss(drop_order),
    };
    Ok(LinearGuard::new(plan, move |plan: VerifiedSelfRefPlan| plan.drop_order.drop_with(alloc)))
}

/// Checks whether `access` on a verified `'self`-referential struct preserves owner immutability
/// and self-borrow soundness.
///
/// - Allows `&self.owner`, `&self.dependent`, `&mut self.unrelated`, unrelated `&mut` views, and
///   moving the whole struct by value (`SelfFieldAccess::MoveWholeStruct`).
/// - Refuses `&mut self.owner`, any [`FieldView`] with `writable ∩ owner_fields != ∅`, or moving
///   `self.owner` out (`SelfRefError::OwnerMutatedWhileBorrowed`).
/// - Refuses `&mut self.dependent` or any [`FieldView`] with `writable ∩ dependent_fields != ∅`
///   (`SelfRefError::DependentMutated`), preventing `mem::swap`/`mem::take` detachment UAF.
/// - Refuses partially moving a `'self`-dependent field out of its owning struct
///   (`SelfRefError::DependentMovedOut`), and rejects out-of-range field indices
///   (`SelfRefError::UnknownField`).
pub fn check_self_field_access(
    plan: &VerifiedSelfRefPlan,
    access: SelfFieldAccess,
) -> Result<(), SelfRefError> {
    match access {
        SelfFieldAccess::MoveWholeStruct => Ok(()),
        SelfFieldAccess::SharedField(field) => {
            if !plan.all_fields.contains(field.0) {
                Err(SelfRefError::UnknownField { field })
            } else {
                Ok(())
            }
        }
        SelfFieldAccess::MutField(field) | SelfFieldAccess::MoveField(field) => {
            if !plan.all_fields.contains(field.0) {
                Err(SelfRefError::UnknownField { field })
            } else if plan.owner_fields.contains(field.0) {
                Err(SelfRefError::OwnerMutatedWhileBorrowed {
                    owner: field,
                    dependent_fields: plan.dependent_fields,
                })
            } else if plan.dependent_fields.contains(field.0) {
                Err(if matches!(access, SelfFieldAccess::MoveField(_)) {
                    SelfRefError::DependentMovedOut { dependent: field, owner_fields: plan.owner_fields }
                } else {
                    SelfRefError::DependentMutated { dependent: field, owner_fields: plan.owner_fields }
                })
            } else {
                Ok(())
            }
        }
        SelfFieldAccess::View(view) => {
            // ALL in the read mask does not make an explicit write mask a
            // whole-struct borrow. Validate its indices independently.
            let explicit = if view.is_whole() {
                FieldSet::EMPTY
            } else if view.readable == FieldSet::ALL {
                view.writable
            } else {
                view.readable.union(view.writable)
            };
            if let Some(bad_idx) = explicit.difference(plan.all_fields).first_set() {
                return Err(SelfRefError::UnknownField { field: FieldIdx(bad_idx) });
            }
            let mutated_owners = view.writable.intersect(plan.owner_fields);
            if let Some(owner_idx) = mutated_owners.first_set() {
                return Err(SelfRefError::OwnerMutatedWhileBorrowed {
                    owner: FieldIdx(owner_idx),
                    dependent_fields: plan.dependent_fields,
                });
            }
            let mutated_deps = view.writable.intersect(plan.dependent_fields);
            if let Some(dep_idx) = mutated_deps.first_set() {
                return Err(SelfRefError::DependentMutated {
                    dependent: FieldIdx(dep_idx),
                    owner_fields: plan.owner_fields,
                });
            }
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;
    use blaze_typeck::{FieldSet, FieldView};

    use super::{
        BackingKind, FieldIdx, SelfBorrowKind, SelfFieldAccess, SelfRefEdge, SelfRefError,
        SelfRefFieldSpec, SelfRefStructSpec, check_self_field_access, verify_self_ref_struct,
    };

    #[test]
    fn parsed_file_with_heap_stable_bytes_is_movable_and_drops_tokens_before_bytes() {
        let h = heap();
        // struct ParsedFile { bytes: Box<[u8]>, tokens: Vec<&'self str> }
        let fields = [
            SelfRefFieldSpec {
                index: FieldIdx::new(0),
                backing: BackingKind::HeapStable,
                needs_drop: true,
            },
            SelfRefFieldSpec {
                index: FieldIdx::new(1),
                backing: BackingKind::HeapStable,
                needs_drop: true,
            },
        ];
        let edges = [SelfRefEdge {
            dependent: FieldIdx::new(1),
            owner: FieldIdx::new(0),
            borrow_kind: SelfBorrowKind::RawRef,
        }];
        let spec = SelfRefStructSpec { struct_id: 42, fields: &fields, edges: &edges };

        let plan = crate::must_ok(
            verify_self_ref_struct(&spec, h.alloc()),
            "ParsedFile with Box<[u8]> backing must verify",
        );
        assert!(plan.is_movable);
        assert_eq!(plan.drop_order.as_slice(), &[FieldIdx::new(1), FieldIdx::new(0)]);
        assert_eq!(plan.owner_fields, FieldSet::singleton(0));
        assert_eq!(plan.dependent_fields, FieldSet::singleton(1));
        assert_eq!(plan.unrelated_fields, FieldSet::EMPTY);
        assert_eq!(check_self_field_access(&plan, SelfFieldAccess::MoveWholeStruct), Ok(()));
    }

    #[test]
    fn inline_array_with_raw_self_ref_rejected_while_rel_ptr_on_slab_accepted() {
        let h = heap();
        // Negative: inline `[u8; 64]` with raw `&'self str` MUST be rejected!
        let inline_fields = [
            SelfRefFieldSpec {
                index: FieldIdx::new(0),
                backing: BackingKind::InlineMovable,
                needs_drop: false,
            },
            SelfRefFieldSpec {
                index: FieldIdx::new(1),
                backing: BackingKind::InlineMovable,
                needs_drop: false,
            },
        ];
        let raw_edges = [SelfRefEdge {
            dependent: FieldIdx::new(1),
            owner: FieldIdx::new(0),
            borrow_kind: SelfBorrowKind::RawRef,
        }];
        let bad_spec =
            SelfRefStructSpec { struct_id: 1, fields: &inline_fields, edges: &raw_edges };
        assert_eq!(
            verify_self_ref_struct(&bad_spec, h.alloc()).err(),
            Some(SelfRefError::UnstableInlineBacking {
                dependent: FieldIdx::new(1),
                owner: FieldIdx::new(0),
                backing: BackingKind::InlineMovable,
                borrow_kind: SelfBorrowKind::RawRef,
            })
        );

        // Positive: `RelPtr<'self, T>` on an inline `RelPtrSlab` IS accepted and movable!
        let slab_fields = [
            SelfRefFieldSpec {
                index: FieldIdx::new(0),
                backing: BackingKind::RelPtrSlab,
                needs_drop: false,
            },
            SelfRefFieldSpec {
                index: FieldIdx::new(1),
                backing: BackingKind::InlineMovable,
                needs_drop: false,
            },
        ];
        let rel_edges = [SelfRefEdge {
            dependent: FieldIdx::new(1),
            owner: FieldIdx::new(0),
            borrow_kind: SelfBorrowKind::RelPtr,
        }];
        let ok_spec = SelfRefStructSpec { struct_id: 2, fields: &slab_fields, edges: &rel_edges };
        let plan = crate::must_ok(
            verify_self_ref_struct(&ok_spec, h.alloc()),
            "RelPtr<'self, T> into RelPtrSlab must verify",
        );
        assert!(plan.is_movable);
        assert_eq!(plan.drop_order.as_slice(), &[FieldIdx::new(1), FieldIdx::new(0)]);

        // Raw `&'self` into `RelPtrSlab` is STILL rejected (only `RelPtr` is move-invariant on inline slabs).
        let raw_on_slab =
            SelfRefStructSpec { struct_id: 3, fields: &slab_fields, edges: &raw_edges };
        assert_eq!(
            verify_self_ref_struct(&raw_on_slab, h.alloc()).err(),
            Some(SelfRefError::UnstableInlineBacking {
                dependent: FieldIdx::new(1),
                owner: FieldIdx::new(0),
                backing: BackingKind::RelPtrSlab,
                borrow_kind: SelfBorrowKind::RawRef,
            })
        );
    }

    #[test]
    fn owner_mutation_refused_while_unrelated_cursor_mutation_and_shared_reads_allowed() {
        let h = heap();
        // struct Lexer { bytes: Box<[u8]> (0), tokens: Vec<&'self str> (1), cursor: usize (2) }
        let fields = [
            SelfRefFieldSpec {
                index: FieldIdx::new(0),
                backing: BackingKind::HeapStable,
                needs_drop: true,
            },
            SelfRefFieldSpec {
                index: FieldIdx::new(1),
                backing: BackingKind::HeapStable,
                needs_drop: true,
            },
            SelfRefFieldSpec {
                index: FieldIdx::new(2),
                backing: BackingKind::InlineMovable,
                needs_drop: false,
            },
        ];
        let edges = [SelfRefEdge {
            dependent: FieldIdx::new(1),
            owner: FieldIdx::new(0),
            borrow_kind: SelfBorrowKind::RawRef,
        }];
        let spec = SelfRefStructSpec { struct_id: 9, fields: &fields, edges: &edges };
        let plan = crate::must_ok(verify_self_ref_struct(&spec, h.alloc()), "Lexer must verify");

        // Shared reads on owner, dependent, and unrelated fields all succeed.
        assert_eq!(check_self_field_access(&plan, SelfFieldAccess::SharedField(FieldIdx(0))), Ok(()));
        assert_eq!(check_self_field_access(&plan, SelfFieldAccess::SharedField(FieldIdx(1))), Ok(()));
        assert_eq!(check_self_field_access(&plan, SelfFieldAccess::SharedField(FieldIdx(2))), Ok(()));

        // Mutating unrelated `self.cursor` (field 2) is ALLOWED.
        assert_eq!(check_self_field_access(&plan, SelfFieldAccess::MutField(FieldIdx(2))), Ok(()));
        // View `&self.{bytes, tokens, mut cursor}` is ALLOWED.
        let safe_view = FieldView::new(FieldSet::from_fields(&[0, 1, 2]), FieldSet::singleton(2));
        assert_eq!(check_self_field_access(&plan, SelfFieldAccess::View(safe_view)), Ok(()));
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::View(plan.safe_mutable_view())),
            Ok(())
        );

        // Mutating `self.bytes` (field 0) is REFUSED!
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::MutField(FieldIdx(0))),
            Err(SelfRefError::OwnerMutatedWhileBorrowed {
                owner: FieldIdx(0),
                dependent_fields: FieldSet::singleton(1),
            })
        );
        // Moving `self.bytes` out is REFUSED!
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::MoveField(FieldIdx(0))),
            Err(SelfRefError::OwnerMutatedWhileBorrowed {
                owner: FieldIdx(0),
                dependent_fields: FieldSet::singleton(1),
            })
        );
        // Moving `self.tokens` out detached from `self.bytes` is REFUSED!
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::MoveField(FieldIdx(1))),
            Err(SelfRefError::DependentMovedOut {
                dependent: FieldIdx(1),
                owner_fields: FieldSet::singleton(0),
            })
        );
        // Mutating `self.tokens` (field 1, `'self`-dependent) is ALSO REFUSED to prevent
        // `core::mem::swap`/`core::mem::take` from detaching it from `self.bytes`!
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::MutField(FieldIdx(1))),
            Err(SelfRefError::DependentMutated {
                dependent: FieldIdx(1),
                owner_fields: FieldSet::singleton(0),
            })
        );
        // Whole-struct shared `&Self` view is ALLOWED; whole-struct `&mut Self` is REFUSED.
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::View(FieldView::WHOLE_SHARED)),
            Ok(())
        );
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::View(FieldView::WHOLE_MUT)),
            Err(SelfRefError::OwnerMutatedWhileBorrowed {
                owner: FieldIdx(0),
                dependent_fields: FieldSet::singleton(1),
            })
        );
        // Out-of-bounds field index is REFUSED (`UnknownField`).
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::SharedField(FieldIdx(99))),
            Err(SelfRefError::UnknownField { field: FieldIdx(99) })
        );
        // View `&mut self.{bytes, cursor}` mutates owner -> REFUSED!
        let bad_view = FieldView::unique(FieldSet::from_fields(&[0, 2]));
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::View(bad_view)),
            Err(SelfRefError::OwnerMutatedWhileBorrowed {
                owner: FieldIdx(0),
                dependent_fields: FieldSet::singleton(1),
            })
        );
        // View `&self.{bytes, mut tokens}` mutates dependent -> REFUSED!
        let bad_dep_view = FieldView::new(FieldSet::from_fields(&[0, 1]), FieldSet::singleton(1));
        assert_eq!(
            check_self_field_access(&plan, SelfFieldAccess::View(bad_dep_view)),
            Err(SelfRefError::DependentMutated {
                dependent: FieldIdx(1),
                owner_fields: FieldSet::singleton(0),
            })
        );
    }

    #[test]
    fn cyclic_self_dependencies_rejected_and_three_level_chain_drops_in_order() {
        let h = heap();
        let fields = [
            SelfRefFieldSpec {
                index: FieldIdx::new(0),
                backing: BackingKind::HeapStable,
                needs_drop: true,
            },
            SelfRefFieldSpec {
                index: FieldIdx::new(1),
                backing: BackingKind::HeapStable,
                needs_drop: true,
            },
        ];
        // Mutual cycle: 0 <-> 1.
        let cyclic_edges = [
            SelfRefEdge {
                dependent: FieldIdx::new(0),
                owner: FieldIdx::new(1),
                borrow_kind: SelfBorrowKind::RawRef,
            },
            SelfRefEdge {
                dependent: FieldIdx::new(1),
                owner: FieldIdx::new(0),
                borrow_kind: SelfBorrowKind::RawRef,
            },
        ];
        let cyclic_spec =
            SelfRefStructSpec { struct_id: 77, fields: &fields, edges: &cyclic_edges };
        assert_eq!(
            verify_self_ref_struct(&cyclic_spec, h.alloc()).err(),
            Some(SelfRefError::CyclicSelfDependency { cycle_field: FieldIdx::new(0) })
        );

        // Acyclic 3-level chain: cursor(2) -> index(1) -> bytes(0) => drop [2, 1, 0].
        let chain_fields = [
            SelfRefFieldSpec {
                index: FieldIdx::new(0),
                backing: BackingKind::HeapStable,
                needs_drop: true,
            },
            SelfRefFieldSpec {
                index: FieldIdx::new(1),
                backing: BackingKind::HeapStable,
                needs_drop: true,
            },
            SelfRefFieldSpec {
                index: FieldIdx::new(2),
                backing: BackingKind::InlineMovable,
                needs_drop: false,
            },
        ];
        let chain_edges = [
            SelfRefEdge {
                dependent: FieldIdx::new(1),
                owner: FieldIdx::new(0),
                borrow_kind: SelfBorrowKind::RawRef,
            },
            SelfRefEdge {
                dependent: FieldIdx::new(2),
                owner: FieldIdx::new(1),
                borrow_kind: SelfBorrowKind::RawRef,
            },
        ];
        let chain_spec =
            SelfRefStructSpec { struct_id: 78, fields: &chain_fields, edges: &chain_edges };
        let plan = crate::must_ok(verify_self_ref_struct(&chain_spec, h.alloc()), "chain must verify");
        assert_eq!(
            plan.drop_order.as_slice(),
            &[FieldIdx::new(2), FieldIdx::new(1), FieldIdx::new(0)]
        );
        // Middle node `index(1)` is ALSO an owner for `cursor(2)` -> mutating it is refused!
        assert!(check_self_field_access(&plan, SelfFieldAccess::MutField(FieldIdx(1))).is_err());
    }
}
