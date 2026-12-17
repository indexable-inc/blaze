//! Field-level split-borrow view loan checker (`&mut S.{a, b}` + `&S.{c}`) and `Soa<T>`
//! split-column borrow checker (`&mut nodes.col_a` + `&nodes.col_b`).
//!
//! Tracks active partial-borrow view loans per CFG point/scope using a 256-bit zero-alloc
//! [`FieldMask`]. All logic is `#![no_std]`, `#![forbid(unsafe_code)]`, and sans-IO over an
//! explicit caller-named allocator.
#![blaze::sans_io]

use crate::ScratchVec;
use core::alloc::Allocator;
use core::cell::Cell;
use core::fmt;

pub use crate::flow::FieldMask;

/// Mutability of a partial-borrow view loan.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ViewLoanKind {
    /// Shared read-only view borrow (`&S.{a, b}` or `&soa.col_a`).
    Shared,
    /// Exclusive mutable view borrow (`&mut S.{a, b}` or `&mut soa.col_a`).
    Mut,
}

/// One active field-level view loan anchored on `base_local`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ViewLoan {
    pub loan_id: u32,
    pub base_local: u32,
    pub mask: FieldMask,
    pub kind: ViewLoanKind,
    pub point: u32,
}

/// Exact borrow conflict reported when a new view loan, narrowing reborrow, or direct field
/// access violates aliasing rules against an active loan.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ViewLoanConflict {
    /// An active or missing parent ID, or `u32::MAX` when no further IDs can be issued.
    pub existing_loan: u32,
    pub base_local: u32,
    pub overlap_field: u8,
}

impl fmt::Display for ViewLoanConflict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.existing_loan == u32::MAX {
            return write!(f, "invalid or exhausted view loan ID on local _{}", self.base_local);
        }
        write!(
            f,
            "view loan conflict on local _{} field {} against active loan L{}",
            self.base_local, self.overlap_field, self.existing_loan
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ActiveLoan {
    loan: ViewLoan,
    parent: Option<u32>,
}

/// Monotonic loan IDs shared by all branches of one control-flow analysis.
#[derive(Default)]
pub struct ViewLoanCounter {
    next: Cell<u32>,
}

impl ViewLoanCounter {
    /// Start a fresh ID sequence at zero.
    pub const fn new() -> Self {
        Self { next: Cell::new(0) }
    }

    /// Allocate a fresh ID, or return the reserved `u32::MAX` on exhaustion.
    pub fn next_id(&self) -> u32 {
        let id = self.next.get();
        self.next.set(id.saturating_add(1));
        id
    }

    fn issue_id(&self, base_local: u32, mask: FieldMask) -> Result<u32, ViewLoanConflict> {
        match self.next_id() {
            u32::MAX => Err(ViewLoanConflict {
                existing_loan: u32::MAX,
                base_local,
                overlap_field: mask.first_set().unwrap_or(0),
            }),
            id => Ok(id),
        }
    }
}

/// Active field-level split-borrow view loans at a CFG point or lexical scope.
///
/// Supports:
/// - Simultaneous `Shared` + `Shared` on overlapping fields.
/// - Simultaneous `Mut` + `Shared` and `Mut` + `Mut` on **disjoint** [`FieldMask`]s (partial
///   struct views `&mut S.{a, b}` + `&S.{c}` and `Soa<T>` split-column borrows
///   `&mut nodes.col_a` + `&mut nodes.col_b`).
/// - Narrowing reborrows (`reborrow_narrow`) that carve disjoint sub-views out of an active
///   parent view loan without widening its mask or upgrading `Shared` to `Mut`.
/// - CFG branch joins (`merge_branch`) that union active loans from incoming edges.
pub struct ViewLoanSet<'c, A: Allocator> {
    active: ScratchVec<ActiveLoan, A>,
    // Immutable (child, parent) edges sorted by child ID, including killed intermediates.
    lineage: ScratchVec<(u32, u32), A>,
    counter: &'c ViewLoanCounter,
}

impl<'c, A: Allocator> ViewLoanSet<'c, A> {
    /// Create an empty view-loan set in `alloc`.
    #[inline]
    pub fn new_in(counter: &'c ViewLoanCounter, alloc: A) -> Self
    where
        A: Clone,
    {
        Self::with_capacity_in(counter, 0, alloc)
    }

    /// Create an empty view-loan set with preallocated capacity in `alloc`.
    #[inline]
    pub fn with_capacity_in(counter: &'c ViewLoanCounter, capacity: usize, alloc: A) -> Self
    where
        A: Clone,
    {
        Self {
            active: ScratchVec::with_capacity_in(capacity, alloc.clone()),
            lineage: ScratchVec::new_in(alloc),
            counter,
        }
    }

    /// Copy the active loan set into another allocator (e.g., when forking at a CFG branch).
    pub fn clone_in<B: Allocator + Clone>(&self, alloc: B) -> ViewLoanSet<'c, B> {
        let mut branch = ViewLoanSet::with_capacity_in(self.counter, self.active.len(), alloc);
        branch.active.extend_from_slice(&self.active);
        branch.lineage.extend_from_slice(&self.lineage);
        branch
    }

    /// Number of currently active view loans.
    #[inline]
    pub fn len(&self) -> usize {
        self.active.len()
    }

    /// True if no view loans are currently active.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.active.is_empty()
    }

    /// Look up an active loan by its `loan_id`.
    #[inline]
    pub fn get(&self, loan_id: u32) -> Option<ViewLoan> {
        self.active.iter().find(|e| e.loan.loan_id == loan_id).map(|e| e.loan)
    }

    /// Iterate over all currently active view loans.
    #[inline]
    pub fn active_loans(&self) -> impl Iterator<Item = ViewLoan> + '_ {
        self.active.iter().map(|e| e.loan)
    }

    /// Union of all field masks currently borrowed (shared or mutable) on `base_local`.
    pub fn active_mask_for(&self, base_local: u32) -> FieldMask {
        let mut mask = FieldMask::EMPTY;
        for entry in &self.active {
            if entry.loan.base_local == base_local {
                mask = mask.union(entry.loan.mask);
            }
        }
        mask
    }

    /// Clear all active loans while retaining buffer capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.active.clear();
        self.lineage.clear();
    }

    /// Issue a fresh root view loan on `base_local` for `mask` at CFG `point`.
    ///
    /// - Allows `Shared` + `Shared` on overlapping fields.
    /// - Allows `Mut` + `Shared` and `Mut` + `Mut` on disjoint [`FieldMask`]s.
    /// - Rejects overlapping `Mut` with the exact [`ViewLoanConflict`].
    pub fn issue_view(
        &mut self,
        base_local: u32,
        mask: FieldMask,
        kind: ViewLoanKind,
        point: u32,
    ) -> Result<u32, ViewLoanConflict> {
        self.issue_view_checked(base_local, mask, kind, point, true)
    }

    fn issue_view_checked(
        &mut self,
        base_local: u32,
        mask: FieldMask,
        kind: ViewLoanKind,
        point: u32,
        check_overlap: bool,
    ) -> Result<u32, ViewLoanConflict> {
        if check_overlap {
            for entry in &self.active {
                if entry.loan.base_local != base_local {
                    continue;
                }
                let kind_conflicts = matches!(kind, ViewLoanKind::Mut)
                    || matches!(entry.loan.kind, ViewLoanKind::Mut);
                if kind_conflicts {
                    if let Some(overlap_field) = entry.loan.mask.first_overlap(mask) {
                        return Err(ViewLoanConflict {
                            existing_loan: entry.loan.loan_id,
                            base_local,
                            overlap_field,
                        });
                    }
                }
            }
        }
        let loan_id = self.counter.issue_id(base_local, mask)?;
        self.active.push(ActiveLoan {
            loan: ViewLoan { loan_id, base_local, mask, kind, point },
            parent: None,
        });
        Ok(loan_id)
    }

    /// Verify a direct read (`is_write == false`) or write (`is_write == true`) to
    /// `base_local`'s `field_mask` against all active view loans.
    ///
    /// - Writes conflict with any active `Shared` or `Mut` loan overlapping `field_mask`.
    /// - Reads conflict with any active `Mut` loan overlapping `field_mask`.
    pub fn check_access(
        &self,
        base_local: u32,
        field_mask: FieldMask,
        is_write: bool,
    ) -> Result<(), ViewLoanConflict> {
        self.check_access_checked(base_local, field_mask, is_write, true)
    }

    fn check_access_checked(
        &self,
        base_local: u32,
        field_mask: FieldMask,
        is_write: bool,
        check_read_vs_mut: bool,
    ) -> Result<(), ViewLoanConflict> {
        for entry in &self.active {
            if entry.loan.base_local != base_local {
                continue;
            }
            let conflicts = if is_write {
                true
            } else {
                check_read_vs_mut && matches!(entry.loan.kind, ViewLoanKind::Mut)
            };
            if conflicts {
                if let Some(overlap_field) = entry.loan.mask.first_overlap(field_mask) {
                    return Err(ViewLoanConflict {
                        existing_loan: entry.loan.loan_id,
                        base_local,
                        overlap_field,
                    });
                }
            }
        }
        Ok(())
    }

    /// Narrow an active `parent_loan` into a sub-view covering `sub_mask` (e.g. splitting
    /// `&mut S.{a, b, c}` into `&mut S.{a}` + `&S.{b}`).
    ///
    /// Rejects:
    /// - Missing/killed `parent_loan`.
    /// - Upgrading a `Shared` parent loan to a `Mut` child loan.
    /// - Widening `sub_mask` outside `parent.mask`.
    /// - Overlapping any non-ancestor active loan (e.g., an already-issued sibling reborrow)
    ///   when either loan is `Mut`.
    pub fn reborrow_narrow(
        &mut self,
        parent_loan: u32,
        sub_mask: FieldMask,
        kind: ViewLoanKind,
        point: u32,
    ) -> Result<u32, ViewLoanConflict> {
        let Some(parent) = self.active.iter().find(|e| e.loan.loan_id == parent_loan).copied()
        else {
            return Err(ViewLoanConflict {
                existing_loan: parent_loan,
                base_local: u32::MAX,
                overlap_field: sub_mask.first_set().unwrap_or(0),
            });
        };

        // Cannot upgrade `&S.{...}` into `&mut S.{...}`.
        if matches!(parent.loan.kind, ViewLoanKind::Shared) && matches!(kind, ViewLoanKind::Mut) {
            let overlap_field = sub_mask
                .first_overlap(parent.loan.mask)
                .or_else(|| sub_mask.first_set())
                .unwrap_or(0);
            return Err(ViewLoanConflict {
                existing_loan: parent.loan.loan_id,
                base_local: parent.loan.base_local,
                overlap_field,
            });
        }

        // Cannot widen outside parent's borrowed field set.
        if !sub_mask.is_subset_of(parent.loan.mask) {
            let outside = sub_mask.difference(parent.loan.mask).first_set().unwrap_or(0);
            return Err(ViewLoanConflict {
                existing_loan: parent.loan.loan_id,
                base_local: parent.loan.base_local,
                overlap_field: outside,
            });
        }

        // Check conflicts against all non-ancestor active loans on the same base local.
        let base_local = parent.loan.base_local;
        for entry in &self.active {
            if entry.loan.base_local != base_local {
                continue;
            }
            if self.is_ancestor_or_self(entry.loan.loan_id, parent_loan) {
                continue;
            }
            let kind_conflicts = matches!(kind, ViewLoanKind::Mut)
                || matches!(entry.loan.kind, ViewLoanKind::Mut);
            if kind_conflicts {
                if let Some(overlap_field) = entry.loan.mask.first_overlap(sub_mask) {
                    return Err(ViewLoanConflict {
                        existing_loan: entry.loan.loan_id,
                        base_local,
                        overlap_field,
                    });
                }
            }
        }

        let loan_id = self.counter.issue_id(base_local, sub_mask)?;
        self.active.push(ActiveLoan {
            loan: ViewLoan { loan_id, base_local, mask: sub_mask, kind, point },
            parent: Some(parent_loan),
        });
        self.lineage.push((loan_id, parent_loan));
        Ok(loan_id)
    }

    /// End an active loan without changing the ancestry of surviving reborrows.
    /// Returns `true` if the loan was active.
    pub fn kill_loan(&mut self, loan_id: u32) -> bool {
        let Some(i) = self.active.iter().position(|e| e.loan.loan_id == loan_id) else {
            return false;
        };
        self.active.remove_shift(i);
        true
    }

    /// Union active loans by ID at a CFG join. Panics if the branches use different counters.
    pub fn merge_branch<B: Allocator>(&mut self, other: &ViewLoanSet<'_, B>) {
        assert!(core::ptr::eq(self.counter, other.counter), "view loan counters differ");
        for &entry in &other.active {
            if let Some(existing) = self.active.iter().find(|e| e.loan.loan_id == entry.loan.loan_id) {
                debug_assert_eq!(existing.loan, entry.loan);
                debug_assert_eq!(existing.parent, entry.parent);
            } else {
                self.active.push(entry);
            }
        }
        for &edge in &other.lineage {
            match self.lineage.binary_search_by_key(&edge.0, |e| e.0) {
                Ok(i) => debug_assert_eq!(self.lineage[i], edge),
                Err(i) => self.lineage.insert_shift(i, edge),
            }
        }
    }

    /// True if `candidate` equals `node` or is reachable via `parent` links from `node`.
    fn is_ancestor_or_self(&self, candidate: u32, mut node: u32) -> bool {
        // Each parent predates its child. Restrict each search to the remaining prefix.
        let mut edges = &self.lineage[..];
        while candidate < node {
            let Ok(i) = edges.binary_search_by_key(&node, |e| e.0) else {
                return false;
            };
            node = edges[i].1;
            edges = &edges[..i];
        }
        candidate == node
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::Inline;
    use blaze_sim::{Broke, Config, Tape, check, control};

    use super::{FieldMask, ViewLoanConflict, ViewLoanCounter, ViewLoanKind, ViewLoanSet};

    // Representative fields spanning all 4 u64 words of `FieldMask`.
    const FIELDS: [u8; 16] = [0, 1, 2, 3, 7, 31, 63, 64, 65, 127, 128, 129, 191, 192, 200, 255];

    #[test]
    fn field_mask_operations_across_all_256_bits() {
        assert!(FieldMask::EMPTY.is_empty());
        assert!(!FieldMask::ALL.is_empty());
        assert_eq!(FieldMask::EMPTY.count(), 0);
        assert_eq!(FieldMask::ALL.count(), 256);
        assert_eq!(FieldMask::EMPTY.first_set(), None);
        assert_eq!(FieldMask::ALL.first_set(), Some(0));
        assert_eq!(FieldMask::try_bit(255), Some(FieldMask::bit(255)));
        assert_eq!(FieldMask::try_bit(256), None);

        for &f in &FIELDS {
            let m = FieldMask::bit(f);
            assert!(m.contains(f));
            assert_eq!(m.count(), 1);
            assert_eq!(m.first_set(), Some(f));
            assert!(m.is_subset_of(FieldMask::ALL));
            assert!(FieldMask::EMPTY.is_subset_of(m));
            assert!(m.is_disjoint(FieldMask::EMPTY));
            assert!(!m.is_disjoint(m));
            assert_eq!(m.first_overlap(FieldMask::ALL), Some(f));
        }

        let a = FieldMask::bit(0).union(FieldMask::bit(64)).union(FieldMask::bit(192));
        let b = FieldMask::bit(63).union(FieldMask::bit(128)).union(FieldMask::bit(255));
        assert!(a.is_disjoint(b));
        assert_eq!(a.first_overlap(b), None);

        let c = b.union(FieldMask::bit(192));
        assert!(!a.is_disjoint(c));
        assert_eq!(a.first_overlap(c), Some(192));
        assert_eq!(a.intersect(c), FieldMask::bit(192));
        assert!(FieldMask::bit(192).is_subset_of(a));
        assert!(!c.is_subset_of(a));
    }

    #[test]
    fn disjoint_partial_struct_view_borrows_pass() {
        // Simulates `&mut state.{clobbers, heat}` + `&state.{walk, tls_getter}`.
        const CLOBBERS: u8 = 0;
        const HEAT: u8 = 1;
        const WALK: u8 = 2;
        const TLS_GETTER: u8 = 3;

        let inline = Inline::<4096>::new();
        let counter = ViewLoanCounter::new();
        let mut loans = ViewLoanSet::new_in(&counter, &inline);

        let mut_mask = FieldMask::bit(CLOBBERS).union(FieldMask::bit(HEAT));
        let shared_mask = FieldMask::bit(WALK).union(FieldMask::bit(TLS_GETTER));

        let l_mut = loans.issue_view(0, mut_mask, ViewLoanKind::Mut, 1);
        assert_eq!(l_mut, Ok(0));

        let l_shared_1 = loans.issue_view(0, shared_mask, ViewLoanKind::Shared, 2);
        assert_eq!(l_shared_1, Ok(1));

        // Second overlapping shared borrow on `{walk}` also passes.
        let l_shared_2 = loans.issue_view(0, FieldMask::bit(WALK), ViewLoanKind::Shared, 3);
        assert_eq!(l_shared_2, Ok(2));

        // Direct read of `{walk, tls_getter}` passes while shared-borrowed.
        assert_eq!(loans.check_access(0, shared_mask, false), Ok(()));
        // Direct write to `{walk}` fails because of `l_shared_1`.
        assert_eq!(
            loans.check_access(0, FieldMask::bit(WALK), true),
            Err(ViewLoanConflict { existing_loan: 1, base_local: 0, overlap_field: WALK })
        );
        // Direct read of `{heat}` fails because of `l_mut`.
        assert_eq!(
            loans.check_access(0, FieldMask::bit(HEAT), false),
            Err(ViewLoanConflict { existing_loan: 0, base_local: 0, overlap_field: HEAT })
        );
        // Unborrowed field `4` can still be read and written freely!
        assert_eq!(loans.check_access(0, FieldMask::bit(4), true), Ok(()));
    }

    #[test]
    fn soa_simultaneous_disjoint_mut_columns_pass() {
        // Simulates `&mut nodes.col_a` + `&mut nodes.col_b` + `&nodes.col_c` on `Soa<T>`.
        const COL_A: u8 = 0;
        const COL_B: u8 = 65;
        const COL_C: u8 = 200;

        let inline = Inline::<4096>::new();
        let counter = ViewLoanCounter::new();
        let mut loans = ViewLoanSet::new_in(&counter, &inline);

        let la = loans.issue_view(7, FieldMask::bit(COL_A), ViewLoanKind::Mut, 10);
        let lb = loans.issue_view(7, FieldMask::bit(COL_B), ViewLoanKind::Mut, 11);
        let lc = loans.issue_view(7, FieldMask::bit(COL_C), ViewLoanKind::Shared, 12);
        assert_eq!(la, Ok(0));
        assert_eq!(lb, Ok(1));
        assert_eq!(lc, Ok(2));

        // Overlapping `&mut nodes.col_b` fails with exact `overlap_field = COL_B`.
        assert_eq!(
            loans.issue_view(7, FieldMask::bit(COL_B), ViewLoanKind::Mut, 13),
            Err(ViewLoanConflict { existing_loan: 1, base_local: 7, overlap_field: COL_B })
        );
        // Overlapping `&mut nodes.col_c` fails against shared `lc` with `overlap_field = COL_C`.
        assert_eq!(
            loans.issue_view(7, FieldMask::bit(COL_C), ViewLoanKind::Mut, 14),
            Err(ViewLoanConflict { existing_loan: 2, base_local: 7, overlap_field: COL_C })
        );

        // Killing `lb` allows re-borrowing `COL_B` mutably.
        assert!(loans.kill_loan(1));
        assert_eq!(loans.issue_view(7, FieldMask::bit(COL_B), ViewLoanKind::Mut, 15), Ok(3));
    }

    #[test]
    fn reborrow_narrow_splits_and_rejects_overlap_or_widening() {
        const A: u8 = 1;
        const B: u8 = 2;
        const C: u8 = 3;
        const D: u8 = 4;

        let inline = Inline::<4096>::new();
        let counter = ViewLoanCounter::new();
        let mut loans = ViewLoanSet::new_in(&counter, &inline);

        let abc = FieldMask::bit(A).union(FieldMask::bit(B)).union(FieldMask::bit(C));
        assert_eq!(loans.issue_view(0, abc, ViewLoanKind::Mut, 1), Ok(0));
        let parent = 0;

        // Narrow `&mut S.{a, b, c}` -> `&mut S.{a}` + `&S.{b}` succeeds!
        let sub_a = loans.reborrow_narrow(parent, FieldMask::bit(A), ViewLoanKind::Mut, 2);
        let sub_b = loans.reborrow_narrow(parent, FieldMask::bit(B), ViewLoanKind::Shared, 3);
        let sub_b2 = loans.reborrow_narrow(parent, FieldMask::bit(B), ViewLoanKind::Shared, 4);
        assert_eq!(sub_a, Ok(1));
        assert_eq!(sub_b, Ok(2));
        assert_eq!(sub_b2, Ok(3));

        // Overlapping reborrow on `{a}` fails against `sub_a` (loan 1).
        assert_eq!(
            loans.reborrow_narrow(parent, FieldMask::bit(A), ViewLoanKind::Shared, 5),
            Err(ViewLoanConflict { existing_loan: 1, base_local: 0, overlap_field: A })
        );

        // Mut reborrow on `{b}` fails against `sub_b` (loan 2).
        assert_eq!(
            loans.reborrow_narrow(parent, FieldMask::bit(B), ViewLoanKind::Mut, 6),
            Err(ViewLoanConflict { existing_loan: 2, base_local: 0, overlap_field: B })
        );

        // Upgrading shared `sub_b` to `Mut` fails.
        assert_eq!(
            loans.reborrow_narrow(2, FieldMask::bit(B), ViewLoanKind::Mut, 7),
            Err(ViewLoanConflict { existing_loan: 2, base_local: 0, overlap_field: B })
        );

        // Widening beyond parent's `{a, b, c}` to include `{d}` fails with `overlap_field = D`.
        assert_eq!(
            loans.reborrow_narrow(parent, FieldMask::bit(A).union(FieldMask::bit(D)), ViewLoanKind::Shared, 8),
            Err(ViewLoanConflict { existing_loan: parent, base_local: 0, overlap_field: D })
        );

        // Killing `sub_a` lets us reborrow `{a}` again from `parent`.
        assert!(loans.kill_loan(1));
        assert_eq!(loans.reborrow_narrow(parent, FieldMask::bit(A), ViewLoanKind::Mut, 9), Ok(4));
    }

    #[test]
    fn merge_branch_unions_incoming_loans_cleanly() {
        let inline = Inline::<8192>::new();
        let counter = ViewLoanCounter::new();
        let mut base = ViewLoanSet::with_capacity_in(&counter, 1, &inline);
        let l0 = base.issue_view(0, FieldMask::bit(0), ViewLoanKind::Shared, 0);
        assert_eq!(l0, Ok(0));

        let mut b1 = base.clone_in(&inline);
        let mut b2 = base.clone_in(&inline);

        assert_eq!(b1.issue_view(0, FieldMask::bit(1), ViewLoanKind::Mut, 1), Ok(1));
        assert_eq!(b2.issue_view(0, FieldMask::bit(2), ViewLoanKind::Shared, 2), Ok(2));

        b1.merge_branch(&b2);
        // Shared ancestor `l0` deduplicated: 3 total active loans (field 0, field 1, field 2).
        assert_eq!(b1.len(), 3);

        // Post-join: field 1 is mut-borrowed (from b1), field 2 is shared-borrowed (from b2).
        assert!(b1.check_access(0, FieldMask::bit(1), false).is_err());
        assert_eq!(b1.check_access(0, FieldMask::bit(2), false), Ok(()));
        assert!(b1.check_access(0, FieldMask::bit(2), true).is_err());
        // Disjoint field 3 is untouched on both branches.
        assert_eq!(b1.check_access(0, FieldMask::bit(3), true), Ok(()));
    }

    #[test]
    fn forked_roots_and_nested_reborrows_keep_distinct_ids_after_join() {
        let inline = Inline::<8192>::new();
        let counter = ViewLoanCounter::new();
        let base = ViewLoanSet::new_in(&counter, &inline);
        let mut b1 = base.clone_in(&inline);
        let mut b2 = base.clone_in(&inline);
        let a = FieldMask::bit(0);
        let b = FieldMask::bit(1);
        let c = FieldMask::bit(2);
        let d = FieldMask::bit(3);
        let kind = ViewLoanKind::Mut;
        let l_b1 = crate::must_ok(b1.issue_view(0, a.union(b), kind, 1), "issue view");
        let l_b2 = crate::must_ok(b2.issue_view(0, c.union(d), kind, 2), "issue view");
        let child1 = crate::must_ok(b1.reborrow_narrow(l_b1, a, kind, 3), "narrow reborrow");
        let child2 = crate::must_ok(b2.reborrow_narrow(l_b2, c, kind, 4), "narrow reborrow");
        let nested1 = crate::must_ok(b1.reborrow_narrow(child1, a, kind, 5), "narrow reborrow");
        let nested2 = crate::must_ok(b2.reborrow_narrow(child2, c, kind, 6), "narrow reborrow");
        assert_eq!([l_b1, l_b2, child1, child2, nested1, nested2], [0, 1, 2, 3, 4, 5]);

        b1.merge_branch(&b2);
        assert_eq!(b1.len(), 6);
        assert!(b1.kill_loan(l_b1));
        assert_eq!(b1.len(), 5);
        assert_eq!(b1.get(l_b1), None);
        assert_eq!(b1.get(l_b2), b2.get(l_b2));
        // Only the roots cover b and d, so no child can mask a mistaken kill.
        assert_eq!(b1.check_access(0, b, true), Ok(()));
        assert_eq!(
            b1.check_access(0, d, false),
            Err(ViewLoanConflict { existing_loan: l_b2, base_local: 0, overlap_field: 3 })
        );
        assert!(b1.check_access(0, a, true).is_err());
        assert!(b1.reborrow_narrow(nested2, c, kind, 7).is_ok());
    }

    #[test]
    #[should_panic]
    fn merge_branch_rejects_distinct_counters() {
        let inline = Inline::<4096>::new();
        let first = ViewLoanCounter::new();
        let second = ViewLoanCounter::new();
        let mut left = ViewLoanSet::new_in(&first, &inline);
        let right = ViewLoanSet::new_in(&second, &inline);
        left.merge_branch(&right);
    }

    // --------------------------------------------------------- independent scalar oracle + DST

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum ViewPlant {
        None,
        /// Planted bug: skip overlap checking on `issue_view`, accepting aliasing `&mut` borrows.
        SkipOverlapCheck,
        /// Planted bug: allow direct reads while an overlapping `Mut` loan is active.
        AllowReadDuringMut,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct OracleLoan {
        loan_id: u32,
        base_local: u32,
        fields: [bool; 16],
        kind: ViewLoanKind,
        parent: Option<u32>,
    }

    #[derive(Clone)]
    struct Oracle<'c> {
        loans: std::vec::Vec<OracleLoan>,
        lineage: std::vec::Vec<(u32, u32)>,
        counter: &'c ViewLoanCounter,
    }

    impl<'c> Oracle<'c> {
        fn new(counter: &'c ViewLoanCounter) -> Self {
            Self { loans: std::vec::Vec::new(), lineage: std::vec::Vec::new(), counter }
        }

        fn is_ancestor_or_self(&self, candidate: u32, mut node: u32) -> bool {
            for _ in 0..self.lineage.len() {
                if node == candidate {
                    return true;
                }
                let Some(&(_, parent)) = self.lineage.iter().find(|e| e.0 == node) else {
                    return false;
                };
                node = parent;
            }
            candidate == node
        }

        fn first_overlap(a: &[bool; 16], b: &[bool; 16]) -> Option<u8> {
            for (idx, (&x, &y)) in a.iter().zip(b.iter()).enumerate() {
                if x && y {
                    return FIELDS.get(idx).copied();
                }
            }
            None
        }

        fn issue(
            &mut self,
            base_local: u32,
            fields: [bool; 16],
            kind: ViewLoanKind,
        ) -> Result<u32, ViewLoanConflict> {
            for l in &self.loans {
                if l.base_local != base_local {
                    continue;
                }
                let conflicts =
                    matches!(kind, ViewLoanKind::Mut) || matches!(l.kind, ViewLoanKind::Mut);
                if conflicts {
                    if let Some(overlap_field) = Self::first_overlap(&l.fields, &fields) {
                        return Err(ViewLoanConflict {
                            existing_loan: l.loan_id,
                            base_local,
                            overlap_field,
                        });
                    }
                }
            }
            let loan_id = self.counter.next_id();
            self.loans.push(OracleLoan { loan_id, base_local, fields, kind, parent: None });
            Ok(loan_id)
        }

        fn check_access(
            &self,
            base_local: u32,
            fields: [bool; 16],
            is_write: bool,
        ) -> Result<(), ViewLoanConflict> {
            for l in &self.loans {
                if l.base_local != base_local {
                    continue;
                }
                let conflicts = is_write || matches!(l.kind, ViewLoanKind::Mut);
                if conflicts {
                    if let Some(overlap_field) = Self::first_overlap(&l.fields, &fields) {
                        return Err(ViewLoanConflict {
                            existing_loan: l.loan_id,
                            base_local,
                            overlap_field,
                        });
                    }
                }
            }
            Ok(())
        }

        fn reborrow_narrow(
            &mut self,
            parent_loan: u32,
            fields: [bool; 16],
            kind: ViewLoanKind,
        ) -> Result<u32, ViewLoanConflict> {
            let Some(parent) = self.loans.iter().find(|l| l.loan_id == parent_loan).copied() else {
                let first = fields
                    .iter()
                    .enumerate()
                    .find_map(|(i, &on)| if on { FIELDS.get(i).copied() } else { None })
                    .unwrap_or(0);
                return Err(ViewLoanConflict {
                    existing_loan: parent_loan,
                    base_local: u32::MAX,
                    overlap_field: first,
                });
            };
            if matches!(parent.kind, ViewLoanKind::Shared) && matches!(kind, ViewLoanKind::Mut) {
                let ov = Self::first_overlap(&fields, &parent.fields)
                    .or_else(|| {
                        fields
                            .iter()
                            .enumerate()
                            .find_map(|(i, &on)| if on { FIELDS.get(i).copied() } else { None })
                    })
                    .unwrap_or(0);
                return Err(ViewLoanConflict {
                    existing_loan: parent.loan_id,
                    base_local: parent.base_local,
                    overlap_field: ov,
                });
            }
            for (idx, (&want, &have)) in fields.iter().zip(parent.fields.iter()).enumerate() {
                if want && !have {
                    return Err(ViewLoanConflict {
                        existing_loan: parent.loan_id,
                        base_local: parent.base_local,
                        overlap_field: FIELDS.get(idx).copied().unwrap_or(0),
                    });
                }
            }
            for l in &self.loans {
                if l.base_local != parent.base_local {
                    continue;
                }
                if self.is_ancestor_or_self(l.loan_id, parent_loan) {
                    continue;
                }
                let conflicts =
                    matches!(kind, ViewLoanKind::Mut) || matches!(l.kind, ViewLoanKind::Mut);
                if conflicts {
                    if let Some(overlap_field) = Self::first_overlap(&l.fields, &fields) {
                        return Err(ViewLoanConflict {
                            existing_loan: l.loan_id,
                            base_local: parent.base_local,
                            overlap_field,
                        });
                    }
                }
            }
            let loan_id = self.counter.next_id();
            self.loans.push(OracleLoan {
                loan_id,
                base_local: parent.base_local,
                fields,
                kind,
                parent: Some(parent_loan),
            });
            self.lineage.push((loan_id, parent_loan));
            Ok(loan_id)
        }

        fn kill(&mut self, loan_id: u32) -> bool {
            let Some(i) = self.loans.iter().position(|l| l.loan_id == loan_id) else {
                return false;
            };
            self.loans.remove(i);
            true
        }

        fn merge_branch(&mut self, other: &Self) {
            assert!(core::ptr::eq(self.counter, other.counter));
            for &l in &other.loans {
                if let Some(existing) = self.loans.iter().find(|e| e.loan_id == l.loan_id) {
                    assert_eq!(*existing, l);
                } else {
                    self.loans.push(l);
                }
            }
            for &edge in &other.lineage {
                if !self.lineage.contains(&edge) {
                    self.lineage.push(edge);
                }
            }
        }
    }

    #[test]
    fn diamond_killing_different_ancestors_preserves_both_after_join() {
        let inline = Inline::<4096>::new();
        let counter = ViewLoanCounter::new();
        let mut b1 = ViewLoanSet::new_in(&counter, &inline);
        let mask = FieldMask::bit(0);
        let kind = ViewLoanKind::Mut;
        let a = crate::must_ok(b1.issue_view(0, mask, kind, 0), "issue view");
        let b = crate::must_ok(b1.reborrow_narrow(a, mask, kind, 1), "narrow reborrow");
        let c = crate::must_ok(b1.reborrow_narrow(b, mask, kind, 2), "narrow reborrow");
        let mut b2 = b1.clone_in(&inline);
        assert!(b1.kill_loan(b));
        assert!(b2.kill_loan(a));
        b1.merge_branch(&b2);
        assert_eq!(b1.len(), 3);
        assert_eq!(b1.lineage.len(), 2);
        assert_eq!(b1.reborrow_narrow(c, mask, kind, 3), Ok(3));
    }

    #[test]
    fn killing_intermediate_reborrow_preserves_active_ancestors() {
        let inline = Inline::<4096>::new();
        let counter = ViewLoanCounter::new();
        let oracle_counter = ViewLoanCounter::new();
        let mut set = ViewLoanSet::new_in(&counter, &inline);
        let mut oracle = Oracle::new(&oracle_counter);
        let mask = FieldMask::bit(0);
        let mut fields = [false; 16];
        fields[0] = true;
        let kind = ViewLoanKind::Mut;
        assert_eq!(set.issue_view(0, mask, kind, 0), Ok(0));
        assert_eq!(oracle.issue(0, fields, kind), Ok(0));
        for parent in 0..2 {
            assert_eq!(set.reborrow_narrow(parent, mask, kind, parent + 1), Ok(parent + 1));
            assert_eq!(oracle.reborrow_narrow(parent, fields, kind), Ok(parent + 1));
        }
        let branch = set.clone_in(&inline);
        let model = oracle.clone();
        assert!(set.kill_loan(1));
        assert!(oracle.kill(1));
        assert_eq!(set.reborrow_narrow(2, mask, kind, 3), Ok(3));
        assert_eq!(oracle.reborrow_narrow(2, fields, kind), Ok(3));
        set.merge_branch(&branch);
        oracle.merge_branch(&model);
        assert_eq!(set.reborrow_narrow(3, mask, kind, 4), Ok(4));
        assert_eq!(oracle.reborrow_narrow(3, fields, kind), Ok(4));
    }

    fn draw_fields(t: &Tape) -> ([bool; 16], FieldMask) {
        let mut arr = [false; 16];
        let mut mask = FieldMask::EMPTY;
        let count = 1 + t.below(4, "field_count");
        for _ in 0..count {
            let idx = t.index(FIELDS.len(), "field_idx");
            if let (Some(slot), Some(&field)) = (arr.get_mut(idx), FIELDS.get(idx)) {
                *slot = true;
                mask = mask.union(FieldMask::bit(field));
            }
        }
        (arr, mask)
    }

    fn oracle_case(t: &Tape, plant: ViewPlant) -> Result<(), Broke> {
        let alloc = std::alloc::Global;
        let counter = ViewLoanCounter::new();
        let oracle_counter = ViewLoanCounter::new();
        let mut set = ViewLoanSet::new_in(&counter, alloc);
        let mut oracle = Oracle::new(&oracle_counter);

        let steps = 4 + t.below(24, "steps");
        for step in 0..steps {
            let point = u32::try_from(step).unwrap_or(0);
            let local = u32::try_from(t.below(3, "local")).unwrap_or(0);
            match t.below(5, "op") {
                0 => {
                    let (arr, mask) = draw_fields(t);
                    let kind =
                        if t.coin("mut") { ViewLoanKind::Mut } else { ViewLoanKind::Shared };
                    let got = set.issue_view_checked(
                        local,
                        mask,
                        kind,
                        point,
                        !matches!(plant, ViewPlant::SkipOverlapCheck),
                    );
                    let want = oracle.issue(local, arr, kind);
                    if got != want {
                        return Err(Broke::Oracle(std::format!(
                            "view loan oracle mismatch on issue_view at step {step}: got {got:?}, want {want:?}"
                        )));
                    }
                }
                1 => {
                    let (arr, mask) = draw_fields(t);
                    let is_write = t.coin("write");
                    let got = set.check_access_checked(
                        local,
                        mask,
                        is_write,
                        !matches!(plant, ViewPlant::AllowReadDuringMut),
                    );
                    let want = oracle.check_access(local, arr, is_write);
                    if got != want {
                        return Err(Broke::Oracle(std::format!(
                            "view loan oracle mismatch on check_access at step {step}: got {got:?}, want {want:?}"
                        )));
                    }
                }
                2 => {
                    let (arr, mask) = draw_fields(t);
                    let kind =
                        if t.coin("reborrow_mut") { ViewLoanKind::Mut } else { ViewLoanKind::Shared };
                    let parent_id = if !oracle.loans.is_empty() && t.coin("existing_parent") {
                        let idx = t.index(oracle.loans.len(), "parent_idx");
                        oracle.loans.get(idx).map_or(0, |l| l.loan_id)
                    } else {
                        u32::try_from(t.below(6, "raw_parent")).unwrap_or(0)
                    };
                    let got = set.reborrow_narrow(parent_id, mask, kind, point);
                    let want = oracle.reborrow_narrow(parent_id, arr, kind);
                    if got != want {
                        return Err(Broke::Oracle(std::format!(
                            "view loan oracle mismatch on reborrow_narrow at step {step}: got {got:?}, want {want:?}"
                        )));
                    }
                }
                3 => {
                    let kill_id = if !oracle.loans.is_empty() && t.coin("existing_kill") {
                        let idx = t.index(oracle.loans.len(), "kill_idx");
                        oracle.loans.get(idx).map_or(0, |l| l.loan_id)
                    } else {
                        u32::try_from(t.below(6, "raw_kill")).unwrap_or(0)
                    };
                    let got = set.kill_loan(kill_id);
                    let want = oracle.kill(kill_id);
                    if got != want {
                        return Err(Broke::Oracle(std::format!(
                            "view loan oracle mismatch on kill_loan at step {step}: got {got}, want {want}"
                        )));
                    }
                }
                _ => {
                    // Simulate a CFG diamond branch + join.
                    let mut branch_set = set.clone_in(alloc);
                    let mut branch_oracle = oracle.clone();
                    for (edge, model) in
                        [(&mut set, &mut oracle), (&mut branch_set, &mut branch_oracle)]
                    {
                        let (arr, mask) = draw_fields(t);
                        let kind = if t.coin("branch_mut") {
                            ViewLoanKind::Mut
                        } else {
                            ViewLoanKind::Shared
                        };
                        let got = edge.issue_view_checked(
                            local,
                            mask,
                            kind,
                            point,
                            !matches!(plant, ViewPlant::SkipOverlapCheck),
                        );
                        let want = model.issue(local, arr, kind);
                        if got != want {
                            return Err(Broke::Oracle(std::format!(
                                "view loan oracle mismatch on branch issue at step {step}: got {got:?}, want {want:?}"
                            )));
                        }
                    }
                    set.merge_branch(&branch_set);
                    oracle.merge_branch(&branch_oracle);
                    for (i, loan) in set.active_loans().enumerate() {
                        if set.active_loans().take(i).any(|prev| prev.loan_id == loan.loan_id) {
                            return Err(Broke::Oracle(std::format!(
                                "view loan oracle mismatch on merge_branch at step {step}: duplicate ID {}",
                                loan.loan_id
                            )));
                        }
                    }
                    if set.len() != oracle.loans.len() {
                        return Err(Broke::Oracle(std::format!(
                            "view loan oracle mismatch on merge_branch len at step {step}: got {}, want {}",
                            set.len(),
                            oracle.loans.len()
                        )));
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn view_loan_set_equals_scalar_field_oracle() {
        check(Config::cases(400), |t| oracle_case(t, ViewPlant::None));
    }

    #[test]
    fn planted_bug_skip_overlap_check_caught_by_oracle() {
        control(
            Config::cases(400),
            ViewPlant::None,
            ViewPlant::SkipOverlapCheck,
            "view loan oracle mismatch",
            oracle_case,
        );
    }

    #[test]
    fn planted_bug_allow_read_during_mut_caught_by_oracle() {
        control(
            Config::cases(400),
            ViewPlant::None,
            ViewPlant::AllowReadDuringMut,
            "view loan oracle mismatch",
            oracle_case,
        );
    }
}
