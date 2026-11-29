//! Field-level split-borrow view loan checker (`&mut S.{a, b}` + `&S.{c}`) and `Soa<T>`
//! split-column borrow checker (`&mut nodes.col_a` + `&nodes.col_b`).
//!
//! Tracks active partial-borrow view loans per CFG point/scope using a 256-bit zero-alloc
//! [`FieldMask`]. All logic is `#![no_std]`, `#![forbid(unsafe_code)]`, and sans-IO over an
//! explicit caller-named allocator.
#![blaze::sans_io]

use blaze_own::Vec;
use core::alloc::Allocator;
use core::fmt;

/// Compact 256-bit field/column mask (`Copy`, zero allocation) covering up to 256 struct fields
/// or `Soa<T>` columns (`0..=255`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct FieldMask(pub [u64; 4]);

impl FieldMask {
    /// Empty mask: borrows/touches no fields.
    pub const EMPTY: Self = Self([0, 0, 0, 0]);

    /// Full mask: borrows/touches all 256 fields/columns (conservative whole-struct borrow).
    pub const ALL: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX]);

    /// Maximum number of distinct fields/columns represented directly.
    pub const MAX_FIELDS: u16 = 256;

    /// Single-field mask for `field` (`0..=255`).
    #[inline]
    pub const fn bit(field: u8) -> Self {
        let shift = field & 63;
        let bit = 1u64 << shift;
        match field >> 6 {
            0 => Self([bit, 0, 0, 0]),
            1 => Self([0, bit, 0, 0]),
            2 => Self([0, 0, bit, 0]),
            _ => Self([0, 0, 0, bit]),
        }
    }

    /// Single-field mask from a `u32` field/column index (e.g. `Proj::Field(u32)`), returning
    /// `None` if `field >= 256` so the caller can conservatively widen to [`Self::ALL`].
    #[inline]
    pub const fn try_bit(field: u32) -> Option<Self> {
        if field < 256 {
            let [lo, _, _, _] = field.to_le_bytes();
            Some(Self::bit(lo))
        } else {
            None
        }
    }

    /// Raw `[u64; 4]` backing words.
    #[inline]
    pub const fn words(self) -> [u64; 4] {
        self.0
    }

    /// True if no field bits are set.
    #[inline]
    pub const fn is_empty(self) -> bool {
        let [a0, a1, a2, a3] = self.0;
        (a0 | a1 | a2 | a3) == 0
    }

    /// True if `field` is present in this mask.
    #[inline]
    pub const fn contains(self, field: u8) -> bool {
        !self.is_disjoint(Self::bit(field))
    }

    /// Bitwise union (`self | other`).
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        Self([a0 | b0, a1 | b1, a2 | b2, a3 | b3])
    }

    /// Bitwise intersection (`self & other`).
    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        Self([a0 & b0, a1 & b1, a2 & b2, a3 & b3])
    }

    /// Bitwise difference (`self & !other`): fields in `self` that are NOT in `other`.
    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        Self([a0 & !b0, a1 & !b1, a2 & !b2, a3 & !b3])
    }

    /// True if `self` and `other` share no fields.
    #[inline]
    pub const fn is_disjoint(self, other: Self) -> bool {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        ((a0 & b0) | (a1 & b1) | (a2 & b2) | (a3 & b3)) == 0
    }

    /// True if every field in `self` is also in `other`.
    #[inline]
    pub const fn is_subset_of(self, other: Self) -> bool {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        ((a0 & !b0) | (a1 & !b1) | (a2 & !b2) | (a3 & !b3)) == 0
    }

    /// Lowest set field index (`0..=255`), or `None` if empty.
    #[inline]
    pub const fn first_set(self) -> Option<u8> {
        let [w0, w1, w2, w3] = self.0;
        if w0 != 0 {
            let [lo, _, _, _] = w0.trailing_zeros().to_le_bytes();
            return Some(lo);
        }
        if w1 != 0 {
            let [lo, _, _, _] = w1.trailing_zeros().to_le_bytes();
            return Some(64 + lo);
        }
        if w2 != 0 {
            let [lo, _, _, _] = w2.trailing_zeros().to_le_bytes();
            return Some(128 + lo);
        }
        if w3 != 0 {
            let [lo, _, _, _] = w3.trailing_zeros().to_le_bytes();
            return Some(192 + lo);
        }
        None
    }

    /// Lowest field index present in both `self` and `other`, or `None` if disjoint.
    #[inline]
    pub const fn first_overlap(self, other: Self) -> Option<u8> {
        self.intersect(other).first_set()
    }

    /// Number of fields set in this mask (`0..=256`).
    #[inline]
    pub const fn count(self) -> u32 {
        let [w0, w1, w2, w3] = self.0;
        w0.count_ones() + w1.count_ones() + w2.count_ones() + w3.count_ones()
    }
}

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
    pub existing_loan: u32,
    pub base_local: u32,
    pub overlap_field: u8,
}

impl fmt::Display for ViewLoanConflict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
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
pub struct ViewLoanSet<A: Allocator> {
    active: Vec<ActiveLoan, A>,
    next_loan_id: u32,
}

impl<A: Allocator> ViewLoanSet<A> {
    /// Create an empty view-loan set in `alloc`.
    #[inline]
    pub fn new_in(alloc: A) -> Self {
        Self { active: Vec::new_in(alloc), next_loan_id: 0 }
    }

    /// Create an empty view-loan set with preallocated capacity in `alloc`.
    #[inline]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        Self { active: Vec::with_capacity_in(capacity, alloc), next_loan_id: 0 }
    }

    /// Copy the active loan set into another allocator (e.g., when forking at a CFG branch).
    pub fn clone_in<B: Allocator>(&self, alloc: B) -> ViewLoanSet<B> {
        let mut active = Vec::with_capacity_in(self.active.len(), alloc);
        active.extend_from_slice(&self.active);
        ViewLoanSet { active, next_loan_id: self.next_loan_id }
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
        let loan_id = self.next_loan_id;
        self.next_loan_id = self.next_loan_id.wrapping_add(1);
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

        let loan_id = self.next_loan_id;
        self.next_loan_id = self.next_loan_id.wrapping_add(1);
        self.active.push(ActiveLoan {
            loan: ViewLoan { loan_id, base_local, mask: sub_mask, kind, point },
            parent: Some(parent_loan),
        });
        Ok(loan_id)
    }

    /// End (kill) an active loan when its lifetime/scope terminates. Returns `true` if at least
    /// one active loan with `loan_id` was removed.
    pub fn kill_loan(&mut self, loan_id: u32) -> bool {
        let before = self.active.len();
        self.active.retain(|e| e.loan.loan_id != loan_id);
        self.active.len() != before
    }

    /// CFG join point: union all active view loans from `other` into `self`, deduplicating
    /// identical loans while preserving every loan active on either incoming branch.
    pub fn merge_branch<B: Allocator>(&mut self, other: &ViewLoanSet<B>) {
        for &entry in &other.active {
            if !self.active.iter().any(|e| *e == entry) {
                self.active.push(entry);
            }
        }
        if other.next_loan_id > self.next_loan_id {
            self.next_loan_id = other.next_loan_id;
        }
    }

    /// True if `candidate` equals `node` or is reachable via `parent` links from `node`.
    /// Bounded strictly by `self.active.len()` steps (non-recursive, cycle-safe).
    fn is_ancestor_or_self(&self, candidate: u32, node: u32) -> bool {
        let mut cur = Some(node);
        for _ in 0..=self.active.len() {
            let Some(id) = cur else {
                return false;
            };
            if id == candidate {
                return true;
            }
            cur = self.active.iter().find(|e| e.loan.loan_id == id).and_then(|e| e.parent);
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::Inline;
    use blaze_sim::{Broke, Config, Tape, check, control};

    use super::{FieldMask, ViewLoanConflict, ViewLoanKind, ViewLoanSet};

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
        let mut loans = ViewLoanSet::new_in(&inline);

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
        let mut loans = ViewLoanSet::new_in(&inline);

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
        let mut loans = ViewLoanSet::new_in(&inline);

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
        let mut base = ViewLoanSet::new_in(&inline);
        let l0 = base.issue_view(0, FieldMask::bit(0), ViewLoanKind::Shared, 0);
        assert_eq!(l0, Ok(0));

        let mut b1 = base.clone_in(&inline);
        let mut b2 = base.clone_in(&inline);

        assert_eq!(b1.issue_view(0, FieldMask::bit(1), ViewLoanKind::Mut, 1), Ok(1));
        assert_eq!(b2.issue_view(0, FieldMask::bit(2), ViewLoanKind::Shared, 2), Ok(1));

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

    // --------------------------------------------------------- independent scalar oracle + DST

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum ViewPlant {
        None,
        /// Planted bug: skip overlap checking on `issue_view`, accepting aliasing `&mut` borrows.
        SkipOverlapCheck,
        /// Planted bug: allow direct reads while an overlapping `Mut` loan is active.
        AllowReadDuringMut,
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct OracleLoan {
        loan_id: u32,
        base_local: u32,
        fields: [bool; 16],
        kind: ViewLoanKind,
        parent: Option<u32>,
    }

    struct Oracle {
        loans: std::vec::Vec<OracleLoan>,
        next_id: u32,
    }

    impl Oracle {
        fn new() -> Self {
            Self { loans: std::vec::Vec::new(), next_id: 0 }
        }

        fn is_ancestor_or_self(&self, candidate: u32, node: u32) -> bool {
            let mut cur = Some(node);
            for _ in 0..=self.loans.len() {
                let Some(id) = cur else {
                    return false;
                };
                if id == candidate {
                    return true;
                }
                cur = self.loans.iter().find(|l| l.loan_id == id).and_then(|l| l.parent);
            }
            false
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
            let loan_id = self.next_id;
            self.next_id = self.next_id.wrapping_add(1);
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
            let loan_id = self.next_id;
            self.next_id = self.next_id.wrapping_add(1);
            self.loans.push(OracleLoan {
                loan_id,
                base_local: parent.base_local,
                fields,
                kind,
                parent: Some(parent_loan),
            });
            Ok(loan_id)
        }

        fn kill(&mut self, loan_id: u32) -> bool {
            let before = self.loans.len();
            self.loans.retain(|l| l.loan_id != loan_id);
            self.loans.len() != before
        }

        fn merge_branch(&mut self, other: &Self) {
            for &l in &other.loans {
                if !self.loans.iter().any(|e| *e == l) {
                    self.loans.push(l);
                }
            }
            if other.next_id > self.next_id {
                self.next_id = other.next_id;
            }
        }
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
        let mut set = ViewLoanSet::new_in(alloc);
        let mut oracle = Oracle::new();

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
                    let mut branch_oracle = Oracle {
                        loans: oracle.loans.clone(),
                        next_id: oracle.next_id,
                    };
                    let (arr, mask) = draw_fields(t);
                    let kind =
                        if t.coin("branch_mut") { ViewLoanKind::Mut } else { ViewLoanKind::Shared };
                    let got = branch_set.issue_view_checked(
                        local,
                        mask,
                        kind,
                        point,
                        !matches!(plant, ViewPlant::SkipOverlapCheck),
                    );
                    let want = branch_oracle.issue(local, arr, kind);
                    if got != want {
                        return Err(Broke::Oracle(std::format!(
                            "view loan oracle mismatch on branch issue at step {step}: got {got:?}, want {want:?}"
                        )));
                    }
                    set.merge_branch(&branch_set);
                    oracle.merge_branch(&branch_oracle);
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
