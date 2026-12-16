//! Unified Row-Polymorphic Product Algebra (`blaze-ty::product_row`).
//!
//! Unifies Blaze's two brace-delimited product forms — named structural records
//! (`{ name: &str, depth: u32 }`, [`crate::record_ty`]) and type-keyed type sets
//! (`{ Health, MaxSpeed, ..R }`, [`crate::type_set`]) — into a single canonical product-row model
//! with zero `{ ... }` syntax collision:
//!
//! - Every slot is keyed by [`SlotKey`]: either a named field (`SlotKey::Named("name")`) or a
//!   type-keyed slot (`SlotKey::ByType(erased_ty)`). Mixed products like
//!   `{ name: &str, Health, ..R }` work seamlessly.
//! - **Open row polymorphism (`..R` + `Lacks`)** works identically for **both** named records
//!   (`fn render<R>(p: { name: &str, ..R })`) and type sets (`fn damage<R>(e: { Health, ..R })`),
//!   solving `R` in O(N + M) sorted merge while checking `Lacks` bounds and field types.
//! - **Disjoint field borrows** (`(&uniq r.name, &r.[Health])`) are checked in O(log N).
//! - **Deterministic alignment-descending layout** guarantees identical byte offsets independent
//!   of source declaration order.

use core::cmp::Ordering;
use core::fmt;

use blaze_own::Alloc;

use crate::guarded::GuardedVec;

use crate::cx::TyCx;
use crate::ids::Ty;
use crate::record_ty::RecordTy;
use crate::type_set::{RowVar, TypeSet, erase_regions};

/// Canonical key of one slot in a [`ProductRow`]: either a named record field (`name: T`) or a
/// type-keyed slot (`T` with lifetimes erased).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SlotKey<'s> {
    /// Named record field (`name: T`).
    Named(&'s str),
    /// Type-keyed slot (`Health`, `&'a str` erased to `&'_ str`).
    ByType(Ty),
}

impl Ord for SlotKey<'_> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (SlotKey::Named(a), SlotKey::Named(b)) => a.as_bytes().cmp(b.as_bytes()),
            (SlotKey::Named(_), SlotKey::ByType(_)) => Ordering::Less,
            (SlotKey::ByType(_), SlotKey::Named(_)) => Ordering::Greater,
            (SlotKey::ByType(a), SlotKey::ByType(b)) => a.cmp(&b),
        }
    }
}

impl PartialOrd for SlotKey<'_> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// One slot in a canonical [`ProductRow`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ProductSlot<'s> {
    /// Canonical key (`Named` or lifetime-erased `ByType`).
    pub key: SlotKey<'s>,
    /// Lifetime-erased value type (equals `k` for `SlotKey::ByType(k)`).
    pub erased_ty: Ty,
    /// Full value type preserving concrete lifetimes.
    pub ty: Ty,
}

/// Errors produced by unified product-row construction, extension, unification, or borrow checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProductRowError<'s> {
    /// Named field identifier was empty or contained `,`.
    InvalidFieldName { name: &'s str },
    /// Two slots had the same canonical [`SlotKey`].
    DuplicateSlot { key: SlotKey<'s> },
    /// Extending an open row `{ .., ..R }` requires a `R: Lacks<slot>` bound.
    MissingLacksBound { row: RowVar, slot: SlotKey<'s> },
    /// Concrete product violated a `R: Lacks<slot>` constraint during row unification.
    LacksViolated { row: RowVar, slot: SlotKey<'s> },
    /// Expected slot was missing from the concrete product.
    MissingSlot { key: SlotKey<'s> },
    /// Closed unification found an unexpected extra slot.
    UnexpectedSlot { key: SlotKey<'s> },
    /// Two slots with the same [`SlotKey`] had incompatible full value types.
    TypeMismatch { key: SlotKey<'s>, expected: Ty, found: Ty },
    /// Unifying two open rows requires introducing a fresh join row variable.
    BothOpen { lhs: RowVar, rhs: RowVar },
    /// A concrete argument cannot have an unsolved tail.
    OpenConcrete { row: RowVar },
    /// Disjoint borrow query referenced a slot not present in the row.
    UnknownSlot { key: SlotKey<'s> },
}

impl fmt::Display for ProductRowError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ProductRowError::InvalidFieldName { name } => {
                write!(f, "invalid product field name '{name}'")
            }
            ProductRowError::DuplicateSlot { key } => {
                write!(f, "duplicate product slot '{key:?}'")
            }
            ProductRowError::MissingLacksBound { row, slot } => {
                write!(f, "extending open row '{row:?}' with '{slot:?}' requires `Lacks` bound")
            }
            ProductRowError::LacksViolated { row, slot } => {
                write!(f, "row '{row:?}' violated `Lacks` constraint for '{slot:?}'")
            }
            ProductRowError::MissingSlot { key } => {
                write!(f, "missing required product slot '{key:?}'")
            }
            ProductRowError::UnexpectedSlot { key } => {
                write!(f, "unexpected extra product slot '{key:?}'")
            }
            ProductRowError::TypeMismatch { key, expected, found } => {
                write!(f, "slot '{key:?}' type mismatch: expected {expected:?}, found {found:?}")
            }
            ProductRowError::BothOpen { lhs, rhs } => {
                write!(f, "cannot unify two open rows '{lhs:?}' and '{rhs:?}' directly")
            }
            ProductRowError::OpenConcrete { row } => {
                write!(f, "concrete product has unsolved row '{row:?}'")
            }
            ProductRowError::UnknownSlot { key } => {
                write!(f, "unknown product slot '{key:?}'")
            }
        }
    }
}

/// One canonical sorted row passed to [`plan_row_unify`].
#[derive(Clone, Copy)]
pub struct RowSide<'a, K, T> {
    /// Slots strictly ascending by `K`.
    pub slots: &'a [(K, T)],
    /// Whether this row carries an open tail variable (`..R`).
    pub open: bool,
    /// Sorted keys required absent from the open tail (`R: Lacks<K>`).
    pub lacks: &'a [K],
}

/// Planned result of matching two canonical sorted rows in O(N + M) time.
pub struct RowUnifyPlan<'a, K, T> {
    /// Slots present on both sides whose value types must unify element-wise.
    pub matched: GuardedVec<'a, (K, T, T)>,
    /// Slots present only in `lhs` (to be absorbed by `rhs`'s open tail).
    pub lhs_only: GuardedVec<'a, (K, T)>,
    /// Slots present only in `rhs` (to be absorbed by `lhs`'s open tail).
    pub rhs_only: GuardedVec<'a, (K, T)>,
}

/// Typed failure produced by [`plan_row_unify`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RowPlanError<K> {
    /// `lhs` is closed and lacks required slot `key` present in `rhs`.
    MissingInLhs { key: K },
    /// `rhs` is closed and lacks required slot `key` present in `lhs`.
    MissingInRhs { key: K },
    /// Slot `key` from `rhs` would enter `lhs`'s tail, violating `lhs`'s `Lacks<key>` constraint.
    LacksViolatedOnLhs { key: K },
    /// Slot `key` from `lhs` would enter `rhs`'s tail, violating `rhs`'s `Lacks<key>` constraint.
    LacksViolatedOnRhs { key: K },
}

/// Canonical O(N + M) sorted-merge planner for unifying two product rows (`lhs` and `rhs`),
/// supporting closed-closed, open-closed, closed-open, and Remy-style open-open row unification
/// while checking `Lacks` disjointness constraints on every residual slot absorbed into an open tail.
///
/// This is the single shared row-unification core used by both `blaze-ty::ProductRow` and
/// `blaze-typeck` (Rule 30: one concept, one home).
pub fn plan_row_unify<'a, K: Ord + Copy, T: Copy>(
    lhs: RowSide<'_, K, T>,
    rhs: RowSide<'_, K, T>,
    alloc: Alloc<'a>,
) -> Result<RowUnifyPlan<'a, K, T>, RowPlanError<K>> {
    let mut matched = GuardedVec::with_capacity_in(lhs.slots.len().min(rhs.slots.len()), alloc);
    let mut lhs_only = if rhs.open {
        GuardedVec::with_capacity_in(lhs.slots.len(), alloc)
    } else {
        GuardedVec::new_in(alloc)
    };
    let mut rhs_only = if lhs.open {
        GuardedVec::with_capacity_in(rhs.slots.len(), alloc)
    } else {
        GuardedVec::new_in(alloc)
    };

    let (mut i, mut j) = (0usize, 0usize);
    while i < lhs.slots.len() && j < rhs.slots.len() {
        let (Some(&(lk, lt)), Some(&(rk, rt))) = (lhs.slots.get(i), rhs.slots.get(j)) else {
            break;
        };
        match lk.cmp(&rk) {
            Ordering::Equal => {
                matched.push((lk, lt, rt));
                i += 1;
                j += 1;
            }
            Ordering::Less => {
                if !rhs.open {
                    return Err(RowPlanError::MissingInRhs { key: lk });
                }
                if rhs.lacks.binary_search(&lk).is_ok() {
                    return Err(RowPlanError::LacksViolatedOnRhs { key: lk });
                }
                lhs_only.push((lk, lt));
                i += 1;
            }
            Ordering::Greater => {
                if !lhs.open {
                    return Err(RowPlanError::MissingInLhs { key: rk });
                }
                if lhs.lacks.binary_search(&rk).is_ok() {
                    return Err(RowPlanError::LacksViolatedOnLhs { key: rk });
                }
                rhs_only.push((rk, rt));
                j += 1;
            }
        }
    }

    while let Some(&(lk, lt)) = lhs.slots.get(i) {
        if !rhs.open {
            return Err(RowPlanError::MissingInRhs { key: lk });
        }
        if rhs.lacks.binary_search(&lk).is_ok() {
            return Err(RowPlanError::LacksViolatedOnRhs { key: lk });
        }
        lhs_only.push((lk, lt));
        i += 1;
    }

    while let Some(&(rk, rt)) = rhs.slots.get(j) {
        if !lhs.open {
            return Err(RowPlanError::MissingInLhs { key: rk });
        }
        if lhs.lacks.binary_search(&rk).is_ok() {
            return Err(RowPlanError::LacksViolatedOnLhs { key: rk });
        }
        rhs_only.push((rk, rt));
        j += 1;
    }

    Ok(RowUnifyPlan { matched, lhs_only, rhs_only })
}

/// Bindings produced by unifying two potentially open [`ProductRow`]s via [`ProductRow::unify_rows`].
pub struct OpenRowBindings<'a, 's> {
    /// Residual binding for `lhs`'s open tail, if `lhs` was open.
    pub lhs_binding: Option<(RowVar, ProductRow<'a, 's>)>,
    /// Residual binding for `rhs`'s open tail, if `rhs` was open.
    pub rhs_binding: Option<(RowVar, ProductRow<'a, 's>)>,
}

/// Deterministic byte layout of a [`ProductRow`].
#[derive(Debug)]
pub struct ProductLayout<'a> {
    /// Byte offset per canonical slot index.
    pub offsets: GuardedVec<'a, u32>,
    /// Total padded size in bytes.
    pub size: u32,
    /// Alignment in bytes (at least 1).
    pub align: u32,
}

/// Canonical, order-independent product row supporting named fields (`name: T`), type-keyed
/// slots (`Health`), mixed rows (`{ name: &str, Health, ..R }`), and open row tails `..R` with
/// `Lacks` constraints.
#[derive(Debug)]
pub struct ProductRow<'a, 's> {
    /// Strictly ascending by `slot.key`.
    slots: GuardedVec<'a, ProductSlot<'s>>,
    /// Optional open row variable `..R`.
    tail: Option<RowVar>,
    /// Sorted deduplicated keys proven absent from `tail` (`R: Lacks<K>`).
    lacks: GuardedVec<'a, SlotKey<'s>>,
}

impl<'a, 's> ProductRow<'a, 's> {
    /// Empty closed product `{}`.
    pub fn empty(alloc: Alloc<'a>) -> Self {
        Self {
            slots: GuardedVec::new_in(alloc),
            tail: None,
            lacks: GuardedVec::new_in(alloc),
        }
    }

    /// Canonicalizes an arbitrary-order slice of `(Option<name>, ty)` slots into a [`ProductRow`]:
    /// `Some(name)` creates a named field (`SlotKey::Named(name)`); `None` creates a type-keyed
    /// slot (`SlotKey::ByType(erase(ty))`).
    pub fn from_entries(
        cx: &mut TyCx<'_>,
        raw: &[(Option<&'s str>, Ty)],
        tail: Option<RowVar>,
        lacks_raw: &[SlotKey<'s>],
        alloc: Alloc<'a>,
    ) -> Result<Self, ProductRowError<'s>> {
        let mut slots = GuardedVec::with_capacity_in(raw.len(), alloc);
        for &(name_opt, ty) in raw {
            let erased_ty = erase_regions(cx, ty, alloc);
            let key = match name_opt {
                Some(name) => {
                    if name.is_empty() || name.contains(',') {
                        return Err(ProductRowError::InvalidFieldName { name });
                    }
                    SlotKey::Named(name)
                }
                None => SlotKey::ByType(erased_ty),
            };
            slots.push(ProductSlot { key, erased_ty, ty });
        }
        slots.sort_unstable_by(|a, b| a.key.cmp(&b.key));
        for w in slots.windows(2) {
            if let [a, b] = w {
                if a.key == b.key {
                    return Err(ProductRowError::DuplicateSlot { key: a.key });
                }
            }
        }

        let mut lacks = GuardedVec::with_capacity_in(lacks_raw.len(), alloc);
        for &lk in lacks_raw {
            let norm = match lk {
                SlotKey::Named(name) => SlotKey::Named(name),
                SlotKey::ByType(t) => SlotKey::ByType(erase_regions(cx, t, alloc)),
            };
            lacks.push(norm);
        }
        lacks.sort_unstable();
        lacks.dedup();

        Ok(Self { slots, tail, lacks })
    }

    /// Lifts a closed [`RecordTy`] directly into a [`ProductRow`] with zero loss of information.
    pub fn from_record(rec: &RecordTy<'_, 's>, tail: Option<RowVar>, alloc: Alloc<'a>) -> Self {
        let mut slots = GuardedVec::with_capacity_in(rec.len(), alloc);
        for f in rec.fields() {
            slots.push(ProductSlot {
                key: SlotKey::Named(f.name),
                erased_ty: f.key,
                ty: f.ty,
            });
        }
        Self { slots, tail, lacks: GuardedVec::new_in(alloc) }
    }

    /// Lifts a [`TypeSet`] (including its open row tail and `Lacks` bounds) directly into a [`ProductRow`].
    pub fn from_type_set(set: &TypeSet<'_>, alloc: Alloc<'a>) -> Self {
        let mut slots = GuardedVec::with_capacity_in(set.len(), alloc);
        for m in set.members() {
            slots.push(ProductSlot {
                key: SlotKey::ByType(m.key),
                erased_ty: m.key,
                ty: m.ty,
            });
        }
        let mut lacks = GuardedVec::with_capacity_in(set.lacks_bounds().len(), alloc);
        for &k in set.lacks_bounds() {
            lacks.push(SlotKey::ByType(k));
        }
        Self { slots, tail: set.tail(), lacks }
    }

    /// Canonical sorted slots.
    #[inline]
    pub fn slots(&self) -> &[ProductSlot<'s>] {
        &self.slots
    }

    /// Optional open row variable `..R`.
    #[inline]
    pub fn tail(&self) -> Option<RowVar> {
        self.tail
    }

    /// Sorted `Lacks` constraints on `tail`.
    #[inline]
    pub fn lacks(&self) -> &[SlotKey<'s>] {
        &self.lacks
    }

    /// Number of explicit slots.
    #[inline]
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` iff there are no explicit slots and no open tail.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty() && self.tail.is_none()
    }

    /// O(log N) lookup by canonical [`SlotKey`].
    #[inline]
    pub fn slot_index(&self, key: SlotKey<'_>) -> Option<usize> {
        self.slots.binary_search_by(|s| s.key.cmp(&key)).ok()
    }

    /// Canonical structural equality independent of original source field order.
    pub fn eq_canonical(&self, other: &ProductRow<'_, '_>) -> bool {
        self.tail == other.tail
            && self.lacks.as_slice() == other.lacks.as_slice()
            && self.slots.len() == other.slots.len()
            && self
                .slots
                .iter()
                .zip(other.slots.iter())
                .all(|(a, b)| a.key == b.key && a.erased_ty == b.erased_ty)
    }

    /// Extends `self` with a named or type-keyed slot (`{ extra: i32, ..r }` or `{ Burning, ..e }`),
    /// enforcing `R: Lacks<key>` when `self` has an open row tail `..R`.
    pub fn extend<'b>(
        &self,
        cx: &mut TyCx<'_>,
        name: Option<&'s str>,
        ty: Ty,
        alloc: Alloc<'b>,
    ) -> Result<ProductRow<'b, 's>, ProductRowError<'s>> {
        let erased_ty = erase_regions(cx, ty, alloc);
        let key = match name {
            Some(n) => {
                if n.is_empty() || n.contains(',') {
                    return Err(ProductRowError::InvalidFieldName { name: n });
                }
                SlotKey::Named(n)
            }
            None => SlotKey::ByType(erased_ty),
        };
        match self.slots.binary_search_by(|s| s.key.cmp(&key)) {
            Ok(_) => Err(ProductRowError::DuplicateSlot { key }),
            Err(pos) => {
                if let Some(row) = self.tail {
                    if self.lacks.binary_search(&key).is_err() {
                        return Err(ProductRowError::MissingLacksBound { row, slot: key });
                    }
                }
                let mut slots = GuardedVec::with_capacity_in(self.slots.len() + 1, alloc);
                if let Some(before) = self.slots.get(..pos) {
                    slots.extend_from_slice(before);
                }
                slots.push(ProductSlot { key, erased_ty, ty });
                if let Some(after) = self.slots.get(pos..) {
                    slots.extend_from_slice(after);
                }
                let mut lacks = GuardedVec::with_capacity_in(self.lacks.len(), alloc);
                lacks.extend_from_slice(&self.lacks);
                Ok(ProductRow { slots, tail: self.tail, lacks })
            }
        }
    }

    /// Unifies an open or closed pattern row `self` (e.g. `{ name: &str, ..R }` or
    /// `{ name: &str, Health, ..R }`) against a concrete closed product `concrete` in O(N + M)
    /// sorted merge, solving `R` to the exact residual [`ProductRow`] and verifying all `Lacks`
    /// bounds and slot types.
    pub fn unify_with_concrete<'b>(
        &self,
        concrete: &ProductRow<'_, 's>,
        alloc: Alloc<'b>,
    ) -> Result<Option<(RowVar, ProductRow<'b, 's>)>, ProductRowError<'s>> {
        if let Some(rhs) = concrete.tail {
            return Err(match self.tail {
                Some(lhs) => ProductRowError::BothOpen { lhs, rhs },
                None => ProductRowError::OpenConcrete { row: rhs },
            });
        }
        Ok(self.unify_impl(concrete, None, alloc)?.lhs_binding)
    }

    /// Unifies two potentially open [`ProductRow`]s (`self` and `other`) via [`plan_row_unify`],
    /// introducing `fresh_tail` when both rows are open and have disjoint extra slots.
    pub fn unify_rows<'b>(
        &self,
        other: &ProductRow<'_, 's>,
        fresh_tail: RowVar,
        alloc: Alloc<'b>,
    ) -> Result<OpenRowBindings<'b, 's>, ProductRowError<'s>> {
        self.unify_impl(other, Some(fresh_tail), alloc)
    }

    fn unify_impl<'b>(
        &self,
        other: &ProductRow<'_, 's>,
        fresh_tail: Option<RowVar>,
        alloc: Alloc<'b>,
    ) -> Result<OpenRowBindings<'b, 's>, ProductRowError<'s>> {
        let mut lhs_pairs = GuardedVec::with_capacity_in(self.slots.len(), alloc);
        for &s in self.slots.iter() {
            lhs_pairs.push((s.key, s));
        }
        let mut rhs_pairs = GuardedVec::with_capacity_in(other.slots.len(), alloc);
        for &s in other.slots.iter() {
            rhs_pairs.push((s.key, s));
        }
        let plan = plan_row_unify(
            RowSide { slots: &lhs_pairs, open: self.tail.is_some(), lacks: &self.lacks },
            RowSide { slots: &rhs_pairs, open: other.tail.is_some(), lacks: &other.lacks },
            alloc,
        )
        .map_err(|err| match err {
            RowPlanError::MissingInRhs { key } => ProductRowError::MissingSlot { key },
            RowPlanError::MissingInLhs { key } => ProductRowError::UnexpectedSlot { key },
            RowPlanError::LacksViolatedOnLhs { key } => ProductRowError::LacksViolated {
                row: self.tail.expect("only open lhs has Lacks bounds"),
                slot: key,
            },
            RowPlanError::LacksViolatedOnRhs { key } => ProductRowError::LacksViolated {
                row: other.tail.expect("only open rhs has Lacks bounds"),
                slot: key,
            },
        })?;
        for &(key, ps, cs) in plan.matched.iter() {
            if ps.ty != cs.ty {
                return Err(ProductRowError::TypeMismatch {
                    key,
                    expected: ps.ty,
                    found: cs.ty,
                });
            }
        }

        let mut merged_lacks = GuardedVec::new_in(alloc);
        if let (Some(lhs), Some(rhs)) = (self.tail, other.tail) {
            let left = !plan.lhs_only.is_empty();
            let right = !plan.rhs_only.is_empty();
            // A substitution R = { field, ..R } has no finite solution.
            if lhs == rhs && (left || right) {
                return Err(ProductRowError::BothOpen { lhs, rhs });
            }
            // The remaining tail must be disjoint from both explicit prefixes.
            merged_lacks.extend_from_slice(&self.lacks);
            merged_lacks.extend_from_slice(&other.lacks);
            for slot in self.slots.iter().chain(other.slots.iter()) {
                merged_lacks.push(slot.key);
            }
            merged_lacks.sort_unstable();
            merged_lacks.dedup();
        }

        let make_row = |entries: &[(SlotKey<'s>, ProductSlot<'s>)], tail: Option<RowVar>, lacks: &[SlotKey<'s>]| {
            let mut slots = GuardedVec::with_capacity_in(entries.len(), alloc);
            for &(_, s) in entries {
                slots.push(s);
            }
            let mut lk = GuardedVec::with_capacity_in(lacks.len(), alloc);
            lk.extend_from_slice(lacks);
            ProductRow { slots, tail, lacks: lk }
        };

        let (lhs_binding, rhs_binding) = match (self.tail, other.tail) {
            (None, None) => (None, None),
            (Some(l), None) => (Some((l, make_row(&plan.rhs_only, None, &[]))), None),
            (None, Some(r)) => (None, Some((r, make_row(&plan.lhs_only, None, &[])))),
            (Some(l), Some(r)) => {
                if plan.lhs_only.is_empty() && plan.rhs_only.is_empty() {
                    if l == r {
                        (None, None)
                    } else {
                        (Some((l, make_row(&[], Some(r), &merged_lacks))), None)
                    }
                } else if plan.lhs_only.is_empty() {
                    (Some((l, make_row(&plan.rhs_only, Some(r), &merged_lacks))), None)
                } else if plan.rhs_only.is_empty() {
                    (None, Some((r, make_row(&plan.lhs_only, Some(l), &merged_lacks))))
                } else {
                    let Some(join) = fresh_tail else {
                        return Err(ProductRowError::BothOpen { lhs: l, rhs: r });
                    };
                    if join == l || join == r {
                        return Err(ProductRowError::BothOpen { lhs: l, rhs: r });
                    }
                    (
                        Some((l, make_row(&plan.rhs_only, Some(join), &merged_lacks))),
                        Some((r, make_row(&plan.lhs_only, Some(join), &merged_lacks))),
                    )
                }
            }
        };
        Ok(OpenRowBindings { lhs_binding, rhs_binding })
    }

    /// Checks whether two slot borrows (e.g. `(&uniq r.name, &r.[Health])`) are disjoint.
    pub fn can_disjoint_borrow(&self, a: SlotKey<'s>, b: SlotKey<'s>) -> Result<bool, ProductRowError<'s>> {
        if self.slot_index(a).is_none() {
            return Err(ProductRowError::UnknownSlot { key: a });
        }
        if self.slot_index(b).is_none() {
            return Err(ProductRowError::UnknownSlot { key: b });
        }
        Ok(a != b)
    }

    /// Computes deterministic alignment-descending byte layout (identical regardless of source
    /// field declaration order).
    pub fn compute_layout<'b>(
        &self,
        size_align: impl Fn(Ty) -> (u32, u32),
        alloc: Alloc<'b>,
    ) -> ProductLayout<'b> {
        assert!(self.tail.is_none(), "open product row has no concrete layout");
        layout_fields(self.slots.iter().map(|slot| size_align(slot.ty)), alloc)
    }
}

/// Both public layout APIs are infallible. Reject impossible layouts before
/// returning offsets that could overlap or an undersized allocation.
pub(crate) fn layout_fields<'a>(
    fields: impl ExactSizeIterator<Item = (u32, u32)>,
    alloc: Alloc<'a>,
) -> ProductLayout<'a> {
    let mut order = GuardedVec::with_capacity_in(fields.len(), alloc);
    for (idx, (size, align)) in fields.enumerate() {
        assert!(align.is_power_of_two(), "invalid product field alignment");
        order.push((idx, size, align));
    }
    order.sort_unstable_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
    let mut offsets = GuardedVec::with_capacity_in(order.len(), alloc);
    offsets.resize(order.len(), 0u32);
    let mut cursor = 0u32;
    let mut max_align = 1u32;
    for &(idx, size, align) in order.iter() {
        max_align = max_align.max(align);
        let start = cursor.checked_next_multiple_of(align).expect("product offset exceeds u32");
        offsets[idx] = start;
        cursor = start.checked_add(size).expect("product field end exceeds u32");
    }
    let size = cursor.checked_next_multiple_of(max_align).expect("padded product exceeds u32");
    ProductLayout { offsets, size, align: max_align }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::*;
    use crate::ids::{Def, IntTy, List, UintTy};

    #[test]
    fn matching_erased_keys_do_not_prove_value_lifetimes() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let expected = cx.tys.reference(crate::Region::STATIC, Ty::BOOL, crate::Mutability::Not);
        let region = cx.tys.re_early_param(0);
        let found = cx.tys.reference(region, Ty::BOOL, crate::Mutability::Not);
        for name in [Some("field"), None] {
            let lhs = ProductRow::from_entries(&mut cx, &[(name, expected)], None, &[], a).unwrap();
            let rhs = ProductRow::from_entries(&mut cx, &[(name, found)], None, &[], a).unwrap();
            assert!(lhs.eq_canonical(&rhs));
            let err = ProductRowError::TypeMismatch { key: lhs.slots()[0].key, expected, found };
            assert_eq!(lhs.unify_with_concrete(&rhs, a).unwrap_err(), err);
            assert!(matches!(lhs.unify_rows(&rhs, RowVar(1), a), Err(e) if e == err));
        }
    }

    #[test]
    fn reject_open_concrete_and_recursive_substitutions() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let r = RowVar(1);
        let x = ProductRow::from_entries(&mut cx, &[(Some("x"), Ty::BOOL)], Some(r), &[], a).unwrap();
        let y = ProductRow::from_entries(&mut cx, &[(Some("y"), Ty::BOOL)], Some(RowVar(2)), &[], a).unwrap();
        let open = ProductRow::from_entries(&mut cx, &[], Some(r), &[], a).unwrap();
        assert_eq!(ProductRow::empty(a).unify_with_concrete(&open, a).unwrap_err(),
            ProductRowError::OpenConcrete { row: r });
        assert!(open.unify_rows(&x, RowVar(3), a).is_err());
        assert!(x.unify_rows(&y, r, a).is_err());
        let joined = x.unify_rows(&y, RowVar(3), a).unwrap();
        let (_, residual) = joined.lhs_binding.unwrap();
        let xy = ProductRow::from_entries(&mut cx,
            &[(Some("x"), Ty::BOOL), (Some("y"), Ty::BOOL)], None, &[], a).unwrap();
        assert_eq!(residual.unify_with_concrete(&xy, a).unwrap_err(),
            ProductRowError::LacksViolated { row: RowVar(3), slot: SlotKey::Named("x") });
    }

    #[test]
    #[should_panic(expected = "open product row")]
    fn open_row_has_no_layout() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let row = ProductRow::from_entries(&mut cx, &[], Some(RowVar(0)), &[], a).unwrap();
        row.compute_layout(|_| (1, 1), a);
    }

    #[test]
    #[should_panic(expected = "invalid product field alignment")]
    fn reject_non_power_of_two_alignment() {
        let h = heap();
        let a = h.alloc();
        let rec = RecordTy::from_erased(&[("x", Ty::BOOL)], a).unwrap();
        ProductRow::from_record(&rec, None, a).compute_layout(|_| (3, 3), a);
    }

    #[test]
    #[should_panic(expected = "product field end exceeds u32")]
    fn reject_unrepresentable_field_end() {
        let h = heap();
        let a = h.alloc();
        let rec = RecordTy::from_erased(&[("x", Ty::BOOL), ("y", Ty::BOOL)], a).unwrap();
        ProductRow::from_record(&rec, None, a).compute_layout(|_| (1 << 31, 1), a);
    }

    #[test]
    fn open_row_polymorphism_works_on_named_records_and_mixed_type_sets() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);

        let u32_ty = Ty::uint(UintTy::U32);
        let i64_ty = Ty::int(IntTy::I64);
        let health = cx.tys.adt(Def(1), List::EMPTY);
        let armor = cx.tys.adt(Def(2), List::EMPTY);
        let row_r = RowVar(0);

        // Open named+type-keyed row: `{ name: &str, Health, ..R }` where `R: Lacks<"deleted">`
        let pattern = ProductRow::from_entries(
            &mut cx,
            &[(Some("name"), Ty::STR), (None, health)],
            Some(row_r),
            &[SlotKey::Named("deleted")],
            a,
        )
        .expect("valid open mixed row");

        // Concrete product in arbitrary order: `{ Armor, depth: u32, Health, name: &str }`
        let concrete = ProductRow::from_entries(
            &mut cx,
            &[(None, armor), (Some("depth"), u32_ty), (None, health), (Some("name"), Ty::STR)],
            None,
            &[],
            a,
        )
        .expect("valid concrete mixed row");

        // Unification solves `R = { depth: u32, Armor }`!
        let (solved_var, residual) = pattern
            .unify_with_concrete(&concrete, a)
            .expect("row unifies")
            .expect("open row produces binding");
        assert_eq!(solved_var, row_r);
        let expected_res = ProductRow::from_entries(
            &mut cx,
            &[(Some("depth"), u32_ty), (None, armor)],
            None,
            &[],
            a,
        )
        .unwrap();
        assert!(residual.eq_canonical(&expected_res));

        // Extending `pattern` with `deleted: bool` succeeds (proven by `Lacks<"deleted">`),
        // while extending with `extra: i64` fails (`MissingLacksBound`)!
        let ext = pattern.extend(&mut cx, Some("deleted"), Ty::BOOL, a).expect("lacks satisfied");
        assert_eq!(ext.len(), 3);
        assert_eq!(
            pattern.extend(&mut cx, Some("extra"), i64_ty, a).unwrap_err(),
            ProductRowError::MissingLacksBound { row: row_r, slot: SlotKey::Named("extra") }
        );

        // Concrete product containing `deleted` violates `R: Lacks<"deleted">`.
        let violating = concrete.extend(&mut cx, Some("deleted"), Ty::BOOL, a).unwrap();
        assert_eq!(
            pattern.unify_with_concrete(&violating, a).unwrap_err(),
            ProductRowError::LacksViolated { row: row_r, slot: SlotKey::Named("deleted") }
        );

        // Disjoint borrows: `(&uniq p.name, &p.[Health])` ok; `(&uniq p.name, &p.name)` false!
        assert_eq!(
            concrete.can_disjoint_borrow(SlotKey::Named("name"), SlotKey::ByType(health)),
            Ok(true)
        );
        assert_eq!(
            concrete.can_disjoint_borrow(SlotKey::Named("name"), SlotKey::Named("name")),
            Ok(false)
        );
    }

    #[test]
    fn bridges_cleanly_from_record_ty_and_type_set_with_identical_layout() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let u32_ty = Ty::uint(UintTy::U32);
        let i64_ty = Ty::int(IntTy::I64);

        let rec = RecordTy::from_fields(&mut cx, &[("flag", Ty::BOOL), ("count", u32_ty), ("big", i64_ty)], a)
            .unwrap();
        let lifted_rec = ProductRow::from_record(&rec, None, a);
        let layout = lifted_rec.compute_layout(
            |t| if t == i64_ty { (8, 8) } else if t == u32_ty { (4, 4) } else { (1, 1) },
            a,
        );
        assert_eq!(layout.size, 16);
        assert_eq!(layout.align, 8);

        let ts = TypeSet::from_members(&mut cx, &[u32_ty, i64_ty], Some(RowVar(1)), &[Ty::BOOL], a).unwrap();
        let lifted_ts = ProductRow::from_type_set(&ts, a);
        assert_eq!(lifted_ts.len(), 2);
        assert_eq!(lifted_ts.tail(), Some(RowVar(1)));
        assert_eq!(lifted_ts.lacks(), &[SlotKey::ByType(Ty::BOOL)]);
    }

    #[test]
    fn open_to_open_row_unification_and_lacks_propagation() {
        let h = heap();
        let a = h.alloc();
        let mut cx = TyCx::new_in(a);
        let f32_ty = Ty::float(crate::ids::FloatTy::F32);
        let i32_ty = Ty::int(IntTy::I32);

        let r1 = RowVar(1);
        let r2 = RowVar(2);
        let r_join = RowVar(3);

        // 1. Disjoint extra fields on both sides: `{ pos: f32, ..R1 }` vs `{ vel: f32, ..R2 }`
        //    binds `R1 = { vel: f32, ..R3 }` and `R2 = { pos: f32, ..R3 }`.
        let lhs = ProductRow::from_entries(&mut cx, &[(Some("pos"), f32_ty)], Some(r1), &[], a).unwrap();
        let rhs = ProductRow::from_entries(&mut cx, &[(Some("vel"), f32_ty)], Some(r2), &[], a).unwrap();
        let bindings = lhs.unify_rows(&rhs, r_join, a).expect("open-open unifies");
        let (lv, lrow) = bindings.lhs_binding.expect("lhs tail bound");
        let (rv, rrow) = bindings.rhs_binding.expect("rhs tail bound");
        assert_eq!(lv, r1);
        assert_eq!(rv, r2);
        assert_eq!(lrow.tail(), Some(r_join));
        assert_eq!(rrow.tail(), Some(r_join));
        assert_eq!(lrow.slot_index(SlotKey::Named("vel")), Some(0));
        assert_eq!(rrow.slot_index(SlotKey::Named("pos")), Some(0));

        // 2. Transitive open forwarding: `{ pos: f32, vel: f32, hp: i32, ..R1 }` into `{ pos: f32, vel: f32, ..R2 }`
        //    binds `R2 = { hp: i32, ..R1 }`.
        let wider_open = ProductRow::from_entries(
            &mut cx,
            &[(Some("pos"), f32_ty), (Some("vel"), f32_ty), (Some("hp"), i32_ty)],
            Some(r1),
            &[],
            a,
        )
        .unwrap();
        let pattern_open = ProductRow::from_entries(
            &mut cx,
            &[(Some("pos"), f32_ty), (Some("vel"), f32_ty)],
            Some(r2),
            &[],
            a,
        )
        .unwrap();
        let fwd = wider_open.unify_rows(&pattern_open, r_join, a).expect("wider open forwards cleanly");
        assert!(fwd.lhs_binding.is_none());
        let (bound_r2, res_r2) = fwd.rhs_binding.expect("R2 bound");
        assert_eq!(bound_r2, r2);
        assert_eq!(res_r2.tail(), Some(r1));
        assert_eq!(res_r2.len(), 1);
        assert_eq!(res_r2.slot_index(SlotKey::Named("hp")), Some(0));

        // 3. `Lacks` violation in open-to-open unification: `R2: Lacks<"hp">` rejects `wider_open`.
        let pattern_lacks_hp = ProductRow::from_entries(
            &mut cx,
            &[(Some("pos"), f32_ty), (Some("vel"), f32_ty)],
            Some(r2),
            &[SlotKey::Named("hp")],
            a,
        )
        .unwrap();
        let err = match wider_open.unify_rows(&pattern_lacks_hp, r_join, a) {
            Ok(_) => panic!("expected LacksViolated error"),
            Err(err) => err,
        };
        assert_eq!(err, ProductRowError::LacksViolated { row: r2, slot: SlotKey::Named("hp") });
    }
}
