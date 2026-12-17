//! Canonical Type-Set Algebra & Row-Polymorphism Engine (`blaze-ty::type_set`).
//!
//! First-class compiler representation for anonymous product types keyed by member type
//! (`{MaxSpeed, Health}` == `{Health, MaxSpeed}`), implementing the rules of Blaze's type-set
//! design:
//!
//! 1. **Order-independent canonicalization**: members are sorted by their lifetime-erased [`Ty`]
//!    key, so `{MaxSpeed, Health}` and `{Health, MaxSpeed}` are structurally identical.
//! 2. **Lifetime erasure for keys**: `&'a T` and `&'b T` share the same erased key (`Region::ERASED`),
//!    so `{&'a T, &'b T}` is rejected as a duplicate while each valid member preserves its full
//!    region-bearing [`Ty`].
//! 3. **Open rows & `Lacks<T>` constraints**: `{Health, Armor, ..R}` unifies against any concrete
//!    superset `{Cargo, MaxSpeed, Health, Armor}` in O(N + M) sorted merge, solving
//!    `R = {Cargo, MaxSpeed}` and checking `Lacks<T>` bounds on extension (`{Burning, ..e}`).
//! 4. **Disjoint field borrows**: `(&mut s.[A], &s.[B])` is sound iff `erase(A) != erase(B)` and
//!    both exist in the set.
//! 5. **Deterministic alignment-descending layout**: `{MaxSpeed, Health}` and `{Health, MaxSpeed}`
//!    produce identical byte offsets and minimal padding.

use core::convert::Infallible;

use blaze_own::{Alloc, cap::Vec};

use crate::guarded::GuardedVec;

use crate::cx::TyCx;
use crate::fold::{AllInvariant, Hook, Step};
use crate::ids::{Node, Region, TAG_REGION, Ty};
use crate::infer::Vars;
use crate::tys::Tys;

/// Row-polymorphism tail variable (`..R`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RowVar(pub u32);

/// One member of a canonical [`TypeSet`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TypeSetMember {
    /// Lifetime-erased canonical key used for ordering, deduplication, lookup, and disjointness.
    pub key: Ty,
    /// Full member type preserving concrete lifetimes.
    pub ty: Ty,
}

/// Errors produced by type-set construction, extension, or row unification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeSetError {
    /// Two members have the same lifetime-erased key (e.g., `{Health, Health}` or `{&'a T, &'b T}`).
    DuplicateMember { key: Ty },
    /// Extending an open row `{.., ..R}` with `member` requires a `R: Lacks<member>` constraint.
    MissingLacksBound { row: RowVar, member: Ty },
    /// A concrete set violated an open row's `Lacks<member>` constraint.
    LacksViolated { row: RowVar, member: Ty },
    /// Expected member `key` was missing during row unification or projection.
    MissingMember { key: Ty },
    /// Closed set unification failed because an unexpected extra member `key` was present.
    UnexpectedMember { key: Ty },
    /// Both operands have unresolved tails.
    BothOpen { lhs: RowVar, rhs: RowVar },
    /// The supplied concrete set still has an unresolved tail.
    OpenConcrete { row: RowVar },
    /// Disjoint borrow query named a member not in the set.
    UnknownMember { key: Ty },
}

/// Hook that replaces every region in a type with [`Region::ERASED`].
struct EraseRegions;

impl Hook for EraseRegions {
    type Error = Infallible;

    #[inline]
    fn pre(&mut self, _tys: &mut Tys<'_>, _vars: &mut Vars<'_>, n: Node, _: u32, _: u8) -> Result<Step, Infallible> {
        if n.tag() == TAG_REGION {
            if n == Region::ERASED.node() {
                return Ok(Step::Keep);
            }
            return Ok(Step::Replace(Region::ERASED.node()));
        }
        if n.as_ty().is_some_and(|ty| ty.index() < Ty::PRESET) {
            return Ok(Step::Keep);
        }
        Ok(Step::Descend)
    }
}

/// Returns `ty` with all lifetimes replaced by [`Region::ERASED`].
///
/// Reuses `cx.eng` (and short-circuits in O(1) for primitive types) so
/// callers never leak a fresh 64 KiB fold cache into `scratch` per call.
pub fn erase_regions<'a>(cx: &mut TyCx<'_>, ty: Ty, scratch: Alloc<'a>) -> Ty {
    let _ = scratch;
    // A closed binder can hide bound regions from both FREE_REGIONS and outer_binder.
    if ty.index() < Ty::PRESET {
        return ty;
    }
    let mut vo = AllInvariant;
    let mut hook = EraseRegions;
    let Ok(node) = cx.eng.run(&mut cx.tys, &mut cx.vars, &mut vo, &mut hook, ty.node(), 0);
    let Some(root) = node.as_ty() else {
        unreachable!("region erasure must preserve the root type node");
    };
    root
}

/// Canonical, order-independent type set with optional open row tail `..R` and `Lacks<T>` bounds.
#[derive(Debug)]
pub struct TypeSet<'a> {
    /// Sorted strictly ascending by `member.key`.
    members: Vec<TypeSetMember>,
    /// Optional open row variable `..R`.
    tail: Option<RowVar>,
    /// Sorted strictly ascending list of erased keys proven absent from `tail` (`R: Lacks<K>`).
    lacks: Vec<Ty>,
    alloc: Alloc<'a>,
}

impl Drop for TypeSet<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _lacks = crate::GuardedVec::take_from(&mut self.lacks, alloc);
        let _members = crate::GuardedVec::take_from(&mut self.members, alloc);
    }
}

/// Computed field placement in a canonical type-set struct layout.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldLayout {
    pub key: Ty,
    pub ty: Ty,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

/// Total size and alignment of a canonical type-set layout.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SetLayout {
    pub size: u32,
    pub align: u32,
}

impl<'a> TypeSet<'a> {
    /// Constructs an empty closed type set `{}`.
    pub fn empty(alloc: Alloc<'a>) -> Self {
        Self {
            members: Vec::new(),
            tail: None,
            lacks: Vec::new(),
            alloc,
        }
    }

    /// Canonicalizes an unordered list of member types into a sorted, duplicate-free [`TypeSet`].
    /// Lifetimes are erased for key identity (`&'a T` and `&'b T` collide).
    pub fn from_members(
        cx: &mut TyCx<'_>,
        raw_members: &[Ty],
        tail: Option<RowVar>,
        lacks_raw: &[Ty],
        alloc: Alloc<'a>,
    ) -> Result<Self, TypeSetError> {
        let mut set = Self::empty(alloc);
        set.tail = tail;
        with alloc = alloc {
            set.members.reserve_exact(raw_members.len());
            for &ty in raw_members {
                let key = erase_regions(cx, ty, alloc);
                set.members.push(TypeSetMember { key, ty });
            }
        }
        set.members.sort_unstable_by_key(|m| m.key);
        for w in set.members.windows(2) {
            if w[0].key == w[1].key {
                return Err(TypeSetError::DuplicateMember { key: w[0].key });
            }
        }

        if tail.is_some() {
            with alloc = alloc {
                set.lacks.reserve_exact(lacks_raw.len());
                for &ty in lacks_raw {
                    set.lacks.push(erase_regions(cx, ty, alloc));
                }
            }
            set.lacks.sort_unstable();
            set.lacks.dedup();
        }

        Ok(set)
    }

    /// Canonical sorted member slice.
    #[inline]
    pub fn members(&self) -> &[TypeSetMember] {
        &self.members
    }

    /// Optional open row variable `..R`.
    #[inline]
    pub fn tail(&self) -> Option<RowVar> {
        self.tail
    }

    /// Sorted erased keys proven absent from `tail` (`R: Lacks<K>`).
    #[inline]
    pub fn lacks_bounds(&self) -> &[Ty] {
        &self.lacks
    }

    /// Number of explicit members.
    #[inline]
    pub fn len(&self) -> usize {
        self.members.len()
    }

    /// Returns `true` if there are no explicit members and no open row tail.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.members.is_empty() && self.tail.is_none()
    }

    /// Returns `true` iff `self` and `other` have identical canonical member keys, tail, and
    /// `Lacks` constraints — regardless of original declaration order.
    pub fn eq_canonical(&self, other: &TypeSet<'_>) -> bool {
        self.tail == other.tail
            && self.lacks.as_slice() == other.lacks.as_slice()
            && self.members.len() == other.members.len()
            && self
                .members
                .iter()
                .zip(other.members.iter())
                .all(|(a, b)| a.key == b.key && a.ty == b.ty)
    }

    /// O(log N) lookup of a member by its lifetime-erased key (`s.[Health]`).
    #[inline]
    pub fn lookup_key(&self, erased_key: Ty) -> Option<usize> {
        self.members.binary_search_by_key(&erased_key, |m| m.key).ok()
    }

    /// O(log N) lookup of a member by type (erasing lifetimes automatically).
    pub fn lookup(&self, cx: &mut TyCx<'_>, ty: Ty, scratch: Alloc<'_>) -> Option<usize> {
        let key = erase_regions(cx, ty, scratch);
        self.lookup_key(key)
    }

    /// Returns `true` iff `self` is proven not to contain `erased_key`.
    #[inline]
    pub fn is_proven_lacking(&self, erased_key: Ty) -> bool {
        if self.lookup_key(erased_key).is_some() {
            return false;
        }
        match self.tail {
            None => true,
            Some(_) => self.lacks.binary_search(&erased_key).is_ok(),
        }
    }

    /// Extends `self` with `ty` (`{Burning, ..e}` or `type Frigate = {Cargo, ..Ship}`).
    ///
    /// Rejects duplicates in closed sets and requires a `R: Lacks<ty>` bound when `self` has an
    /// open row tail `..R`.
    pub fn extend(&self, cx: &mut TyCx<'_>, ty: Ty, alloc: Alloc<'a>) -> Result<Self, TypeSetError> {
        let key = erase_regions(cx, ty, alloc);
        match self.members.binary_search_by_key(&key, |m| m.key) {
            Ok(_) => return Err(TypeSetError::DuplicateMember { key }),
            Err(pos) => {
                if let Some(row) = self.tail {
                    if self.lacks.binary_search(&key).is_err() {
                        return Err(TypeSetError::MissingLacksBound { row, member: key });
                    }
                }
                let mut set = Self::empty(alloc);
                set.tail = self.tail;
                with alloc = alloc {
                    set.members.reserve_exact(self.members.len() + 1);
                    set.members.extend_from_slice(&self.members[..pos]);
                    set.members.push(TypeSetMember { key, ty });
                    set.members.extend_from_slice(&self.members[pos..]);
                    set.lacks.extend_from_slice(&self.lacks);
                }
                Ok(set)
            }
        }
    }

    /// Disjoint union of two closed type sets in O(N + M) sorted merge.
    pub fn union_disjoint(&self, other: &TypeSet<'_>, alloc: Alloc<'a>) -> Result<Self, TypeSetError> {
        if let (Some(lhs), Some(rhs)) = (self.tail, other.tail) {
            return Err(TypeSetError::BothOpen { lhs, rhs });
        }
        let mut set = Self::empty(alloc);
        with alloc = alloc { set.members.reserve_exact(self.members.len() + other.members.len()); }
        let (mut i, mut j) = (0, 0);
        while i < self.members.len() && j < other.members.len() {
            let a = self.members[i];
            let b = other.members[j];
            if a.key == b.key {
                return Err(TypeSetError::DuplicateMember { key: a.key });
            } else if a.key < b.key {
                with alloc = alloc { set.members.push(a); }
                i += 1;
            } else {
                with alloc = alloc { set.members.push(b); }
                j += 1;
            }
        }
        with alloc = alloc {
            set.members.extend_from_slice(&self.members[i..]);
            set.members.extend_from_slice(&other.members[j..]);
        }

        set.tail = self.tail.or(other.tail);
        // Bounds belong exclusively to the surviving tail.
        let (bounds, added) = if self.tail.is_some() {
            (self.lacks_bounds(), other.members())
        } else {
            (other.lacks_bounds(), self.members())
        };
        // If one side was open, every explicit member from the other side must be proven lacked.
        if let Some(row) = set.tail {
            let mut next = 0;
            for m in added {
                while next < bounds.len() && bounds[next] < m.key {
                    next += 1;
                }
                if bounds.get(next) != Some(&m.key) {
                    return Err(TypeSetError::MissingLacksBound { row, member: m.key });
                }
            }
        }

        with alloc = alloc { set.lacks.extend_from_slice(bounds); }
        Ok(set)
    }

    /// Proves whether `(&mut s.[a], &s.[b])` or `(&mut s.[a], &mut s.[b])` are disjoint fields.
    pub fn can_borrow_disjoint(&self, cx: &mut TyCx<'_>, a: Ty, b: Ty, scratch: Alloc<'_>) -> Result<bool, TypeSetError> {
        let ka = erase_regions(cx, a, scratch);
        let kb = erase_regions(cx, b, scratch);
        if self.lookup_key(ka).is_none() {
            return Err(TypeSetError::UnknownMember { key: ka });
        }
        if self.lookup_key(kb).is_none() {
            return Err(TypeSetError::UnknownMember { key: kb });
        }
        Ok(ka != kb)
    }

    /// Unifies a pattern type set (`self`, e.g. `{Health, Armor, ..R}` with `R: Lacks<Burning>`)
    /// against a concrete closed type set `concrete` (e.g. `{Cargo, MaxSpeed, Health, Armor}`),
    /// returning the residual set bound to `..R` (`{Cargo, MaxSpeed}`).
    pub fn unify_open_row(&self, concrete: &TypeSet<'_>, alloc: Alloc<'a>) -> Result<Self, TypeSetError> {
        if let Some(rhs) = concrete.tail {
            return Err(match self.tail {
                Some(lhs) => TypeSetError::BothOpen { lhs, rhs },
                None => TypeSetError::OpenConcrete { row: rhs },
            });
        }

        let mut set = Self::empty(alloc);
        let residual = &mut set.members;
        with alloc = alloc { residual.reserve_exact(concrete.members.len().saturating_sub(self.members.len())); }
        let (mut i, mut j) = (0, 0);
        while i < self.members.len() && j < concrete.members.len() {
            let p = self.members[i];
            let c = concrete.members[j];
            if p.key == c.key {
                // Erased keys identify slots, but cannot prove lifetime equality.
                if p.ty != c.ty {
                    return Err(TypeSetError::MissingMember { key: p.key });
                }
                i += 1;
                j += 1;
            } else if p.key < c.key {
                return Err(TypeSetError::MissingMember { key: p.key });
            } else {
                // Member present in `concrete` but not explicitly named in `self` -> belongs to `..R`.
                if self.tail.is_none() {
                    return Err(TypeSetError::UnexpectedMember { key: c.key });
                }
                with alloc = alloc { residual.push(c); }
                j += 1;
            }
        }
        if i < self.members.len() {
            return Err(TypeSetError::MissingMember { key: self.members[i].key });
        }
        while j < concrete.members.len() {
            let c = concrete.members[j];
            if self.tail.is_none() {
                return Err(TypeSetError::UnexpectedMember { key: c.key });
            }
            with alloc = alloc { residual.push(c); }
            j += 1;
        }

        if let Some(row) = self.tail {
            let mut next = 0;
            for &forbidden in self.lacks.iter() {
                while next < residual.len() && residual[next].key < forbidden {
                    next += 1;
                }
                if next < residual.len() && residual[next].key == forbidden {
                    return Err(TypeSetError::LacksViolated { row, member: forbidden });
                }
            }
        }

        Ok(set)
    }

    /// Computes a deterministic, order-independent, alignment-descending physical struct layout
    /// from `(member_key, member_ty, size, align)` tuples.
    /// Panics on duplicate keys, invalid alignment or a layout exceeding u32.
    pub fn canonical_layout(
        fields: &[(Ty, Ty, u32, u32)],
        alloc: Alloc<'a>,
    ) -> (GuardedVec<'a, FieldLayout>, SetLayout) {
        let mut out = GuardedVec::with_capacity_in(fields.len(), alloc);
        for &(key, ty, size, align) in fields {
            assert!(align.is_power_of_two(), "invalid type-set field alignment");
            out.push(FieldLayout { key, ty, offset: 0, size, align });
        }
        out.sort_unstable_by_key(|field| field.key);
        assert!(out.windows(2).all(|pair| pair[0].key != pair[1].key), "duplicate type-set layout key");
        // Sort by descending alignment, breaking ties by canonical key so layout is 100%
        // independent of member declaration order.
        out.sort_unstable_by(|a, b| b.align.cmp(&a.align).then_with(|| a.key.cmp(&b.key)));

        let mut offset = 0u32;
        let mut max_align = 1u32;
        for field in out.iter_mut() {
            max_align = max_align.max(field.align);
            let Some(start) = offset.checked_next_multiple_of(field.align) else {
                panic!("type-set field offset overflow");
            };
            field.offset = start;
            let Some(end) = start.checked_add(field.size) else {
                panic!("type-set field end overflow");
            };
            offset = end;
        }
        let Some(size) = offset.checked_next_multiple_of(max_align) else {
            panic!("type-set tail padding overflow");
        };
        (out, SetLayout { size, align: max_align })
    }
}

#[cfg(test)]
mod tests {
    use super::{RowVar, SetLayout, Ty, TyCx, TypeSet, TypeSetError, erase_regions};
    use crate::ids::{Def, IntTy, List, Mutability, Region, UintTy};

    #[test]
    fn closed_binders_do_not_hide_region_keys() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let bound = cx.tys.re_bound(0, 0);
        let input = cx.tys.reference(bound, Ty::UNIT, Mutability::Not);
        let erased = cx.tys.reference(Region::ERASED, Ty::UNIT, Mutability::Not);
        let sig = cx.tys.mk_ty_list(&[input, Ty::UNIT]);
        let erased_sig = cx.tys.mk_ty_list(&[erased, Ty::UNIT]);
        let header = crate::tys::FnHeader::new(0, false, false, 1);
        let ptr = cx.tys.fn_ptr(sig, header);
        let expected = cx.tys.fn_ptr(erased_sig, header);
        assert_eq!(erase_regions(&mut cx, ptr, alloc), expected);
    }

    #[test]
    fn row_unification_requires_full_types_and_closed_input() -> Result<(), TypeSetError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);
        let param = cx.tys.re_early_param(0);
        let short = cx.tys.reference(param, Ty::UNIT, Mutability::Not);
        let long = cx.tys.reference(Region::STATIC, Ty::UNIT, Mutability::Not);
        let pattern = TypeSet::from_members(&mut cx, &[long], None, &[], alloc)?;
        let concrete = TypeSet::from_members(&mut cx, &[short], None, &[], alloc)?;
        assert!(matches!(pattern.unify_open_row(&concrete, alloc), Err(TypeSetError::MissingMember { .. })));
        let open = TypeSet::from_members(&mut cx, &[long], Some(RowVar(1)), &[], alloc)?;
        assert!(matches!(pattern.unify_open_row(&open, alloc), Err(TypeSetError::OpenConcrete { row: RowVar(1) })));
        assert!(matches!(open.unify_open_row(&open, alloc), Err(TypeSetError::BothOpen { .. })));
        Ok(())
    }

    #[test]
    fn closed_set_cannot_prove_constraints_on_unrelated_tail() -> Result<(), TypeSetError> {
        let alloc = blaze_own::testing::heap().alloc();
        let counting = blaze_own::testing::Counting::new(alloc);
        let erased = blaze_own::Erased::new(&counting);
        let mut cx = TyCx::new_in(alloc);
        let closed = TypeSet::from_members(&mut cx, &[], None, &[Ty::UNIT], alloc)?;
        let open = TypeSet::from_members(&mut cx, &[], Some(RowVar(1)), &[], alloc)?;
        for joined in [closed.union_disjoint(&open, alloc), open.union_disjoint(&closed, alloc)] {
            assert!(!joined?.is_proven_lacking(Ty::UNIT));
        }
        let bounded = TypeSet::from_members(&mut cx, &[], Some(RowVar(1)), &[Ty::BOOL, Ty::UNIT], alloc)?;
        let field = TypeSet::from_members(&mut cx, &[Ty::UNIT], None, &[], alloc)?;
        assert!(field.union_disjoint(&bounded, alloc).is_ok());
        assert!(matches!(open.union_disjoint(&field, erased.handle()), Err(TypeSetError::MissingLacksBound { .. })));
        counting.assert_empty();
        Ok(())
    }

    #[test]
    #[should_panic(expected = "invalid type-set field alignment")]
    fn rejects_zero_alignment() {
        let _ = TypeSet::canonical_layout(&[(Ty::UNIT, Ty::UNIT, 0, 0)], blaze_own::testing::heap().alloc());
    }

    #[test]
    #[should_panic(expected = "invalid type-set field alignment")]
    fn rejects_non_power_of_two_alignment() {
        let _ = TypeSet::canonical_layout(&[(Ty::UNIT, Ty::UNIT, 0, 3)], blaze_own::testing::heap().alloc());
    }

    #[test]
    #[should_panic(expected = "duplicate type-set layout key")]
    fn rejects_duplicate_layout_keys_across_alignments() {
        let fields = [(Ty::UNIT, Ty::UNIT, 0, 1), (Ty::UNIT, Ty::UNIT, 0, 4)];
        let _ = TypeSet::canonical_layout(&fields, blaze_own::testing::heap().alloc());
    }

    #[test]
    #[should_panic(expected = "type-set field end overflow")]
    fn rejects_field_end_overflow() {
        let fields = [(Ty::BOOL, Ty::BOOL, 1, 1), (Ty::UNIT, Ty::UNIT, u32::MAX, 1)];
        let _ = TypeSet::canonical_layout(&fields, blaze_own::testing::heap().alloc());
    }

    #[test]
    #[should_panic(expected = "type-set tail padding overflow")]
    fn rejects_tail_padding_overflow() {
        let fields = [(Ty::BOOL, Ty::BOOL, 2, 2), (Ty::UNIT, Ty::UNIT, u32::MAX - 2, 1)];
        let _ = TypeSet::canonical_layout(&fields, blaze_own::testing::heap().alloc());
    }

    #[test]
    fn canonical_order_lifetime_erasure_row_unification_and_lacks() -> Result<(), TypeSetError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        // Distinct nominal types via ADT defs.
        let health = cx.tys.adt(Def(1), List::EMPTY);
        let max_speed = cx.tys.adt(Def(2), List::EMPTY);
        let armor = cx.tys.adt(Def(3), List::EMPTY);
        let burning = cx.tys.adt(Def(4), List::EMPTY);
        let cargo = cx.tys.adt(Def(5), List::EMPTY);

        // 1. Order independence: {MaxSpeed, Health} == {Health, MaxSpeed}.
        let ship_a = TypeSet::from_members(&mut cx, &[max_speed, health], None, &[], alloc)?;
        let ship_b = TypeSet::from_members(&mut cx, &[health, max_speed], None, &[], alloc)?;
        assert!(ship_a.eq_canonical(&ship_b));

        // 2. Duplicate rejection: {Health, Health} fails.
        assert_eq!(
            TypeSet::from_members(&mut cx, &[health, health], None, &[], alloc).err(),
            Some(TypeSetError::DuplicateMember { key: health })
        );

        // 3. Lifetime erasure: {&'static u32, &'param0 u32} collide as duplicates!
        let u32_ty = Ty::uint(UintTy::U32);
        let ref_static = cx.tys.reference(Region::STATIC, u32_ty, Mutability::Not);
        let re0 = cx.tys.re_early_param(0);
        let ref_param = cx.tys.reference(re0, u32_ty, Mutability::Not);
        let erased_ref = erase_regions(&mut cx, ref_static, alloc);
        assert_eq!(erased_ref, erase_regions(&mut cx, ref_param, alloc));
        assert_eq!(
            TypeSet::from_members(&mut cx, &[ref_static, ref_param], None, &[], alloc).err(),
            Some(TypeSetError::DuplicateMember { key: erased_ref })
        );

        // 4. Disjoint borrow check: Health vs MaxSpeed is disjoint; Health vs Health is NOT.
        assert_eq!(ship_a.can_borrow_disjoint(&mut cx, health, max_speed, alloc), Ok(true));
        assert_eq!(ship_a.can_borrow_disjoint(&mut cx, health, health, alloc), Ok(false));

        // 5. Type extension: Frigate = {Cargo, ..Ship}.
        let frigate = ship_a.extend(&mut cx, cargo, alloc)?;
        assert_eq!(frigate.len(), 3);
        assert!(frigate.lookup(&mut cx, cargo, alloc).is_some());

        // 6. Open row unification & Lacks<Burning> bound.
        let r = RowVar(0);
        let open_no_lacks = TypeSet::from_members(&mut cx, &[health], Some(r), &[], alloc)?;
        assert_eq!(
            open_no_lacks.extend(&mut cx, burning, alloc).err(),
            Some(TypeSetError::MissingLacksBound { row: r, member: burning })
        );

        let open_with_lacks = TypeSet::from_members(&mut cx, &[health, armor], Some(r), &[burning], alloc)?;
        let ignited_open = open_with_lacks.extend(&mut cx, burning, alloc)?;
        assert_eq!(ignited_open.len(), 3);

        // Unify {Health, Armor, ..R} (where R: Lacks<Burning>) against {Cargo, MaxSpeed, Health, Armor}.
        let cruiser = TypeSet::from_members(&mut cx, &[cargo, max_speed, health, armor], None, &[], alloc)?;
        let solved_r = open_with_lacks.unify_open_row(&cruiser, alloc)?;
        assert!(solved_r.eq_canonical(&TypeSet::from_members(&mut cx, &[cargo, max_speed], None, &[], alloc)?));

        // Concrete set that already contains Burning violates `R: Lacks<Burning>`.
        let already_burning = cruiser.extend(&mut cx, burning, alloc)?;
        assert_eq!(
            open_with_lacks.unify_open_row(&already_burning, alloc).err(),
            Some(TypeSetError::LacksViolated { row: r, member: burning })
        );

        // 7. Canonical alignment-descending layout is order-independent and zero-waste.
        let i64_ty = Ty::int(IntTy::I64);
        let u8_ty = Ty::uint(UintTy::U8);
        let (lay1, tot1) = TypeSet::canonical_layout(
            &[(u8_ty, u8_ty, 1, 1), (i64_ty, i64_ty, 8, 8), (u32_ty, u32_ty, 4, 4)],
            alloc,
        );
        let (lay2, tot2) = TypeSet::canonical_layout(
            &[(u32_ty, u32_ty, 4, 4), (u8_ty, u8_ty, 1, 1), (i64_ty, i64_ty, 8, 8)],
            alloc,
        );
        assert_eq!(lay1.as_slice(), lay2.as_slice());
        assert_eq!(tot1, tot2);
        assert_eq!(tot1, SetLayout { size: 16, align: 8 });
        assert_eq!(lay1[0].offset, 0); // i64 at 0..8
        assert_eq!(lay1[1].offset, 8); // u32 at 8..12
        assert_eq!(lay1[2].offset, 12); // u8 at 12..13, padded to 16
        Ok(())
    }

    #[test]
    fn erase_regions_fast_path_and_reused_engine_consistency() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = TyCx::new_in(alloc);

        // Region-free primitives short-circuit via O(1) flags fast path.
        let u32_ty = Ty::uint(UintTy::U32);
        assert_eq!(erase_regions(&mut cx, u32_ty, alloc), u32_ty);

        // Nested region-bearing types (`&'a T`, `&'a out T`, tuple) erase cleanly across repeated
        // calls reusing `cx.eng` without polluting memo/stacks.
        let r0 = cx.tys.re_early_param(0);
        let r1 = cx.tys.re_early_param(1);
        let out_r0 = cx.tys.out_ref(r0, u32_ty);
        let out_r1 = cx.tys.out_ref(r1, u32_ty);
        let ref_r0 = cx.tys.reference(r0, out_r0, Mutability::Not);
        let ref_r1 = cx.tys.reference(r1, out_r1, Mutability::Not);
        let tup0 = cx.tys.tuple_of(&[ref_r0, u32_ty]);
        let tup1 = cx.tys.tuple_of(&[ref_r1, u32_ty]);

        let e0 = erase_regions(&mut cx, tup0, alloc);
        let e1 = erase_regions(&mut cx, tup1, alloc);
        assert_eq!(e0, e1);
        assert_eq!(erase_regions(&mut cx, e0, alloc), e0);
    }
}
