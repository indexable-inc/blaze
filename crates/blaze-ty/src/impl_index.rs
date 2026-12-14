//! Candidate lookup by trait and outer constructor. The solver must still unify
//! each candidate: a 32-bit shape can coarsen distinct nominal keys or arities.

use blaze_id::ItemKey;
use blaze_int::{Int, len32};
use blaze_own::Alloc;
use blaze_own::cap::{CompactVec, Soa};

use crate::guarded::{Guard, GuardedVec, guard};
use crate::ids::ix;
use crate::index::{Index, Probe};
use crate::{Def, FloatTy, IntTy, Mutability, SmallFloat, SubByteInt, Ty, TyId, TyKind, Tys, UintTy, hash};

/// Dense ordinal within the trait database.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TraitId(pub u32);

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ImplId(pub u32);

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SelfShapeKey(u32);

impl SelfShapeKey {
    pub const BOOL: Self = Self(Ty::BOOL.index());
    pub const CHAR: Self = Self(Ty::CHAR.index());
    pub const STR: Self = Self(Ty::STR.index());
    pub const NEVER: Self = Self(Ty::NEVER.index());
    pub const BLANKET: Self = Self(Ty::ERROR.index());
    pub const ANY_INT: Self = Self(Ty::PRESET);
    pub const ANY_FLOAT: Self = Self(Ty::PRESET + 1);
    pub const REF: Self = Self(Ty::PRESET + 2);
    pub const MUT_REF: Self = Self(Ty::PRESET + 3);
    pub const OUT_REF: Self = Self(Ty::PRESET + 4);
    pub const PTR: Self = Self(Ty::PRESET + 5);
    pub const MUT_PTR: Self = Self(Ty::PRESET + 6);
    pub const SLICE: Self = Self(Ty::PRESET + 7);
    pub const ARRAY: Self = Self(Ty::PRESET + 8);
    pub const PAT: Self = Self(Ty::PRESET + 9);
    pub const DYN_TRAIT: Self = Self(Ty::PRESET + 10);

    pub const fn int(i: IntTy) -> Self {
        Self(Ty::int(i).index())
    }

    pub const fn uint(i: UintTy) -> Self {
        Self(Ty::uint(i).index())
    }

    pub const fn float(f: FloatTy) -> Self {
        Self(Ty::float(f).index())
    }

    pub const fn small_float(f: SmallFloat) -> Self {
        match f {
            SmallFloat::F16 => Self::float(FloatTy::F16),
            SmallFloat::Bf16 | SmallFloat::F8E4M3 | SmallFloat::F8E5M2 => Self(0x100 + f.code()),
        }
    }

    pub const fn sub_byte_int(i: SubByteInt) -> Self {
        Self(0x200 + i.code())
    }

    pub const fn reference(m: Mutability) -> Self {
        match m {
            Mutability::Not => Self::REF,
            Mutability::Mut => Self::MUT_REF,
        }
    }

    pub const fn ptr(m: Mutability) -> Self {
        match m {
            Mutability::Not => Self::PTR,
            Mutability::Mut => Self::MUT_PTR,
        }
    }

    pub const fn tuple(arity: u32) -> Self {
        Self(0x1000_0000 | (arity & 0x0fff_ffff))
    }

    pub const fn fn_ptr(arity: u32) -> Self {
        Self(0x2000_0000 | (arity & 0x0fff_ffff))
    }

    pub const fn union(arity: u32) -> Self {
        Self(0x3000_0000 | (arity & 0x0fff_ffff))
    }

    pub fn record(schema: u64, arity: u32) -> Self {
        let key = hash::fold_mul(schema ^ 0x9e37_79b9_7f4a_7c15, u64::from(arity) * 2 + 1);
        Self(0x4000_0000 | (key.truncate_to::<u32>() & 0x0fff_ffff))
    }

    /// Stable across workers even when their local Def ordinals differ.
    pub fn nominal(key: ItemKey) -> Self {
        let h = hash::words(key.0.0.chunks_exact(4).map(|w| u32::from_le_bytes([w[0], w[1], w[2], w[3]])));
        Self(0x8000_0000 | h.truncate_to::<u32>())
    }

    pub fn from_def(tys: &Tys<'_>, def: Def) -> Self {
        Self::nominal(tys.item_key(def))
    }

    pub fn from_ty(tys: &Tys<'_>, ty: TyId) -> Self {
        match tys.ty_kind(ty) {
            TyKind::Bool => Self::BOOL,
            TyKind::Char => Self::CHAR,
            TyKind::Str => Self::STR,
            TyKind::Never => Self::NEVER,
            TyKind::Int(i) => Self::int(i),
            TyKind::Uint(i) => Self::uint(i),
            TyKind::Float(f) => Self::float(f),
            TyKind::SubByteInt(i) => Self::sub_byte_int(i),
            TyKind::SmallFloat(f) => Self::small_float(f),
            TyKind::IntVar(_) => Self::ANY_INT,
            TyKind::FloatVar(_) => Self::ANY_FLOAT,
            TyKind::Ref(_, _, m) => Self::reference(m),
            TyKind::OutRef(..) => Self::OUT_REF,
            TyKind::RawPtr(_, m) => Self::ptr(m),
            TyKind::Slice(_) => Self::SLICE,
            TyKind::Array(..) => Self::ARRAY,
            TyKind::Pat(..) => Self::PAT,
            TyKind::Dynamic(..) => Self::DYN_TRAIT,
            TyKind::Tuple(l) => Self::tuple(tys.list_len(l)),
            TyKind::Union(l) => Self::union(tys.list_len(l)),
            TyKind::Record(schema, l) => Self::record(schema, tys.list_len(l)),
            TyKind::FnPtr(l, _) => Self::fn_ptr(tys.list_len(l).saturating_sub(1)),
            TyKind::Adt(d, _) | TyKind::Foreign(d) | TyKind::FnDef(d, _) | TyKind::Closure(d, _)
            | TyKind::CoroutineClosure(d, _) | TyKind::Coroutine(d, _) | TyKind::CoroutineWitness(d, _) => {
                Self::from_def(tys, d)
            }
            TyKind::Alias { .. } | TyKind::Param(_) | TyKind::Bound(..) | TyKind::Canonical(_)
            | TyKind::Placeholder(..) | TyKind::TyVar(_) | TyKind::Error | TyKind::NotAType => Self::BLANKET,
        }
    }

    fn family(self) -> Option<Self> {
        let k = self.0;
        if (Ty::INT0 <= k && k < Ty::FLOAT0) || (0x200 <= k && k < 0x400) {
            Some(Self::ANY_INT)
        } else if (Ty::FLOAT0 <= k && k < Ty::PRESET) || (0x100 <= k && k < 0x104) {
            Some(Self::ANY_FLOAT)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplSlice<'a> {
    pub exact: &'a [ImplId],
    pub blanket: &'a [ImplId],
}

pub struct TraitImplIndexBuilder<'a> {
    entries: GuardedVec<'a, (TraitId, SelfShapeKey, ImplId)>,
}

impl<'a> TraitImplIndexBuilder<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { entries: GuardedVec::new_in(alloc) }
    }

    /// Materialize numeric wildcard queries at build time so lookup never merges slices.
    /// Panics for query-only numeric variables, which cannot be impl heads.
    pub fn insert(&mut self, trait_id: TraitId, shape: SelfShapeKey, id: ImplId) {
        assert!(
            shape != SelfShapeKey::ANY_INT && shape != SelfShapeKey::ANY_FLOAT,
            "numeric wildcard is a query-only shape"
        );
        self.entries.push((trait_id, shape, id));
        if let Some(family) = shape.family() {
            self.entries.push((trait_id, family, id));
        }
    }

    pub fn insert_blanket(&mut self, trait_id: TraitId, id: ImplId) {
        self.insert(trait_id, SelfShapeKey::BLANKET, id);
    }

    pub fn build(mut self) -> TraitImplIndex<'a> {
        let alloc = self.entries.allocator();
        self.entries.sort_unstable();
        self.entries.dedup();
        let mut count = 0;
        let mut blanket_count = 0;
        let mut prev = None;
        for &(t, s, _) in self.entries.iter() {
            if s == SelfShapeKey::BLANKET {
                blanket_count = ix(t.0).checked_add(1).expect("trait range overflow");
            } else if prev != Some((t, s)) {
                count += 1;
                prev = Some((t, s));
            }
        }
        let mut blankets = GuardedVec::new_in(alloc);
        blankets.resize(blanket_count, (0, 0));
        let mut index = Index::with_capacity_in(count, alloc);
        let rows = with alloc = alloc { Soa::<Bucket>::with_capacity(count) };
        let mut rows = guard(rows, alloc);
        let members = with alloc = alloc { CompactVec::with_capacity(self.entries.len()) };
        let mut members = guard(members, alloc);
        // Sorted runs give the prefix offsets directly, including blanket runs.
        let mut i = 0;
        while i < self.entries.len() {
            let (t, s, _) = self.entries[i];
            let start = len32(i).expect("impl member offset");
            while i < self.entries.len() && (self.entries[i].0, self.entries[i].1) == (t, s) {
                with alloc = alloc { members.0.push(self.entries[i].2); }
                i += 1;
            }
            let end = len32(i).expect("impl member offset");
            if s == SelfShapeKey::BLANKET {
                blankets[ix(t.0)] = (start, end);
            } else {
                let id = len32(rows.0.len()).expect("impl bucket index");
                // Each (trait, shape) has exactly one run, so the key is known absent.
                let Probe::Vacant(v) = index.probe(hash::row(0, t.0, s.0), |_| false) else { unreachable!() };
                with alloc = alloc { rows.0.push((t, s, start, end)); }
                let (ts, ss, _, _) = rows.0.columns();
                index.fill(v, id, |r| hash::row(0, ts[ix(r)].0, ss[ix(r)].0));
            }
        }
        TraitImplIndex { index, rows, blankets, members }
    }
}

type Bucket = (TraitId, SelfShapeKey, u32, u32);

pub struct TraitImplIndex<'a> {
    index: Index<'a>,
    rows: Guard<'a, Soa<Bucket>>,
    blankets: GuardedVec<'a, (u32, u32)>,
    members: Guard<'a, CompactVec<ImplId>>,
}

impl TraitImplIndex<'_> {
    pub fn lookup(&self, trait_id: TraitId, shape: SelfShapeKey) -> ImplSlice<'_> {
        let (ts, ss, starts, ends) = self.rows.0.columns();
        let members = self.members.0.as_slice();
        let (a, b) = self.blankets.get(ix(trait_id.0)).copied().unwrap_or((0, 0));
        let exact: &[ImplId] = match self.index.probe(hash::row(0, trait_id.0, shape.0), |r| {
            ts[ix(r)] == trait_id && ss[ix(r)] == shape
        }) {
            Probe::Found(r) => &members[ix(starts[ix(r)])..ix(ends[ix(r)])],
            Probe::Vacant(_) => &[],
        };
        ImplSlice { exact, blanket: &members[ix(a)..ix(b)] }
    }

    pub fn lookup_ty(&self, tys: &Tys<'_>, trait_id: TraitId, self_ty: TyId) -> ImplSlice<'_> {
        self.lookup(trait_id, SelfShapeKey::from_ty(tys, self_ty))
    }
}

#[cfg(test)]
mod tests {
    use super::{ImplId, ImplSlice, SelfShapeKey as Shape, TraitId, TraitImplIndexBuilder};
    use crate::guarded::GuardedVec;
    use crate::ids::ix;
    use crate::{FloatTy, IntTy, List, SmallFloat, SubByteInt, Ty, Tys, UintTy};
    use blaze_id::{ContentId, ItemKey};

    #[test]
    #[should_panic(expected = "query-only shape")]
    fn numeric_variables_cannot_define_impls() {
        let mut builder = TraitImplIndexBuilder::new_in(blaze_own::testing::heap().alloc());
        builder.insert(TraitId(0), Shape::ANY_INT, ImplId(0));
    }

    #[test]
    fn empty_and_colliding_buckets() {
        let alloc = blaze_own::testing::heap().alloc();
        let t = TraitId(0);
        let empty = TraitImplIndexBuilder::new_in(alloc).build();
        assert_eq!(empty.lookup(t, Shape::BOOL), ImplSlice { exact: &[], blanket: &[] });
        // Arity truncation intentionally coarsens these two heads to the same key.
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        builder.insert(t, Shape::tuple(1), ImplId(9));
        builder.insert(t, Shape::tuple(0x1000_0001), ImplId(3));
        let db = builder.build();
        assert_eq!(db.lookup(t, Shape::tuple(1)).exact, &[ImplId(3), ImplId(9)]);
        assert!(db.lookup(t, Shape::tuple(2)).exact.is_empty());
    }

    #[test]
    fn sorted_slices_match_linear_scan() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        let mut input = GuardedVec::new_in(alloc);
        let shapes = [
            Shape::BLANKET, Shape::BOOL, Shape::MUT_REF, Shape::ARRAY, Shape::int(IntTy::I16),
            Shape::uint(UintTy::U32), Shape::float(FloatTy::F64), Shape::tuple(3),
        ];
        for i in 0..1024u32 {
            let t = TraitId(i % 13);
            let s = shapes[ix((i / 13) % 8)];
            let id = ImplId((i * 43) % 71);
            input.push((t, s, id));
            builder.insert(t, s, id);
            builder.insert(t, s, id);
        }
        let db = builder.build();
        for t in 0..15 {
            for query in shapes.into_iter().chain([Shape::ANY_INT, Shape::ANY_FLOAT, Shape::SLICE]) {
                let mut exact = GuardedVec::new_in(alloc);
                let mut blanket = GuardedVec::new_in(alloc);
                for &(tr, s, id) in input.iter() {
                    if tr == TraitId(t) {
                        if s == Shape::BLANKET {
                            blanket.push(id);
                        } else if query == s || (query == Shape::ANY_INT && (s == shapes[4] || s == shapes[5]))
                            || (query == Shape::ANY_FLOAT && s == shapes[6])
                        {
                            exact.push(id);
                        }
                    }
                }
                exact.sort_unstable();
                exact.dedup();
                blanket.sort_unstable();
                blanket.dedup();
                let want = ImplSlice { exact: exact.as_slice(), blanket: blanket.as_slice() };
                assert_eq!(db.lookup(TraitId(t), query), want);
            }
        }
    }

    #[test]
    fn lookup_uses_item_keys_and_numeric_families() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = Tys::new_in(alloc);
        let key = ItemKey(ContentId([7; 32]));
        let _ = tys.def(ItemKey(ContentId([6; 32])));
        let def = tys.def(key);
        let adt = tys.adt(def, List::EMPTY);
        let t = TraitId(2);
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        builder.insert(t, Shape::nominal(key), ImplId(9));
        builder.insert(t, Shape::int(IntTy::I32), ImplId(7));
        builder.insert(t, Shape::sub_byte_int(SubByteInt::I4), ImplId(8));
        builder.insert(t, Shape::small_float(SmallFloat::Bf16), ImplId(2));
        builder.insert(t, Shape::small_float(SmallFloat::F16), ImplId(1));
        builder.insert_blanket(t, ImplId(4));
        let db = builder.build();
        assert_eq!(db.lookup_ty(&tys, t, adt).exact, &[ImplId(9)]);
        let int = tys.int_var(0);
        assert_eq!(db.lookup_ty(&tys, t, int).exact, &[ImplId(7), ImplId(8)]);
        let float = tys.float_var(0);
        assert_eq!(db.lookup_ty(&tys, t, float).exact, &[ImplId(1), ImplId(2)]);
        assert_eq!(db.lookup(t, Shape::float(FloatTy::F16)).exact, &[ImplId(1)]);
        assert_eq!(db.lookup_ty(&tys, t, Ty::UNIT), ImplSlice { exact: &[], blanket: &[ImplId(4)] });
    }
}
