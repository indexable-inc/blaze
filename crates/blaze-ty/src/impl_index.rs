//! Candidate lookup by trait and outer constructor. The solver must still unify
//! each candidate: a 32-bit shape can coarsen distinct nominal keys or arities.

use blaze_id::ItemKey;
use blaze_int::{Int, len32};
use blaze_own::{Alloc, AllocFailure, DropWith};
use blaze_own::cap::{CompactVec, Soa, Vec};

use crate::guarded::{Guard, guard};
use crate::ids::ix;
use crate::index::{Index, Probe};
use crate::{Def, FloatTy, IntTy, Mutability, SmallFloat, SubByteInt, Ty, TyId, TyKind, Tys, UintTy, hash};

/// Ordinal within the trait database. Sparse ids are valid.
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
        assert!(SubByteInt::is_valid_width(i.bits), "invalid integer shape width");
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
        let h = hash::words(key.0.0.as_chunks::<4>().0.iter().map(|w| u32::from_le_bytes(*w)));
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
        if (Ty::INT0..Ty::FLOAT0).contains(&k) || (0x200..0x400).contains(&k) {
            Some(Self::ANY_INT)
        } else if (Ty::FLOAT0..Ty::PRESET).contains(&k) || (0x100..0x104).contains(&k) {
            Some(Self::ANY_FLOAT)
        } else {
            None
        }
    }

    // Only accept words reachable through the public shape constructors,
    // including the two numeric query buckets generated by the builder.
    fn canonical(self) -> bool {
        match self.0 {
            5 => false, // Unit uses tuple(0).
            0x101..=0x103 | 0x1000_0000..=0x4fff_ffff | 0x8000_0000..=u32::MAX => true,
            0x200..=0x3ff => SubByteInt::of_code(self.0 - 0x200).is_some(),
            word => word <= Self::DYN_TRAIT.0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplSlice<'a> {
    pub exact: &'a [ImplId],
    pub blanket: &'a [ImplId],
}

pub struct TraitImplIndexBuilder<'a> {
    entries: Vec<(TraitId, SelfShapeKey, ImplId)>,
    alloc: Alloc<'a>,
}

impl Drop for TraitImplIndexBuilder<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.entries, Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> TraitImplIndexBuilder<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { entries: Vec::new(), alloc }
    }

    /// Materialize numeric wildcard queries at build time so lookup never merges slices.
    /// Panics for query-only numeric variables, which cannot be impl heads.
    pub fn insert(&mut self, trait_id: TraitId, shape: SelfShapeKey, id: ImplId) {
        assert!(
            shape != SelfShapeKey::ANY_INT && shape != SelfShapeKey::ANY_FLOAT,
            "numeric wildcard is a query-only shape"
        );
        with alloc = self.alloc {
            self.entries.push((trait_id, shape, id));
            if let Some(family) = shape.family() {
                self.entries.push((trait_id, family, id));
            }
        }
    }

    pub fn insert_blanket(&mut self, trait_id: TraitId, id: ImplId) {
        self.insert(trait_id, SelfShapeKey::BLANKET, id);
    }

    pub fn build(mut self) -> TraitImplIndex<'a> {
        let alloc = self.alloc;
        self.entries.sort_unstable();
        self.entries.dedup();
        let mut count = 0;
        let mut has_blankets = false;
        let mut prev = None;
        for &(t, s, _) in self.entries.iter() {
            if prev != Some((t, s)) {
                has_blankets |= s == SelfShapeKey::BLANKET;
                count += 1;
                prev = Some((t, s));
            }
        }
        let mut index = Index::with_capacity_in(count, alloc);
        let rows = with alloc = alloc { Soa::<Bucket>::with_capacity(count) };
        let mut rows = guard(rows, alloc);
        let members = with alloc = alloc { CompactVec::<ImplId>::with_capacity(self.entries.len()) };
        let mut members = guard(members, alloc);
        // Sorted runs give the prefix offsets directly, including blanket runs.
        let mut i = 0;
        while i < self.entries.len() {
            let (t, s, _) = self.entries[i];
            let Ok(start) = len32(i) else { panic!("impl member offset") };
            while i < self.entries.len() && (self.entries[i].0, self.entries[i].1) == (t, s) {
                with alloc = alloc { members.0.push(self.entries[i].2); }
                i += 1;
            }
            let Ok(end) = len32(i) else { panic!("impl member offset") };
            let Ok(id) = len32(rows.0.len()) else { panic!("impl bucket index") };
            // Each (trait, shape) has exactly one run, so the key is known absent.
            let Probe::Vacant(v) = index.probe(hash::row(0, t.0, s.0), |_| false) else { unreachable!() };
            with alloc = alloc { rows.0.push((t, s, start, end)); }
            let (ts, ss, _, _) = rows.0.columns();
            index.fill(v, id, |r| hash::row(0, ts[ix(r)].0, ss[ix(r)].0));
        }
        TraitImplIndex { index, rows, has_blankets, members }
    }
}

type Bucket = (TraitId, SelfShapeKey, u32, u32);

pub struct TraitImplIndex<'a> {
    index: Index<'a>,
    rows: Guard<'a, Soa<Bucket>>,
    has_blankets: bool,
    members: Guard<'a, CompactVec<ImplId>>,
}

impl TraitImplIndex<'_> {
    pub fn lookup(&self, trait_id: TraitId, shape: SelfShapeKey) -> ImplSlice<'_> {
        let (ts, ss, starts, ends) = self.rows.0.columns();
        let members = self.members.0.as_slice();
        let find = |key: SelfShapeKey| -> &[ImplId] {
            match self.index.probe(hash::row(0, trait_id.0, key.0), |r| {
                ts[ix(r)] == trait_id && ss[ix(r)] == key
            }) {
                Probe::Found(r) => &members[ix(starts[ix(r)])..ix(ends[ix(r)])],
                Probe::Vacant(_) => &[],
            }
        };
        ImplSlice {
            exact: if shape == SelfShapeKey::BLANKET { &[] } else { find(shape) },
            blanket: if self.has_blankets { find(SelfShapeKey::BLANKET) } else { &[] },
        }
    }

    pub fn lookup_ty(&self, tys: &Tys<'_>, trait_id: TraitId, self_ty: TyId) -> ImplSlice<'_> {
        self.lookup(trait_id, SelfShapeKey::from_ty(tys, self_ty))
    }
}

// BZIM01 stores the already sorted member array unchanged. Each run contributes
// a shape and an exclusive member end, each nonempty trait an id and an
// exclusive run end. Missing trait ids cost no space, even near u32::MAX.
const INDEX_MAGIC: &[u8; 8] = b"BZIM01\0\0";
const INDEX_HEADER: usize = 64;
const LE_MARKER: u32 = 0x0102_0304;
type LeWord = [u8; 4];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImplIndexError {
    Magic, Version, Endian, Bounds, Overflow, Padding, Order, Radix, Allocation,
}

fn index_count(n: usize) -> Result<u32, ImplIndexError> {
    match u32::try_from(n) {
        Ok(count) => Ok(count),
        Err(_) => Err(ImplIndexError::Overflow),
    }
}

/// Column bounds and zero padding are determined solely by the row counts.
fn index_end(start: usize, count: usize) -> Result<(usize, usize), ImplIndexError> {
    let size = count.checked_mul(4).ok_or(ImplIndexError::Overflow)?;
    let end = start.checked_add(size).ok_or(ImplIndexError::Overflow)?;
    let aligned = end.checked_add(15).ok_or(ImplIndexError::Overflow)? & !15;
    index_count(aligned)?;
    Ok((end, aligned))
}

// A Patricia tree over sorted u32 keys. Store only the split positions in
// preorder. A subtree of n keys occupies n-1 words, so both child addresses
// follow from the split. One zero at the end keeps tree and key offsets equal.
// Both children agree on one more high bit, bounding the depth by 32. Across
// a level the partition searches visit disjoint slices, even on skewed keys.
fn radix_splits(
    keys: &[LeWord], mut emit: impl FnMut(usize, LeWord) -> Result<(), ImplIndexError>,
) -> Result<(), ImplIndexError> {
    if keys.is_empty() { return Ok(()); }
    emit(keys.len() - 1, [0; 4])?;
    if keys.len() == 1 { return Ok(()); }
    let mut pending = [(0usize, 0usize); 32];
    let mut depth = 0;
    let mut pos = 0;
    let (mut lo, mut hi) = (0, keys.len());
    loop {
        while hi - lo > 1 {
            let diff = u32::from_le_bytes(keys[lo]) ^ u32::from_le_bytes(keys[hi - 1]);
            if diff == 0 || depth == pending.len() { return Err(ImplIndexError::Order); }
            let bit = 0x8000_0000u32 >> diff.leading_zeros();
            let mid = lo + keys[lo..hi].partition_point(|w| u32::from_le_bytes(*w) & bit == 0);
            if mid == lo || mid == hi { return Err(ImplIndexError::Order); }
            emit(pos, index_count(mid)?.to_le_bytes())?;
            pos += 1;
            pending[depth] = (mid, hi);
            depth += 1;
            hi = mid;
        }
        if depth == 0 { return Ok(()); }
        depth -= 1;
        (lo, hi) = pending[depth];
    }
}

fn radix_find(keys: &[LeWord], splits: &[LeWord], key: u32) -> Option<usize> {
    let (mut lo, mut hi, mut pos) = (0, keys.len(), 0);
    while hi - lo > 1 {
        let mid = ix(u32::from_le_bytes(splits[pos]));
        if key < u32::from_le_bytes(keys[mid]) {
            pos += 1;
            hi = mid;
        } else {
            pos += mid - lo;
            lo = mid;
        }
    }
    if keys.get(lo) == Some(&key.to_le_bytes()) { Some(lo) } else { None }
}

impl TraitImplIndex<'_> {
    /// Serialize sorted runs, including blankets, without scanning gaps in trait ids.
    pub fn encode_flat_aligned<A: core::alloc::Allocator>(
        &self, alloc: A,
    ) -> Result<blaze_own::Vec<u8, A>, ImplIndexError> {
        let (ids, keys, _, member_ends) = self.rows.0.columns();
        let runs = ids.len();
        let traits = ids.windows(2).filter(|p| p[0] != p[1]).count() + usize::from(runs != 0);
        let members = self.members.0.as_slice();
        let splits = traits.checked_add(runs).ok_or(ImplIndexError::Overflow)?;
        let counts = [traits, traits, runs, runs, members.len(), splits];
        let mut offsets = [0; 6];
        let mut size = INDEX_HEADER;
        for (i, &count) in counts.iter().enumerate() {
            offsets[i] = size;
            size = index_end(size, count)?.1;
        }
        let mut out = blaze_own::Vec::new_in(alloc);
        out.try_reserve_exact(size).map_err(|cause| match cause {
            AllocFailure::CapacityOverflow { .. } => ImplIndexError::Overflow,
            AllocFailure::Refused { .. } => ImplIndexError::Allocation,
        })?;
        out.resize(size, 0u8);
        out[..8].copy_from_slice(INDEX_MAGIC);
        out[8..12].copy_from_slice(&1u32.to_le_bytes());
        out[12..16].copy_from_slice(&LE_MARKER.to_le_bytes());
        for (i, &count) in counts.iter().enumerate() {
            let pos = 16 + i * 8;
            out[pos..pos + 4].copy_from_slice(&index_count(offsets[i])?.to_le_bytes());
            out[pos + 4..pos + 8].copy_from_slice(&index_count(count)?.to_le_bytes());
        }
        let mut put = |column: usize, i: usize, value: u32| {
            let at = offsets[column] + i * 4;
            out[at..at + 4].copy_from_slice(&value.to_le_bytes());
        };
        let mut ordinal = 0;
        for (i, &id) in ids.iter().enumerate() {
            if i + 1 == runs || ids[i + 1] != id {
                put(0, ordinal, id.0);
                put(1, ordinal, index_count(i + 1)?);
                ordinal += 1;
            }
            put(2, i, keys[i].0);
            put(3, i, member_ends[i]);
        }
        for (i, id) in members.iter().enumerate() { put(4, i, id.0); }
        let (data, tree) = out.as_mut_slice().split_at_mut(offsets[5]);
        let data: &[u8] = data;
        let words = |col: usize| data[offsets[col]..offsets[col] + counts[col] * 4].as_chunks::<4>().0;
        let mut put_split = |i: usize, w: LeWord| {
            tree[i * 4..i * 4 + 4].copy_from_slice(&w);
            Ok(())
        };
        radix_splits(words(0), &mut put_split)?;
        let ends = words(1);
        let shapes = words(2);
        for t in 0..traits {
            let range = csr_range(ends, t);
            radix_splits(&shapes[range.clone()], |i, w| put_split(traits + range.start + i, w))?;
        }
        Ok(out)
    }
}

/// Four-byte LE words stay borrowed even on hosts that require aligned loads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplIds<'a>(&'a [LeWord]);

impl<'a> ImplIds<'a> {
    pub fn len(self) -> usize { self.0.len() }
    pub fn is_empty(self) -> bool { self.0.is_empty() }
    pub fn get(self, i: usize) -> Option<ImplId> {
        self.0.get(i).map(|w| ImplId(u32::from_le_bytes(*w)))
    }
    pub fn iter(self) -> impl ExactSizeIterator<Item = ImplId> + 'a {
        self.0.iter().map(|w| ImplId(u32::from_le_bytes(*w)))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlatImplSlice<'a> {
    pub exact: ImplIds<'a>,
    pub blanket: ImplIds<'a>,
}

#[derive(Clone, Copy, Debug)]
pub struct TraitImplIndexView<'a> {
    traits: &'a [LeWord],
    trait_ends: &'a [LeWord],
    shapes: &'a [LeWord],
    member_ends: &'a [LeWord],
    members: &'a [LeWord],
    trait_splits: &'a [LeWord],
    shape_splits: &'a [LeWord],
}

fn csr_range(ends: &[LeWord], row: usize) -> core::ops::Range<usize> {
    let start = if row == 0 { 0 } else { ix(u32::from_le_bytes(ends[row - 1])) };
    start..ix(u32::from_le_bytes(ends[row]))
}

// A strict partition guarantees that validation visits each word once, even
// if an untrusted image tries to point every row at the same long run.
fn check_runs(ends: &[LeWord], keys: &[LeWord]) -> Result<(), ImplIndexError> {
    let mut start = 0;
    for word in ends {
        let end = ix(u32::from_le_bytes(*word));
        if end <= start || end > keys.len() { return Err(ImplIndexError::Bounds); }
        if keys[start..end].windows(2).any(|p| u32::from_le_bytes(p[0]) >= u32::from_le_bytes(p[1])) {
            return Err(ImplIndexError::Order);
        }
        start = end;
    }
    if start != keys.len() { return Err(ImplIndexError::Bounds); }
    Ok(())
}

impl<'a> TraitImplIndexView<'a> {
    // The family bucket must be the sorted union of the concrete runs.
    // Strict shape ordering bounds the number of cursors by the number of
    // concrete numeric shapes, independent of the number of impls.
    fn check_families(&self, range: core::ops::Range<usize>) -> Result<(), ImplIndexError> {
        let mut cursors = [(0u32, 0u32); 2 * 127 + 16];
        for query in [SelfShapeKey::ANY_INT, SelfShapeKey::ANY_FLOAT] {
            let mut count = 0;
            let mut wildcard = &self.members[..0];
            for r in range.clone() {
                let shape = SelfShapeKey(u32::from_le_bytes(self.shapes[r]));
                if shape.0 >= 0x400 { break; }
                if shape == query {
                    wildcard = &self.members[csr_range(self.member_ends, r)];
                } else if shape.family() == Some(query) {
                    let run = csr_range(self.member_ends, r);
                    cursors[count] = (index_count(run.start)?, index_count(run.end)?);
                    count += 1;
                }
            }
            if count == 0 && wildcard.is_empty() { continue; }
            // Advance one cursor per contributing run. Equal members in
            // different runs must consume the same wildcard word.
            for &word in wildcard {
                let mut found = false;
                for (cursor, end) in &mut cursors[..count] {
                    if *cursor < *end && self.members[ix(*cursor)] == word {
                        found = true;
                        *cursor += 1;
                    }
                }
                if !found { return Err(ImplIndexError::Order); }
            }
            if cursors[..count].iter().any(|(cursor, end)| cursor != end) {
                return Err(ImplIndexError::Order);
            }
        }
        Ok(())
    }

    /// Verify once at admission. The enclosing extent owns content integrity.
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, ImplIndexError> {
        let header = bytes.get(..INDEX_HEADER).ok_or(ImplIndexError::Bounds)?;
        if &header[..8] != INDEX_MAGIC { return Err(ImplIndexError::Magic); }
        let words = header.as_chunks::<4>().0;
        if u32::from_le_bytes(words[2]) != 1 { return Err(ImplIndexError::Version); }
        if u32::from_le_bytes(words[3]) != LE_MARKER { return Err(ImplIndexError::Endian); }
        let mut columns: [&[LeWord]; 6] = [&[]; 6];
        let mut start = INDEX_HEADER;
        for (i, column) in columns.iter_mut().enumerate() {
            if ix(u32::from_le_bytes(words[4 + 2 * i])) != start {
                return Err(ImplIndexError::Bounds);
            }
            let count = ix(u32::from_le_bytes(words[5 + 2 * i]));
            let (end, aligned) = index_end(start, count)?;
            if aligned > bytes.len() { return Err(ImplIndexError::Bounds); }
            if bytes[end..aligned].iter().any(|&b| b != 0) { return Err(ImplIndexError::Padding); }
            *column = bytes[start..end].as_chunks::<4>().0;
            start = aligned;
        }
        let [traits, trait_ends, shapes, member_ends, members, tree] = columns;
        if start != bytes.len() || traits.len() != trait_ends.len() || shapes.len() != member_ends.len()
            || tree.len() != traits.len() + shapes.len()
        {
            return Err(ImplIndexError::Bounds);
        }
        if traits.windows(2).any(|p| u32::from_le_bytes(p[0]) >= u32::from_le_bytes(p[1])) {
            return Err(ImplIndexError::Order);
        }
        check_runs(trait_ends, shapes)?;
        check_runs(member_ends, members)?;
        if shapes.iter().any(|&w| !SelfShapeKey(u32::from_le_bytes(w)).canonical()) {
            return Err(ImplIndexError::Order);
        }
        // Never follow a supplied branch until the entire tree matches the
        // canonical splits computed from checked, strictly increasing keys.
        let (trait_splits, shape_splits) = tree.split_at(traits.len());
        let check = |keys: &[LeWord], splits: &[LeWord]| {
            radix_splits(keys, |i, w| {
                if splits[i] == w { Ok(()) } else { Err(ImplIndexError::Radix) }
            })
        };
        check(traits, trait_splits)?;
        let view = Self { traits, trait_ends, shapes, member_ends, members, trait_splits, shape_splits };
        for t in 0..traits.len() {
            let range = csr_range(trait_ends, t);
            check(&shapes[range.clone()], &shape_splits[range.clone()])?;
            view.check_families(range)?;
        }
        Ok(view)
    }

    pub fn open_verified(bytes: &'a [u8]) -> Result<Self, ImplIndexError> {
        Self::from_bytes(bytes)
    }

    /// Dense trait ids index the directory directly. Sparse ids follow at
    /// most 32 radix branches, independent of the number of populated ids.
    pub fn trait_range(&self, id: TraitId) -> Option<core::ops::Range<usize>> {
        let i = if self.traits.get(ix(id.0)) == Some(&id.0.to_le_bytes()) {
            ix(id.0)
        } else {
            radix_find(self.traits, self.trait_splits, id.0)?
        };
        Some(csr_range(self.trait_ends, i))
    }

    pub fn lookup(&self, id: TraitId, shape: SelfShapeKey) -> FlatImplSlice<'a> {
        let Some(range) = self.trait_range(id) else {
            return FlatImplSlice { exact: ImplIds(&[]), blanket: ImplIds(&[]) };
        };
        let find = |key: SelfShapeKey| {
            match radix_find(&self.shapes[range.clone()], &self.shape_splits[range.clone()], key.0) {
                Some(i) => ImplIds(&self.members[csr_range(self.member_ends, range.start + i)]),
                None => ImplIds(&[]),
            }
        };
        FlatImplSlice {
            exact: if shape == SelfShapeKey::BLANKET { ImplIds(&[]) } else { find(shape) },
            blanket: find(SelfShapeKey::BLANKET),
        }
    }

    pub fn lookup_ty(&self, tys: &Tys<'_>, id: TraitId, self_ty: TyId) -> FlatImplSlice<'a> {
        self.lookup(id, SelfShapeKey::from_ty(tys, self_ty))
    }
}

#[cfg(test)]
mod tests {
    use super::{ImplId, ImplIndexError, ImplSlice, SelfShapeKey as Shape, TraitId,
        TraitImplIndexBuilder, TraitImplIndexView};
    use crate::ids::ix;
    use crate::{FloatTy, IntTy, List, SmallFloat, SubByteInt, Ty, Tys, UintTy};
    use blaze_id::{ContentId, ItemKey};
    use blaze_own::FixedVec;

    #[test]
    fn sparse_directory_handles_all_32_branch_levels() -> Result<(), ImplIndexError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        builder.insert(TraitId(0), Shape::ARRAY, ImplId(0));
        for bit in 0..32 {
            builder.insert(TraitId(1u32 << bit), Shape::ARRAY, ImplId(bit + 1));
        }
        let bytes = builder.build().encode_flat_aligned(alloc)?;
        let view = TraitImplIndexView::from_bytes(&bytes)?;
        for bit in 0..32 {
            let hits = view.lookup(TraitId(1u32 << bit), Shape::ARRAY);
            assert_eq!(hits.exact.get(0), Some(ImplId(bit + 1)));
        }
        assert_eq!(view.trait_range(TraitId(3)), None);
        Ok(())
    }

    #[test]
    fn flat_index_borrows_sparse_and_unaligned_pages() -> Result<(), ImplIndexError> {
        #[repr(align(16))]
        struct Page([u8; 512]);
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        builder.insert(TraitId(0), Shape::BOOL, ImplId(7));
        builder.insert(TraitId(0), Shape::BOOL, ImplId(1));
        builder.insert_blanket(TraitId(0), ImplId(99));
        builder.insert_blanket(TraitId(5), ImplId(15));
        builder.insert(TraitId(u32::MAX), Shape::ARRAY, ImplId(u32::MAX));
        builder.insert_blanket(TraitId(u32::MAX), ImplId(18));
        let index = builder.build();
        let last = index.lookup(TraitId(u32::MAX), Shape::ARRAY);
        assert_eq!(last.exact, &[ImplId(u32::MAX)]);
        assert_eq!(last.blanket, &[ImplId(18)]);
        let bytes = index.encode_flat_aligned(alloc)?;
        assert_eq!(bytes.as_slice(), index.encode_flat_aligned(alloc)?.as_slice());
        // The first trait's BOOL run starts at the fifth column's offset.
        let words = bytes.as_slice().as_chunks::<4>().0;
        let members = ix(u32::from_le_bytes(*words.get(12).ok_or(ImplIndexError::Bounds)?));
        let mut page = Page([0; 512]);
        for shift in [0, 1, 2, 3, 7] {
            let image = &mut page.0[shift..shift + bytes.len()];
            image.copy_from_slice(&bytes);
            let view = TraitImplIndexView::open_verified(image)?;
            let hits = view.lookup(TraitId(0), Shape::BOOL);
            assert_eq!(hits.exact.len(), 2);
            assert_eq!(hits.exact.get(1), Some(ImplId(7)));
            assert_eq!(hits.exact.0[0].as_ptr(), image[members..].as_ptr());
            assert_eq!(hits.blanket.get(0), Some(ImplId(99)));
            assert!(view.lookup(TraitId(5), Shape::BLANKET).exact.is_empty());
            assert_eq!(view.lookup(TraitId(5), Shape::ARRAY).blanket.get(0), Some(ImplId(15)));
            let mapped = view.lookup(TraitId(u32::MAX), Shape::ARRAY);
            assert!(mapped.exact.iter().eq(last.exact.iter().copied()));
            assert!(mapped.blanket.iter().eq(last.blanket.iter().copied()));
            assert_eq!(view.trait_range(TraitId(1)), None);
        }
        Ok(())
    }

    #[test]
    fn flat_index_rejects_invalid_directories_and_runs() -> Result<(), ImplIndexError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        builder.insert(TraitId(0), Shape::BOOL, ImplId(1));
        builder.insert(TraitId(0), Shape::BOOL, ImplId(2));
        builder.insert(TraitId(0), Shape::CHAR, ImplId(3));
        let mut bytes = builder.build().encode_flat_aligned(alloc)?;
        for end in 0..bytes.len() {
            assert!(TraitImplIndexView::from_bytes(&bytes[..end]).is_err());
        }
        // All six columns fit in one 16-byte block each.
        for (at, value, error) in [
            (0, 0, ImplIndexError::Magic), (8, 2, ImplIndexError::Version),
            (12, 0, ImplIndexError::Endian), (16, u32::MAX, ImplIndexError::Bounds),
            (20, u32::MAX, ImplIndexError::Overflow), (68, 1, ImplIndexError::Padding),
            (80, 3, ImplIndexError::Bounds), (96, u32::MAX, ImplIndexError::Order),
            (112, 0, ImplIndexError::Bounds), (116, 2, ImplIndexError::Bounds),
            (116, u32::MAX, ImplIndexError::Bounds), (128, 2, ImplIndexError::Order),
            (148, u32::MAX, ImplIndexError::Radix),
        ] {
            let word = bytes.get_mut(at..).and_then(<[u8]>::first_chunk_mut::<4>).ok_or(ImplIndexError::Bounds)?;
            let saved = core::mem::replace(word, value.to_le_bytes());
            assert_eq!(TraitImplIndexView::from_bytes(&bytes).unwrap_err(), error);
            bytes[at..at + 4].copy_from_slice(&saved);
        }
        Ok(())
    }

    #[test]
    fn flat_index_rejects_unreachable_shapes_and_inconsistent_family_members() -> Result<(), ImplIndexError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        builder.insert(TraitId(0), Shape::int(IntTy::I32), ImplId(7));
        let mut bytes = builder.build().encode_flat_aligned(alloc)?;
        let words = bytes.as_slice().as_chunks::<4>().0;
        let at = ix(u32::from_le_bytes(*words.get(12).ok_or(ImplIndexError::Bounds)?));
        bytes[at + 4..at + 8].copy_from_slice(&8u32.to_le_bytes());
        assert_eq!(TraitImplIndexView::from_bytes(&bytes).unwrap_err(), ImplIndexError::Order);
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        builder.insert(TraitId(0), Shape::BOOL, ImplId(7));
        let mut bytes = builder.build().encode_flat_aligned(alloc)?;
        let words = bytes.as_slice().as_chunks::<4>().0;
        let at = ix(u32::from_le_bytes(*words.get(8).ok_or(ImplIndexError::Bounds)?));
        bytes[at..at + 4].copy_from_slice(&0x5000_0000u32.to_le_bytes());
        assert_eq!(TraitImplIndexView::from_bytes(&bytes).unwrap_err(), ImplIndexError::Order);
        Ok(())
    }

    #[test]
    #[should_panic(expected = "invalid integer shape width")]
    fn invalid_integer_shape_is_unrepresentable() {
        let _ = Shape::sub_byte_int(SubByteInt { bits: 0, signed: false });
    }

    #[test]
    #[should_panic(expected = "query-only shape")]
    fn numeric_variables_cannot_define_impls() {
        let mut builder = TraitImplIndexBuilder::new_in(blaze_own::testing::heap().alloc());
        builder.insert(TraitId(0), Shape::ANY_INT, ImplId(0));
    }

    #[test]
    fn empty_and_colliding_buckets() -> Result<(), ImplIndexError> {
        let alloc = blaze_own::testing::heap().alloc();
        let t = TraitId(0);
        let empty = TraitImplIndexBuilder::new_in(alloc).build();
        assert_eq!(empty.lookup(t, Shape::BOOL), ImplSlice { exact: &[], blanket: &[] });
        let bytes = empty.encode_flat_aligned(alloc)?;
        let view = TraitImplIndexView::from_bytes(&bytes)?;
        assert_eq!(view.trait_range(t), None);
        let missing = view.lookup(t, Shape::BOOL);
        assert!(missing.exact.is_empty() && missing.blanket.is_empty());
        assert_eq!(missing.exact.get(usize::MAX), None);
        // Arity truncation intentionally coarsens these two heads to the same key.
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        builder.insert(t, Shape::tuple(1), ImplId(9));
        builder.insert(t, Shape::tuple(0x1000_0001), ImplId(3));
        let db = builder.build();
        assert_eq!(db.lookup(t, Shape::tuple(1)).exact, &[ImplId(3), ImplId(9)]);
        assert!(db.lookup(t, Shape::tuple(2)).exact.is_empty());
        Ok(())
    }

    #[test]
    fn sorted_slices_match_linear_scan() -> Result<(), ImplIndexError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = TraitImplIndexBuilder::new_in(alloc);
        let mut input = [(TraitId(0), Shape::BLANKET, ImplId(0)); 1024];
        let shapes = [
            Shape::BLANKET, Shape::BOOL, Shape::MUT_REF, Shape::ARRAY, Shape::int(IntTy::I16),
            Shape::uint(UintTy::U32), Shape::float(FloatTy::F64), Shape::tuple(3),
        ];
        for i in 0..1024u32 {
            let t = TraitId(i % 13);
            let s = shapes[ix((i / 13) % 8)];
            let id = ImplId((i * 43) % 71);
            input[ix(i)] = (t, s, id);
            builder.insert(t, s, id);
            builder.insert(t, s, id);
        }
        let db = builder.build();
        let bytes = db.encode_flat_aligned(alloc)?;
        let flat = TraitImplIndexView::from_bytes(&bytes)?;
        for t in 0..15 {
            for query in shapes.into_iter().chain([Shape::ANY_INT, Shape::ANY_FLOAT, Shape::SLICE]) {
                let mut exact = FixedVec::<ImplId, 71>::new();
                let mut blanket = FixedVec::<ImplId, 71>::new();
                for &(tr, s, id) in input.iter() {
                    if tr == TraitId(t) {
                        if s == Shape::BLANKET {
                            if !blanket.contains(&id) {
                                assert!(blanket.push(id).is_ok());
                            }
                        } else if query == s || (query == Shape::ANY_INT && (s == shapes[4] || s == shapes[5]))
                            || (query == Shape::ANY_FLOAT && s == shapes[6])
                        {
                            if !exact.contains(&id) {
                                assert!(exact.push(id).is_ok());
                            }
                        }
                    }
                }
                exact.sort_unstable();
                blanket.sort_unstable();
                let want = ImplSlice { exact: &exact, blanket: &blanket };
                assert_eq!(db.lookup(TraitId(t), query), want);
                let mapped = flat.lookup(TraitId(t), query);
                assert!(mapped.exact.iter().eq(want.exact.iter().copied()));
                assert!(mapped.blanket.iter().eq(want.blanket.iter().copied()));
            }
        }
        Ok(())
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
