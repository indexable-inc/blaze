//! Differential impl rows and the read dependencies of cached goals.
//!
//! A row's full contents are its identity. Replacing a header is a retraction of
//! the old row and an insertion of the new one, even when the impl's Def stays
//! the same. A query sees its own head (or its numeric family), then blankets.

#![blaze::sans_io]

use core::hash::Hash;

use blaze_hash::cap::{Map, OrderMap, OrderSet, Set};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::DbspSolveStats;
use crate::facts::{ImplHeader, ImplPolarity, ImplSet, Question, Read};
use crate::prefilter::{self, Columns, Fingerprint, WIDTH};
use crate::term::{Def, FloatTy, IntTy, Shape, UintTy};

pub use crate::share::DbspSolverState;

pub type ZWeight = i32;
pub type TraitId = Def;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SelfHeadKey(pub Shape);

impl SelfHeadKey {
    pub const BLANKET: Self = Self(Shape::Blanket);

    fn numeric_family(self) -> Option<Self> {
        match self.0 {
            Shape::Int(_) | Shape::Uint(_) => Some(Self(Shape::AnyInt)),
            Shape::Float(_) => Some(Self(Shape::AnyFloat)),
            _ => None,
        }
    }

    fn matches(self, query: Self) -> bool {
        self == Self::BLANKET || self.query_heads().any(|head| head == query)
    }

    fn query_heads(self) -> impl Iterator<Item = Self> {
        core::iter::once(self).chain(self.numeric_family())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImplRow {
    pub impl_def: Def,
    pub shape: Shape,
    pub polarity: ImplPolarity,
    pub header_digest: u64,
    pub fingerprint: Fingerprint,
}

impl ImplRow {
    pub fn from_header(impl_def: Def, shape: Shape, header: ImplHeader<'_>) -> Self {
        Self {
            impl_def,
            shape,
            polarity: header.polarity,
            header_digest: header.digest,
            fingerprint: prefilter::fingerprint_impl(header.portable, header.args),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImplKey {
    pub trait_id: TraitId,
    pub head: SelfHeadKey,
    pub row: ImplRow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplChange {
    pub trait_id: TraitId,
    pub head: SelfHeadKey,
    pub row: ImplRow,
    pub weight: ZWeight,
}

impl ImplChange {
    pub fn entry(self) -> ZEntry<ImplKey> {
        ZEntry { key: ImplKey { trait_id: self.trait_id, head: self.head, row: self.row }, weight: self.weight }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct GoalDepKey {
    pub trait_id: TraitId,
    pub head: SelfHeadKey,
    pub goal_digest: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GoalDepChange {
    pub trait_id: TraitId,
    pub head: SelfHeadKey,
    pub goal_digest: u128,
    pub weight: ZWeight,
}

impl GoalDepChange {
    pub fn entry(self) -> ZEntry<GoalDepKey> {
        ZEntry {
            key: GoalDepKey { trait_id: self.trait_id, head: self.head, goal_digest: self.goal_digest },
            weight: self.weight,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZEntry<K> {
    pub key: K,
    pub weight: ZWeight,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZSetError {
    WeightOverflow,
    DeltaCountOverflow,
    InvalidImplHead { impl_def: Def, head: SelfHeadKey, shape: Shape },
    NegativeImplWeight { impl_def: Def },
    ConflictingImplRows { impl_def: Def },
}

/// A finitely supported signed relation. The dense entry column is important
/// when iterating a delta immediately after many retractions.
#[blaze::linear]
pub struct ZSet<K> {
    weights: OrderMap<K, ZWeight>,
}

impl<K: Copy + Eq + Hash> ZSet<K> {
    pub const fn new() -> Self {
        Self { weights: OrderMap::new() }
    }

    pub fn len(&self) -> usize {
        self.weights.len()
    }

    pub fn is_empty(&self) -> bool {
        self.weights.is_empty()
    }

    pub fn weight(&self, key: &K) -> ZWeight {
        self.weights.get(key).copied().unwrap_or(0)
    }

    pub fn entries(&self) -> impl ExactSizeIterator<Item = ZEntry<K>> + '_ {
        self.weights.iter().map(|(&key, &weight)| ZEntry { key, weight })
    }

    fn set_weight(&mut self, key: K, weight: ZWeight) using alloc: Alloc<'_> {
        if weight == 0 {
            let _ = self.weights.swap_remove(&key);
        } else {
            let _ = self.weights.insert(key, weight);
        }
    }

    pub fn add_weight(&mut self, key: K, weight: ZWeight) -> Result<(), ZSetError> using alloc: Alloc<'_> {
        let next = self.weight(&key).checked_add(weight).ok_or(ZSetError::WeightOverflow)?;
        self.set_weight(key, next);
        Ok(())
    }

    /// Integrate one consolidated delta in time proportional to its support.
    /// Any unrepresentable result leaves the state unchanged.
    pub fn integrate(&mut self, delta: &Self) -> Result<(), ZSetError> using alloc: Alloc<'_> {
        self.accumulate(delta, 1)
    }

    pub fn subtract(&mut self, other: &Self) -> Result<(), ZSetError> using alloc: Alloc<'_> {
        self.accumulate(other, -1)
    }

    fn accumulate(&mut self, delta: &Self, sign: i64) -> Result<(), ZSetError> using alloc: Alloc<'_> {
        for entry in delta.entries() {
            let sum = i64::from(self.weight(&entry.key)) + sign * i64::from(entry.weight);
            ZWeight::try_from(sum).map_err(|_| ZSetError::WeightOverflow)?;
        }
        for entry in delta.entries() {
            let sum = i64::from(self.weight(&entry.key)) + sign * i64::from(entry.weight);
            self.set_weight(entry.key, sum as ZWeight);
        }
        Ok(())
    }

    pub fn negate(&self) -> Result<Self, ZSetError> using alloc: Alloc<'_> {
        Self::consolidate_wide(self.entries().map(|entry| (entry.key, -i128::from(entry.weight))))
    }

    pub fn differentiate(previous: &Self, current: &Self) -> Result<Self, ZSetError> using alloc: Alloc<'_> {
        Self::consolidate_wide(
            current.entries().map(|entry| (entry.key, i128::from(entry.weight))).chain(
                previous.entries().map(|entry| (entry.key, -i128::from(entry.weight))),
            ),
        )
    }

    pub fn consolidate(entries: impl IntoIterator<Item = ZEntry<K>>) -> Result<Self, ZSetError> using alloc: Alloc<'_> {
        Self::consolidate_wide(entries.into_iter().map(|entry| (entry.key, i128::from(entry.weight))))
    }

    fn consolidate_wide(
        entries: impl IntoIterator<Item = (K, i128)>,
    ) -> Result<Self, ZSetError> using alloc: Alloc<'_> {
        // Widen before consolidating so a cancelling batch has the same result
        // in every order, including a batch containing i32::MIN.
        let mut wide = LinearGuard::new(Map::<K, i128>::new(), move |v: Map<K, i128>| v.drop_with(alloc));
        for (key, weight) in entries {
            let slot = wide.get_or_insert_with(&key, |&key| (key, 0));
            *slot = slot.checked_add(weight).ok_or(ZSetError::WeightOverflow)?;
        }
        let mut result = LinearGuard::new(Self::new(), move |v: Self| v.drop_with(alloc));
        for (&key, &weight) in wide.iter() {
            result.set_weight(key, ZWeight::try_from(weight).map_err(|_| ZSetError::WeightOverflow)?);
        }
        Ok(LinearGuard::dismiss(result))
    }
}

impl<'a, K> DropWith<Alloc<'a>> for ZSet<K> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { weights } = self;
        weights.drop_with(alloc);
    }
}

/// The signed delta of the full join. Each output key retains both input row
/// identities, so replacing an impl cannot cancel after projection onto its
/// goal digest. This operator works over arbitrary signed snapshots. The impl
/// index computes the indexed support projection for impl-only transactions
/// without enumerating these products.
pub fn bilinear_join(
    impls: &ZSet<ImplKey>,
    goals: &ZSet<GoalDepKey>,
    impl_delta: &ZSet<ImplKey>,
    goal_delta: &ZSet<GoalDepKey>,
) -> Result<ZSet<(ImplKey, GoalDepKey)>, ZSetError> using alloc: Alloc<'_> {
    fn product<'a>(
        impls: &'a ZSet<ImplKey>,
        goals: &'a ZSet<GoalDepKey>,
    ) -> impl Iterator<Item = ((ImplKey, GoalDepKey), i128)> + 'a {
        let count = if goals.is_empty() { 0 } else { impls.len() };
        impls.entries().take(count).flat_map(move |a| {
            goals
                .entries()
                .filter(move |b| a.key.trait_id == b.key.trait_id && a.key.head.matches(b.key.head))
                .map(move |b| ((a.key, b.key), i128::from(a.weight) * i128::from(b.weight)))
        })
    }
    ZSet::consolidate_wide(
        product(impl_delta, goals).chain(product(impls, goal_delta)).chain(product(impl_delta, goal_delta)),
    )
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DbspPlant {
    #[default]
    None,
    ForgetNegativeRetraction,
}

#[blaze::linear]
struct Bucket {
    impls: Vec<Def>,
    columns: Vec<u8>,
    stride: u32,
    digest: u64,
}

impl Bucket {
    const fn new() -> Self {
        Self { impls: Vec::new(), columns: Vec::new(), stride: 0, digest: 0 }
    }

    fn write(&mut self, rows: &[ImplRow]) using alloc: Alloc<'_> {
        self.impls.clear();
        self.impls.extend_from_iter(rows.iter().map(|row| row.impl_def));
        self.stride = prefilter::stride_for(rows.len() as u32);
        self.columns.clear();
        self.columns.resize(WIDTH * self.stride as usize, 0);
        prefilter::write_columns(rows.iter().map(|row| &row.fingerprint), self.stride, self.columns.as_mut_slice());
        self.digest =
            prefilter::bucket_digest(rows.iter().map(|row| (row.impl_def, row.header_digest, &row.fingerprint)));
    }

    fn view(&self) -> ImplSet<'_> {
        ImplSet {
            impls: self.impls.as_slice(),
            columns: Columns { bytes: self.columns.as_slice(), stride: self.stride, len: self.impls.len() as u32 },
            digest: self.digest,
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for Bucket {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { impls, columns, .. } = self;
        impls.drop_with(alloc);
        columns.drop_with(alloc);
    }
}

#[blaze::linear]
struct TraitImpls {
    rows: OrderMap<SelfHeadKey, ZSet<ImplRow>>,
    buckets: OrderMap<SelfHeadKey, Bucket>,
}

impl TraitImpls {
    const fn new() -> Self {
        Self { rows: OrderMap::new(), buckets: OrderMap::new() }
    }

    fn set_weight(&mut self, head: SelfHeadKey, row: ImplRow, weight: ZWeight) using alloc: Alloc<'_> {
        let entries = insert_if_absent(&mut self.rows, head, ZSet::new);
        entries.set_weight(row, weight);
        if entries.is_empty()
            && let Some(entries) = self.rows.swap_remove(&head)
        {
            entries.drop_with(alloc);
        }
    }

    fn append(&self, head: SelfHeadKey, rows: &mut Vec<ImplRow>) using alloc: Alloc<'_> {
        if let Some(bucket) = self.rows.get(&head) {
            rows.extend_from_iter(bucket.entries().map(|entry| entry.key));
        }
    }

    fn refresh(&mut self, head: SelfHeadKey, rows: &mut Vec<ImplRow>) using alloc: Alloc<'_> {
        const INTS: [IntTy; 6] = [IntTy::I8, IntTy::I16, IntTy::I32, IntTy::I64, IntTy::I128, IntTy::Isize];
        const UINTS: [UintTy; 6] = [UintTy::U8, UintTy::U16, UintTy::U32, UintTy::U64, UintTy::U128, UintTy::Usize];
        const FLOATS: [FloatTy; 4] = [FloatTy::F16, FloatTy::F32, FloatTy::F64, FloatTy::F128];
        rows.clear();
        match head.0 {
            Shape::AnyInt => {
                for shape in INTS.into_iter().map(Shape::Int).chain(UINTS.into_iter().map(Shape::Uint)) {
                    self.append(SelfHeadKey(shape), rows);
                }
            }
            Shape::AnyFloat => {
                for shape in FLOATS.into_iter().map(Shape::Float) {
                    self.append(SelfHeadKey(shape), rows);
                }
            }
            _ => self.append(head, rows),
        }
        if rows.is_empty() {
            if let Some(bucket) = self.buckets.swap_remove(&head) {
                bucket.drop_with(alloc);
            }
            // A query without its own matching heads shares the blanket view.
            return;
        }
        rows.sort_unstable_by_key(|row| row.impl_def);
        if head != SelfHeadKey::BLANKET {
            let first_blanket = rows.len();
            self.append(SelfHeadKey::BLANKET, rows);
            rows[first_blanket..].sort_unstable_by_key(|row| row.impl_def);
        }
        insert_if_absent(&mut self.buckets, head, Bucket::new).write(rows.as_slice());
    }
}

impl<'a> DropWith<Alloc<'a>> for TraitImpls {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { rows, buckets } = self;
        drop_values(rows, alloc);
        drop_values(buckets, alloc);
    }
}

fn insert_if_absent<'m, K: Copy + Eq + Hash, V: for<'a> DropWith<Alloc<'a>>>(
    map: &'m mut OrderMap<K, V>,
    key: K,
    make: impl FnOnce() -> V,
) -> &'m mut V using alloc: Alloc<'_> {
    if !map.contains_key(&key)
        && let Some(old) = map.insert(key, make())
    {
        old.drop_with(alloc);
    }
    map.get_mut(&key).expect("key was inserted")
}

fn drop_values<K: Copy, V: for<'a> DropWith<Alloc<'a>>>(#[blaze::consumes] map: OrderMap<K, V>, alloc: Alloc<'_>) {
    let mut map = map;
    while let Some((_, value)) = map.pop() {
        value.drop_with(alloc);
    }
    map.drop_with(alloc);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Dependency {
    Bucket(TraitId, SelfHeadKey),
    Header(Def),
}

/// Integrated impl rows, materialized query buckets and reverse cached-goal
/// reads. All buffers use the allocator supplied to the mutating operation.
#[blaze::linear]
pub struct DbspImplIndex {
    impls: OrderMap<TraitId, TraitImpls>,
    active_impls: Set<Def>,
    readers: OrderMap<Dependency, OrderSet<u128>>,
    trait_readers: OrderMap<TraitId, OrderMap<u128, usize>>,
    reads: OrderMap<u128, OrderSet<Dependency>>,
}

impl DbspImplIndex {
    pub const fn new() -> Self {
        Self {
            impls: OrderMap::new(),
            active_impls: Set::new(),
            readers: OrderMap::new(),
            trait_readers: OrderMap::new(),
            reads: OrderMap::new(),
        }
    }

    pub fn bucket_impls(&self, trait_id: TraitId, shape: Shape) -> ImplSet<'_> {
        if let Some(impls) = self.impls.get(&trait_id)
            && let Some(bucket) =
                impls.buckets.get(&SelfHeadKey(shape)).or_else(|| impls.buckets.get(&SelfHeadKey::BLANKET))
        {
            return bucket.view();
        }
        // Empty query results share a digest even if another head of this trait
        // has rows. Inserting that first unrelated row cannot spoil a replay.
        ImplSet { impls: &[], columns: Columns::EMPTY, digest: 0 }
    }

    pub(crate) fn has_trait_rows(&self, trait_id: TraitId) -> bool {
        self.impls.contains_key(&trait_id)
    }

    pub fn impl_weight(&self, trait_id: TraitId, head: SelfHeadKey, row: &ImplRow) -> ZWeight {
        self.impls.get(&trait_id).and_then(|i| i.rows.get(&head)).map_or(0, |rows| rows.weight(row))
    }

    pub fn record_goal(&mut self, digest: u128, reads: &[Read]) using alloc: Alloc<'_> {
        self.retract_goal(digest);
        for read in reads {
            match read.question {
                Question::Impls(trait_id, shape) => {
                    self.record_read(digest, Dependency::Bucket(trait_id, SelfHeadKey(shape)));
                }
                Question::ImplHeader(impl_def) => self.record_read(digest, Dependency::Header(impl_def)),
                Question::Specializes(a, b) => {
                    self.record_read(digest, Dependency::Header(a));
                    self.record_read(digest, Dependency::Header(b));
                }
                _ => {}
            }
        }
    }

    fn record_read(&mut self, digest: u128, dep: Dependency) using alloc: Alloc<'_> {
        if insert_if_absent(&mut self.reads, digest, OrderSet::new).insert(dep) {
            self.apply_read_delta(digest, dep, 1);
        }
    }

    pub fn retract_goal(&mut self, digest: u128) using alloc: Alloc<'_> {
        if let Some(deps) = self.reads.swap_remove(&digest) {
            for &dep in deps.iter() {
                self.apply_read_delta(digest, dep, -1);
            }
            deps.drop_with(alloc);
        }
    }

    fn apply_read_delta(&mut self, digest: u128, dep: Dependency, weight: ZWeight) using alloc: Alloc<'_> {
        if weight > 0 {
            insert_if_absent(&mut self.readers, dep, OrderSet::new).insert(digest);
        } else if let Some(readers) = self.readers.get_mut(&dep) {
            readers.swap_remove(&digest);
            if readers.is_empty()
                && let Some(readers) = self.readers.swap_remove(&dep)
            {
                readers.drop_with(alloc);
            }
        }
        if let Dependency::Bucket(trait_id, head) = dep {
            let change = GoalDepChange { trait_id, head, goal_digest: digest, weight }.entry();
            self.apply_trait_read_delta(change);
        }
    }

    fn apply_trait_read_delta(&mut self, change: ZEntry<GoalDepKey>) using alloc: Alloc<'_> {
        let key = change.key;
        if change.weight > 0 {
            let readers = insert_if_absent(&mut self.trait_readers, key.trait_id, OrderMap::new);
            let count = readers.get(&key.goal_digest).copied().unwrap_or(0);
            let _ = readers.insert(key.goal_digest, count + 1);
        } else if let Some(readers) = self.trait_readers.get_mut(&key.trait_id) {
            if let Some(count) = readers.get_mut(&key.goal_digest) {
                *count -= 1;
                if *count == 0 {
                    let _ = readers.swap_remove(&key.goal_digest);
                }
            }
            if readers.is_empty()
                && let Some(readers) = self.trait_readers.swap_remove(&key.trait_id)
            {
                readers.drop_with(alloc);
            }
        }
    }

    pub fn apply_impl_delta(&mut self, delta: &[ImplChange], stats: &mut DbspSolveStats) -> Result<Set<u128>, ZSetError>
    using alloc: Alloc<'_> {
        self.apply_impl_delta_with_plant(delta, DbspPlant::None, stats)
    }

    /// Integrate the consolidated delta into the touched raw buckets. Facts
    /// expose one candidate per active impl, so positive multiplicity is
    /// support for a row and a Def has only one active header at a time.
    /// Rebuilding contiguous candidate slices and SIMD columns visits the
    /// touched views.
    pub fn apply_impl_delta_with_plant(
        &mut self,
        delta: &[ImplChange],
        plant: DbspPlant,
        stats: &mut DbspSolveStats,
    ) -> Result<Set<u128>, ZSetError> using alloc: Alloc<'_> {
        let edits = delta
            .iter()
            .copied()
            .filter(|change| plant != DbspPlant::ForgetNegativeRetraction || change.weight >= 0);
        let batch = ZSet::consolidate(edits.map(ImplChange::entry))?;
        let batch = LinearGuard::new(batch, move |v: ZSet<ImplKey>| v.drop_with(alloc));
        let applied = stats.delta_impls_applied.checked_add(batch.len() as u64).ok_or(ZSetError::DeltaCountOverflow)?;
        let mut retired = LinearGuard::new(Set::<Def>::new(), move |v: Set<Def>| v.drop_with(alloc));
        let mut added = LinearGuard::new(Set::<Def>::new(), move |v: Set<Def>| v.drop_with(alloc));
        for ZEntry { key, weight } in batch.entries() {
            if key.head.0 != key.row.shape || matches!(key.head.0, Shape::AnyInt | Shape::AnyFloat) {
                return Err(ZSetError::InvalidImplHead {
                    impl_def: key.row.impl_def,
                    head: key.head,
                    shape: key.row.shape,
                });
            }
            let old = self.impl_weight(key.trait_id, key.head, &key.row);
            let next = old.checked_add(weight).ok_or(ZSetError::WeightOverflow)?;
            if next < 0 {
                return Err(ZSetError::NegativeImplWeight { impl_def: key.row.impl_def });
            }
            if old == 0 && !added.insert(key.row.impl_def) {
                return Err(ZSetError::ConflictingImplRows { impl_def: key.row.impl_def });
            }
            if next == 0 {
                retired.insert(key.row.impl_def);
            }
        }
        for &impl_def in added.iter() {
            if self.active_impls.contains(&impl_def) && !retired.contains(&impl_def) {
                return Err(ZSetError::ConflictingImplRows { impl_def });
            }
        }
        for &impl_def in retired.iter() {
            let _ = self.active_impls.remove(&impl_def);
        }
        for &impl_def in added.iter() {
            self.active_impls.insert(impl_def);
        }
        let mut touched = LinearGuard::new(
            OrderSet::<(TraitId, SelfHeadKey)>::new(),
            move |v: OrderSet<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );
        let mut blankets = LinearGuard::new(Set::<TraitId>::new(), move |v: Set<TraitId>| v.drop_with(alloc));
        for ZEntry { key, weight } in batch.entries() {
            let old = self.impl_weight(key.trait_id, key.head, &key.row);
            let next = old + weight;
            insert_if_absent(&mut self.impls, key.trait_id, TraitImpls::new).set_weight(key.head, key.row, next);
            if old == 0 || next == 0 {
                for head in key.head.query_heads() {
                    touched.insert((key.trait_id, head));
                }
                if key.head == SelfHeadKey::BLANKET {
                    blankets.insert(key.trait_id);
                }
            }
        }
        let invalid = self.invalidate_impl_join(&touched, &blankets, retired.iter().chain(added.iter()).copied());
        let invalid = LinearGuard::new(invalid, move |v: Set<u128>| v.drop_with(alloc));
        let mut rows = LinearGuard::new(Vec::<ImplRow>::new(), move |v: Vec<ImplRow>| v.drop_with(alloc));
        for &trait_id in blankets.iter() {
            if let Some(impls) = self.impls.get(&trait_id) {
                for &head in impls.buckets.keys().chain(impls.rows.keys()) {
                    touched.insert((trait_id, head));
                }
            }
        }
        for &(trait_id, head) in touched.iter() {
            if let Some(impls) = self.impls.get_mut(&trait_id) {
                impls.refresh(head, &mut rows);
            }
        }
        for &(trait_id, _) in touched.iter() {
            if self.impls.get(&trait_id).is_some_and(|impls| impls.rows.is_empty())
                && let Some(impls) = self.impls.swap_remove(&trait_id)
            {
                impls.drop_with(alloc);
            }
        }
        stats.delta_impls_applied = applied;
        stats.invalidated_goals = stats.invalidated_goals.saturating_add(invalid.len() as u64);
        Ok(LinearGuard::dismiss(invalid))
    }

    /// The support projection of the bilinear join for an impl-only update.
    /// The goal relation at the join is the pre-update relation: a matched
    /// goal's edges are removed immediately, as its digest is already in the
    /// output. This avoids visiting the same goal once per matching edge.
    fn invalidate_impl_join(
        &mut self,
        touched: &OrderSet<(TraitId, SelfHeadKey)>,
        blankets: &Set<TraitId>,
        headers: impl Iterator<Item = Def>,
    ) -> Set<u128> using alloc: Alloc<'_> {
        let mut invalid = LinearGuard::new(Set::<u128>::new(), move |v: Set<u128>| v.drop_with(alloc));
        for &trait_id in blankets.iter() {
            self.invalidate_readers(&mut invalid, |index| {
                index.trait_readers.get(&trait_id).and_then(|readers| readers.first()).map(|(&digest, _)| digest)
            });
        }
        for &(trait_id, head) in touched.iter() {
            if !blankets.contains(&trait_id) {
                let dep = Dependency::Bucket(trait_id, head);
                self.invalidate_readers(&mut invalid, |index| index.first_reader(dep));
            }
        }
        for header in headers {
            self.invalidate_readers(&mut invalid, |index| index.first_reader(Dependency::Header(header)));
        }
        LinearGuard::dismiss(invalid)
    }

    fn first_reader(&self, dep: Dependency) -> Option<u128> {
        self.readers.get(&dep).and_then(|readers| readers.first()).copied()
    }

    fn invalidate_readers(&mut self, result: &mut Set<u128>, first: impl Fn(&Self) -> Option<u128>)
    using alloc: Alloc<'_> {
        while let Some(digest) = first(self) {
            result.insert(digest);
            self.retract_goal(digest);
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for DbspImplIndex {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { impls, active_impls, readers, trait_readers, reads } = self;
        drop_values(impls, alloc);
        active_impls.drop_with(alloc);
        drop_values(readers, alloc);
        drop_values(trait_readers, alloc);
        drop_values(reads, alloc);
    }
}
