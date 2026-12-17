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
use crate::guarded::{Guarded, guard};
use crate::prefilter::{self, Columns, Fingerprint, WIDTH};
use crate::term::{Def, FloatTy, Shape};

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
            Shape::Pat | Shape::Bool | Shape::Char | Shape::Str | Shape::Never
            | Shape::Tuple(_) | Shape::Record(..) | Shape::Union(_) | Shape::Ref(_)
            | Shape::OutRef | Shape::Ptr(_) | Shape::Array | Shape::Slice | Shape::Adt(_)
            | Shape::Foreign(_) | Shape::FnDef(_) | Shape::FnPtr(_) | Shape::Closure(_)
            | Shape::Coroutine(_) | Shape::Dynamic(_) | Shape::AnyInt | Shape::AnyFloat
            | Shape::Blanket => None,
        }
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
    WeightOutOfRange { value: i128, cause: core::num::TryFromIntError },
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
            let _previous: Option<_> = self.weights.insert(key, weight);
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
            ZWeight::try_from(sum).map_err(|cause| ZSetError::WeightOutOfRange { value: i128::from(sum), cause })?;
        }
        for entry in delta.entries() {
            let sum = i64::from(self.weight(&entry.key)) + sign * i64::from(entry.weight);
            let weight = ZWeight::try_from(sum)
                .map_err(|cause| ZSetError::WeightOutOfRange { value: i128::from(sum), cause })?;
            self.set_weight(entry.key, weight);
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
        // Narrow and validate in first-seen order, including after a key cancels
        // and reappears. Hash bucket order must never select the reported error.
        let mut wide = guard(OrderMap::<K, i128>::new(), alloc);
        for (key, weight) in entries {
            Self::add_wide(&mut wide.0, key, weight)?;
        }
        Self::narrow(&wide.0)
    }

    fn add_wide(wide: &mut OrderMap<K, i128>, key: K, weight: i128) -> Result<(), ZSetError>
    using alloc: Alloc<'_> {
        if let Some(slot) = wide.get_mut(&key) {
            *slot = slot.checked_add(weight).ok_or(ZSetError::WeightOverflow)?;
        } else {
            let _previous: Option<_> = wide.insert(key, weight);
        }
        Ok(())
    }

    fn narrow(wide: &OrderMap<K, i128>) -> Result<Self, ZSetError> using alloc: Alloc<'_> {
        let mut result = LinearGuard::new(Self::new(), move |v: Self| v.drop_with(alloc));
        for (&key, &weight) in wide.iter() {
            let narrow = ZWeight::try_from(weight).map_err(|cause| ZSetError::WeightOutOfRange { value: weight, cause })?;
            result.set_weight(key, narrow);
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
    // Index each impl under its exact head and optional numeric family. A goal
    // probes its own head and the blanket bucket once each. Work is proportional
    // to the input supports and matching pairs, including for disjoint traits.
    let mut wide = guard(OrderMap::<(ImplKey, GoalDepKey), i128>::new(), alloc);
    for (left, right) in [(impl_delta, goals), (impls, goal_delta), (impl_delta, goal_delta)] {
        if left.is_empty() || right.is_empty() {
            continue;
        }
        let mut first = guard(Map::<(TraitId, SelfHeadKey), usize>::new(), alloc);
        let mut links = guard(Vec::<(ZEntry<ImplKey>, Option<usize>)>::new(), alloc);
        for a in left.entries() {
            for head in a.key.head.query_heads() {
                let prev = first.0.insert((a.key.trait_id, head), links.0.len());
                links.0.push((a, prev));
            }
        }
        for b in right.entries() {
            let blanket = (b.key.head != SelfHeadKey::BLANKET).then_some(SelfHeadKey::BLANKET);
            for head in core::iter::once(b.key.head).chain(blanket) {
                let mut link = first.0.get(&(b.key.trait_id, head)).copied();
                while let Some(i) = link {
                    let &(a, prev) = links.0.as_slice().get(i).ok_or(ZSetError::DeltaCountOverflow)?;
                    // Each pair occurs at most once per product, so three i32
                    // products fit even when the final weight needs cancellation.
                    ZSet::add_wide(&mut wide.0, (a.key, b.key), i128::from(a.weight) * i128::from(b.weight))?;
                    link = prev;
                }
            }
        }
    }
    ZSet::narrow(&wide.0)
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
        // Keep the complete support for retractions. Ask reports Limit::Table
        // for oversized views before filtering, so never truncate their length.
        self.stride = u32::try_from(rows.len()).map_or(0, prefilter::stride_for);
        self.columns.clear();
        self.columns.resize(WIDTH * crate::index(self.stride), 0);
        prefilter::write_columns(rows.iter().map(|row| &row.fingerprint), self.stride, self.columns.as_mut_slice());
        self.digest =
            prefilter::bucket_digest(rows.iter().map(|row| (row.impl_def, row.header_digest, &row.fingerprint)));
    }

    fn view(&self) -> ImplSet<'_> {
        ImplSet {
            impls: self.impls.as_slice(),
            columns: if self.stride == 0 {
                Columns::EMPTY
            } else {
                Columns {
                    bytes: self.columns.as_slice(),
                    stride: self.stride,
                    len: u32::try_from(self.impls.len()).unwrap_or(u32::MAX),
                }
            },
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
struct TraitImpls<'storage> {
    rows: OrderMap<SelfHeadKey, Guarded<'storage, ZSet<ImplRow>>>,
    // Exactly the occupied integer heads, including arbitrary bit widths.
    int_heads: OrderSet<SelfHeadKey>,
    // Every materialized head shares this suffix. Sort it once per support
    // change and only copy it when the borrowed contiguous view needs rebuilding.
    blankets: Vec<ImplRow>,
    buckets: OrderMap<SelfHeadKey, Guarded<'storage, Bucket>>,
}

impl<'storage> TraitImpls<'storage> {
    const fn new() -> Self {
        Self {
            rows: OrderMap::new(),
            int_heads: OrderSet::new(),
            blankets: Vec::new(),
            buckets: OrderMap::new(),
        }
    }

    fn set_weight(&mut self, head: SelfHeadKey, row: ImplRow, weight: ZWeight) using alloc: Alloc<'storage> {
        let (was_empty, empty) = update_bucket(&mut self.rows, head, ZSet::new, |entries| {
            let was_empty = entries.is_empty();
            entries.set_weight(row, weight);
            (was_empty, entries.is_empty())
        });
        if empty {
            let _ = self.rows.swap_remove(&head);
        }
        if empty != was_empty && head.numeric_family() == Some(SelfHeadKey(Shape::AnyInt)) {
            if empty {
                let _ = self.int_heads.swap_remove(&head);
            } else {
                let _inserted: bool = self.int_heads.insert(head);
            }
        }
    }

    fn append(&self, head: SelfHeadKey, rows: &mut Vec<ImplRow>) using alloc: Alloc<'_> {
        if let Some(bucket) = self.rows.get(&head) {
            rows.extend_from_iter(bucket.0.entries().map(|entry| entry.key));
        }
    }

    fn refresh_blankets(&mut self) using alloc: Alloc<'storage> {
        self.blankets.clear();
        if let Some(bucket) = self.rows.get(&SelfHeadKey::BLANKET) {
            self.blankets.extend_from_iter(bucket.0.entries().map(|entry| entry.key));
            self.blankets.sort_unstable_by_key(|row| row.impl_def);
        }
        if self.blankets.is_empty() {
            let _ = self.buckets.swap_remove(&SelfHeadKey::BLANKET);
        } else {
            let rows = self.blankets.as_slice();
            update_bucket(&mut self.buckets, SelfHeadKey::BLANKET, Bucket::new, |bucket| {
                bucket.write(rows);
            });
        }
    }

    fn refresh(&mut self, head: SelfHeadKey, rows: &mut Vec<ImplRow>) using alloc: Alloc<'storage> {
        const FLOATS: [FloatTy; 4] = [FloatTy::F16, FloatTy::F32, FloatTy::F64, FloatTy::F128];
        rows.clear();
        match head.0 {
            Shape::AnyInt => {
                for &integer in self.int_heads.iter() {
                    self.append(integer, rows);
                }
            }
            Shape::AnyFloat => {
                for shape in FLOATS.into_iter().map(Shape::Float) {
                    self.append(SelfHeadKey(shape), rows);
                }
            }
            Shape::Pat | Shape::Bool | Shape::Char | Shape::Str | Shape::Never
            | Shape::Tuple(_) | Shape::Record(..) | Shape::Union(_) | Shape::Ref(_)
            | Shape::OutRef | Shape::Ptr(_) | Shape::Array | Shape::Slice | Shape::Adt(_)
            | Shape::Foreign(_) | Shape::FnDef(_) | Shape::FnPtr(_) | Shape::Closure(_)
            | Shape::Coroutine(_) | Shape::Dynamic(_) | Shape::Int(_) | Shape::Uint(_)
            | Shape::Float(_) => self.append(head, rows),
            Shape::Blanket => return, // Already rebuilt before any head consumes its suffix.
        }
        if rows.is_empty() {
            let _ = self.buckets.swap_remove(&head);
            // A query without its own matching heads shares the blanket view.
            return;
        }
        rows.sort_unstable_by_key(|row| row.impl_def);
        rows.extend_from_slice(self.blankets.as_slice());
        update_bucket(&mut self.buckets, head, Bucket::new, |bucket| bucket.write(rows.as_slice()));
    }
}

impl<'a> DropWith<Alloc<'a>> for TraitImpls<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { rows, int_heads, blankets, buckets } = self;
        blankets.drop_with(alloc);
        rows.drop_with(alloc);
        int_heads.drop_with(alloc);
        buckets.drop_with(alloc);
    }
}

// OrderMap has no entry API. Populate a missing bucket before publishing it.
pub(crate) fn update_bucket<'storage, K: Eq + Hash, #[blaze::linear] V: for<'a> DropWith<Alloc<'a>>, R>(
    map: &mut OrderMap<K, Guarded<'storage, V>>,
    key: K,
    make: impl FnOnce() -> V,
    update: impl FnOnce(&mut V) -> R,
) -> R using alloc: Alloc<'storage> {
    if let Some(bucket) = map.get_mut(&key) {
        return update(&mut bucket.0);
    }
    let mut bucket = guard(make(), alloc);
    let result = update(&mut bucket.0);
    drop(map.insert(key, bucket));
    result
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Dependency {
    Bucket(TraitId, SelfHeadKey),
    Header(Def),
}

/// Integrated impl rows, materialized query buckets and reverse cached-goal
/// reads. Mutating operations use the same storage allocator for the index's
/// lifetime, and each guarded map value retains it for cleanup.
#[blaze::linear]
pub struct DbspImplIndex<'storage> {
    impls: OrderMap<TraitId, Guarded<'storage, TraitImpls<'storage>>>,
    active_impls: Set<Def>,
    readers: OrderMap<Dependency, Guarded<'storage, OrderSet<u128>>>,
    trait_readers: OrderMap<TraitId, Guarded<'storage, OrderMap<u128, usize>>>,
    reads: OrderMap<u128, Guarded<'storage, OrderSet<Dependency>>>,
}

impl<'storage> DbspImplIndex<'storage> {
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
        if let Some(impls) = self.impls.get(&trait_id) {
            let buckets = &impls.0.buckets;
            if let Some(bucket) = buckets.get(&SelfHeadKey(shape)).or_else(|| buckets.get(&SelfHeadKey::BLANKET)) {
                return bucket.0.view();
            }
        }
        // Empty query results share a digest even if another head of this trait
        // has rows. Inserting that first unrelated row cannot spoil a replay.
        ImplSet { impls: &[], columns: Columns::EMPTY, digest: 0 }
    }

    pub(crate) fn has_trait_rows(&self, trait_id: TraitId) -> bool {
        self.impls.contains_key(&trait_id)
    }

    pub fn impl_weight(&self, trait_id: TraitId, head: SelfHeadKey, row: &ImplRow) -> ZWeight {
        self.impls.get(&trait_id).and_then(|i| i.0.rows.get(&head)).map_or(0, |rows| rows.0.weight(row))
    }

    pub fn record_goal(&mut self, digest: u128, reads: &[Read]) using alloc: Alloc<'storage> {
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
                Question::TraitDef(_) | Question::Adt(_) | Question::FnSig(_)
                | Question::Assoc(_) | Question::Opaque(_) | Question::Lang(_)
                | Question::IsLocal(_) | Question::ConstHolds(..) | Question::OpaqueHidden(_)
                | Question::AdtAlwaysSized(_) => {}
            }
        }
    }

    fn record_read(&mut self, digest: u128, dep: Dependency) using alloc: Alloc<'storage> {
        if update_bucket(&mut self.reads, digest, OrderSet::new, |deps| deps.insert(dep)) {
            self.apply_read_delta(digest, dep, 1);
        }
    }

    pub fn retract_goal(&mut self, digest: u128) using alloc: Alloc<'storage> {
        if let Some(deps) = self.reads.swap_remove(&digest) {
            for &dep in deps.0.iter() {
                self.apply_read_delta(digest, dep, -1);
            }
        }
    }

    fn apply_read_delta(&mut self, digest: u128, dep: Dependency, weight: ZWeight) using alloc: Alloc<'storage> {
        if weight > 0 {
            update_bucket(&mut self.readers, dep, OrderSet::new, |readers| readers.insert(digest));
        } else if let Some(readers) = self.readers.get_mut(&dep) {
            readers.0.swap_remove(&digest);
            if readers.0.is_empty() {
                let _ = self.readers.swap_remove(&dep);
            }
        }
        if let Dependency::Bucket(trait_id, head) = dep {
            let change = GoalDepChange { trait_id, head, goal_digest: digest, weight }.entry();
            self.apply_trait_read_delta(change);
        }
    }

    fn apply_trait_read_delta(&mut self, change: ZEntry<GoalDepKey>) using alloc: Alloc<'storage> {
        let key = change.key;
        if change.weight > 0 {
            update_bucket(&mut self.trait_readers, key.trait_id, OrderMap::new, |readers| {
                let count = readers.get(&key.goal_digest).copied().unwrap_or(0);
                let _previous: Option<_> = readers.insert(key.goal_digest, count + 1);
            });
        } else if let Some(readers) = self.trait_readers.get_mut(&key.trait_id) {
            if let Some(count) = readers.0.get_mut(&key.goal_digest) {
                *count -= 1;
                if *count == 0 {
                    let _ = readers.0.swap_remove(&key.goal_digest);
                }
            }
            if readers.0.is_empty() {
                let _ = self.trait_readers.swap_remove(&key.trait_id);
            }
        }
    }

    pub fn apply_impl_delta(&mut self, delta: &[ImplChange], stats: &mut DbspSolveStats) -> Result<Set<u128>, ZSetError>
    using alloc: Alloc<'storage> {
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
    ) -> Result<Set<u128>, ZSetError> using alloc: Alloc<'storage> {
        let edits = delta
            .iter()
            .copied()
            .filter(|change| plant != DbspPlant::ForgetNegativeRetraction || change.weight >= 0);
        let batch = ZSet::consolidate(edits.map(ImplChange::entry))?;
        let batch = LinearGuard::new(batch, move |v: ZSet<ImplKey>| v.drop_with(alloc));
        let applied = stats.delta_impls_applied.checked_add(crate::len64(batch.len())).ok_or(ZSetError::DeltaCountOverflow)?;
        let mut retired = LinearGuard::new(OrderSet::<Def>::new(), move |v: OrderSet<Def>| v.drop_with(alloc));
        let mut added = LinearGuard::new(OrderSet::<Def>::new(), move |v: OrderSet<Def>| v.drop_with(alloc));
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
            let _removed: bool = self.active_impls.remove(&impl_def);
        }
        for &impl_def in added.iter() {
            self.active_impls.insert(impl_def);
        }
        let mut touched = LinearGuard::new(
            OrderSet::<(TraitId, SelfHeadKey)>::new(),
            move |v: OrderSet<(TraitId, SelfHeadKey)>| v.drop_with(alloc),
        );
        let mut blankets = LinearGuard::new(OrderSet::<TraitId>::new(), move |v: OrderSet<TraitId>| v.drop_with(alloc));
        for ZEntry { key, weight } in batch.entries() {
            let old = self.impl_weight(key.trait_id, key.head, &key.row);
            let next = old + weight;
            update_bucket(&mut self.impls, key.trait_id, TraitImpls::new, |rows| {
                rows.set_weight(key.head, key.row, next);
            });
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
            if let Some(impls) = self.impls.get_mut(&trait_id) {
                impls.0.refresh_blankets();
                // New and removed raw heads already occur in touched.
                for &head in impls.0.buckets.keys() {
                    touched.insert((trait_id, head));
                }
            }
        }
        for &(trait_id, head) in touched.iter() {
            if let Some(impls) = self.impls.get_mut(&trait_id) {
                impls.0.refresh(head, &mut rows);
            }
        }
        for &(trait_id, _) in touched.iter() {
            if self.impls.get(&trait_id).is_some_and(|impls| impls.0.rows.is_empty()) {
                let _ = self.impls.swap_remove(&trait_id);
            }
        }
        stats.delta_impls_applied = applied;
        stats.invalidated_goals = stats.invalidated_goals.saturating_add(crate::len64(invalid.len()));
        Ok(LinearGuard::dismiss(invalid))
    }

    /// The support projection of the bilinear join for an impl-only update.
    /// The goal relation at the join is the pre-update relation: a matched
    /// goal's edges are removed immediately, as its digest is already in the
    /// output. This avoids visiting the same goal once per matching edge.
    fn invalidate_impl_join(
        &mut self,
        touched: &OrderSet<(TraitId, SelfHeadKey)>,
        blankets: &OrderSet<TraitId>,
        headers: impl Iterator<Item = Def>,
    ) -> Set<u128> using alloc: Alloc<'storage> {
        let mut invalid = LinearGuard::new(Set::<u128>::new(), move |v: Set<u128>| v.drop_with(alloc));
        for &trait_id in blankets.iter() {
            self.invalidate_readers(&mut invalid, |index| {
                index.trait_readers.get(&trait_id).and_then(|readers| readers.0.first()).map(|(&digest, _)| digest)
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
        self.readers.get(&dep).and_then(|readers| readers.0.first()).copied()
    }

    fn invalidate_readers(&mut self, result: &mut Set<u128>, first: impl Fn(&Self) -> Option<u128>)
    using alloc: Alloc<'storage> {
        while let Some(digest) = first(self) {
            result.insert(digest);
            self.retract_goal(digest);
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for DbspImplIndex<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { impls, active_impls, readers, trait_readers, reads } = self;
        impls.drop_with(alloc);
        active_impls.drop_with(alloc);
        readers.drop_with(alloc);
        trait_readers.drop_with(alloc);
        reads.drop_with(alloc);
    }
}

#[cfg(test)]
#[test]
fn any_int_tracks_arbitrary_width_insertions_and_retractions() -> Result<(), ZSetError> {
    use crate::term::{IntTy, UintTy};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut index = guard(DbspImplIndex::new(), alloc);
        let mut stats = DbspSolveStats::default();
        let trait_id = Def(1);
        let change = |impl_def, shape| ImplChange {
            trait_id,
            head: SelfHeadKey(shape),
            row: ImplRow {
                impl_def,
                shape,
                polarity: ImplPolarity::Positive,
                header_digest: 0,
                fingerprint: [0; WIDTH],
            },
            weight: 1,
        };
        let Some(signed_width) = IntTy::bits(1) else { panic!("expected a valid i1 width") };
        let Some(unsigned_width) = UintTy::bits(127) else { panic!("expected a valid u127 width") };
        let signed = change(Def(2), Shape::Int(signed_width));
        let unsigned = change(Def(3), Shape::Uint(unsigned_width));
        let blanket = change(Def(4), Shape::Blanket);
        let other = change(Def(1), Shape::Blanket);
        for (edits, expected) in [
            (&[unsigned, signed, blanket, other][..], &[Def(2), Def(3), Def(1), Def(4)][..]),
            (&[ImplChange { weight: -1, ..other }][..], &[Def(2), Def(3), Def(4)][..]),
            (&[ImplChange { weight: -1, ..signed }][..], &[Def(3), Def(4)][..]),
            (&[ImplChange { weight: -1, ..unsigned }][..], &[Def(4)][..]),
            (&[ImplChange { weight: -1, ..blanket }][..], &[][..]),
        ] {
            let before = index.0.bucket_impls(trait_id, Shape::AnyInt).digest;
            index.0.record_goal(42, &[Read { question: Question::Impls(trait_id, Shape::AnyInt), digest: before }]);
            let invalid = guard(index.0.apply_impl_delta(edits, &mut stats)?, alloc);
            assert!(invalid.0.contains(&42u128));
            let after = index.0.bucket_impls(trait_id, Shape::AnyInt);
            assert_eq!(after.impls, expected);
            assert_ne!(before, after.digest);
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn sparse_join_counts_blankets_once_and_cancels_wide_products() -> Result<(), ZSetError> {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut old = guard(ZSet::new(), alloc);
        let mut delta = guard(ZSet::new(), alloc);
        let mut goals = guard(ZSet::new(), alloc);
        let mut changes = guard(ZSet::new(), alloc);
        let head = SelfHeadKey::BLANKET;
        for n in 0..128u128 {
            let trait_id = Def(n);
            let key = ImplKey {
                trait_id,
                head,
                row: ImplRow {
                    impl_def: Def(n + 128),
                    shape: Shape::Blanket,
                    polarity: ImplPolarity::Positive,
                    header_digest: 0,
                    fingerprint: [0; WIDTH],
                },
            };
            let goal = GoalDepKey { trait_id, head, goal_digest: n };
            old.0.add_weight(key, i32::MAX)?;
            delta.0.add_weight(key, 1 - i32::MAX)?;
            goals.0.add_weight(goal, 1)?;
            changes.0.add_weight(goal, i32::MAX - 2)?;
        }
        let out = guard(bilinear_join(&old.0, &goals.0, &delta.0, &changes.0)?, alloc);
        assert_eq!(out.0.len(), 128);
        for (i, entry) in (0u128..).zip(out.0.entries()) {
            let (a, b) = entry.key;
            assert_eq!(b.goal_digest, i);
            assert_eq!(a.trait_id, b.trait_id);
            assert_eq!(entry.weight, -1);
        }
    }
    Ok(())
}
