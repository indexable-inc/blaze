#![forbid(unsafe_code)]

//! Fixed-capacity Space-Saving observations and canonical top-K joins for PGO.

use crate::key::CallContextKey;

pub trait SketchKey: Copy + Ord {
    const EMPTY: Self;

    fn fingerprint(self) -> u32;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FnCallsiteKey {
    pub fn_key: [u8; 32],
    pub callsite_ctx: u64,
}

impl FnCallsiteKey {
    pub const fn new(fn_key: [u8; 32], callsite_ctx: u64) -> Self {
        Self { fn_key, callsite_ctx }
    }

    pub const fn body_only(fn_key: [u8; 32]) -> Self {
        Self::new(fn_key, 0)
    }
}

const FNV_OFFSET: u32 = 0x811c_9dc5;

fn mix_bytes(seed: u32, bytes: &[u8]) -> u32 {
    bytes.iter().fold(seed, |hash, &byte| (hash ^ u32::from(byte)).wrapping_mul(0x0100_0193))
}

impl SketchKey for FnCallsiteKey {
    const EMPTY: Self = Self::body_only([0; 32]);

    fn fingerprint(self) -> u32 {
        mix_bytes(self.fn_key.fingerprint(), &self.callsite_ctx.to_le_bytes())
    }
}

impl SketchKey for CallContextKey {
    const EMPTY: Self = Self {
        caller_body_digest: blaze_ids::ContentId([0; 32]),
        callee_body_digest: blaze_ids::ContentId([0; 32]),
        type_arg_shape_digest: blaze_ids::ContentId([0; 32]),
    };

    fn fingerprint(self) -> u32 {
        let hash = self.caller_body_digest.0.fingerprint();
        let hash = mix_bytes(hash, &self.callee_body_digest.0);
        mix_bytes(hash, &self.type_arg_shape_digest.0)
    }
}

impl SketchKey for [u8; 32] {
    const EMPTY: Self = [0; 32];

    fn fingerprint(self) -> u32 {
        mix_bytes(FNV_OFFSET, &self)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SketchEntry<K> {
    pub key: K,
    pub count: u64,
    pub overcount_error: u64,
}

impl<K> SketchEntry<K> {
    pub const fn lower_bound(&self) -> u64 {
        self.count.saturating_sub(self.overcount_error)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpaceSavingSketch<K: SketchKey, const CAP: usize> {
    keys: [K; CAP],
    counts: [u64; CAP],
    overcount_errors: [u64; CAP],
    key_fps: [u32; CAP],
    total_observations: u64,
    len: u16,
}

pub const FN_CALLSITE_SKETCH_CAP: usize = 64;
pub type FnCallsiteSketch = SpaceSavingSketch<FnCallsiteKey, FN_CALLSITE_SKETCH_CAP>;
pub const CONTEXT_SKETCH_CAP: usize = 32;
pub type ContextSketch = SpaceSavingSketch<CallContextKey, CONTEXT_SKETCH_CAP>;

const _: () = assert!(core::mem::size_of::<FnCallsiteSketch>() <= 4096);
const _: () = assert!(core::mem::size_of::<ContextSketch>() <= 4096);

// Each slot adds two u64 counts and a u32 fingerprint to a 40- or 96-byte key.
// The total and length occupy another 16 bytes including tail padding.
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<FnCallsiteSketch>() == 3856);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ContextSketch>() == 3728);

fn entry_is_better<K: Ord>(
    a_count: u64,
    a_err: u64,
    a_key: &K,
    b_count: u64,
    b_err: u64,
    b_key: &K,
) -> bool {
    (a_count, a_count.saturating_sub(a_err), core::cmp::Reverse(a_key))
        > (b_count, b_count.saturating_sub(b_err), core::cmp::Reverse(b_key))
}

impl<K: SketchKey, const CAP: usize> SpaceSavingSketch<K, CAP> {
    pub const fn new() -> Self {
        const { assert!(CAP > 0 && CAP <= bstd::int::Cast::<u16, usize>::widen(u16::MAX)) };
        Self {
            keys: [K::EMPTY; CAP],
            counts: [0; CAP],
            overcount_errors: [0; CAP],
            key_fps: [0; CAP],
            total_observations: 0,
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        usize::from(self.len)
    }

    pub fn total_observations(&self) -> u64 {
        self.total_observations
    }

    pub fn min_count(&self) -> u64 {
        if self.len() < CAP { 0 } else { self.counts.iter().copied().min().unwrap_or(0) }
    }

    pub fn get(&self, key: &K) -> Option<SketchEntry<K>> {
        self.find(key, key.fingerprint()).map(|i| self.entry(i))
    }

    pub fn iter(&self) -> impl Iterator<Item = SketchEntry<K>> + '_ {
        (0..self.len()).map(|i| self.entry(i))
    }

    fn entry(&self, i: usize) -> SketchEntry<K> {
        SketchEntry {
            key: self.keys[i],
            count: self.counts[i],
            overcount_error: self.overcount_errors[i],
        }
    }

    fn find(&self, key: &K, fp: u32) -> Option<usize> {
        (0..self.len()).find(|&i| self.key_fps[i] == fp && self.keys[i] == *key)
    }

    fn write_slot(&mut self, i: usize, key: K, fp: u32, count: u64, err: u64) {
        self.keys[i] = key;
        self.key_fps[i] = fp;
        self.counts[i] = count;
        self.overcount_errors[i] = err;
    }

    fn slot_is_better(&self, a: usize, b: usize) -> bool {
        entry_is_better(
            self.counts[a],
            self.overcount_errors[a],
            &self.keys[a],
            self.counts[b],
            self.overcount_errors[b],
            &self.keys[b],
        )
    }

    fn worst_slot(&self) -> usize {
        let mut worst = 0;
        for i in 1..self.len() {
            if self.slot_is_better(worst, i) {
                worst = i;
            }
        }
        worst
    }

    pub fn observe(&mut self, key: K, delta: u64) {
        if delta == 0 {
            return;
        }
        self.total_observations = self.total_observations.saturating_add(delta);
        let fp = key.fingerprint();
        if let Some(i) = self.find(&key, fp) {
            self.counts[i] = self.counts[i].saturating_add(delta);
        } else if self.len() < CAP {
            self.write_slot(self.len(), key, fp, delta, 0);
            self.len += 1;
        } else {
            let victim = self.worst_slot();
            let min_count = self.counts[victim];
            self.write_slot(victim, key, fp, min_count.saturating_add(delta), min_count);
        }
    }

    pub fn observe_one(&mut self, key: K) {
        self.observe(key, 1);
    }

    /// Join a retained estimate by rank. Observations from the local stream use `observe`.
    pub fn merge_entry(&mut self, key: K, count: u64, overcount_error: u64) {
        if count == 0 {
            return;
        }
        let err = overcount_error.min(count);
        self.total_observations = self.total_observations.max(count);
        let fp = key.fingerprint();
        let i = if let Some(existing) = self.find(&key, fp) {
            existing
        } else if self.len() < CAP {
            self.write_slot(self.len(), key, fp, count, err);
            self.len += 1;
            return;
        } else {
            self.worst_slot()
        };
        if entry_is_better(
            count,
            err,
            &key,
            self.counts[i],
            self.overcount_errors[i],
            &self.keys[i],
        ) {
            self.write_slot(i, key, fp, count, err);
        }
    }

    pub fn canonicalize(&mut self) {
        for i in 1..self.len() {
            let mut j = i;
            while j > 0 && self.slot_is_better(j, j - 1) {
                self.keys.swap(j, j - 1);
                self.counts.swap(j, j - 1);
                self.overcount_errors.swap(j, j - 1);
                self.key_fps.swap(j, j - 1);
                j -= 1;
            }
        }
        for i in self.len()..CAP {
            self.write_slot(i, K::EMPTY, 0, 0, 0);
        }
    }

    /// Keep the best entry per key and then the best CAP distinct keys. Any discarded
    /// entry already has CAP distinct keys ranked ahead of it, so it cannot affect a later join.
    pub fn merge(&mut self, other: &Self) {
        let mut out = Self::new();
        out.total_observations = self.total_observations.max(other.total_observations);
        for entry in self.iter().chain(other.iter()) {
            out.merge_entry(entry.key, entry.count, entry.overcount_error);
        }
        out.canonicalize();
        *self = out;
    }

    pub fn merge_all(sketches: &[Self]) -> Self {
        let mut acc = Self::new();
        for sketch in sketches {
            acc.merge(sketch);
        }
        acc
    }
}

impl<const CAP: usize> SpaceSavingSketch<CallContextKey, CAP> {
    pub fn write_bpg3_context_rows(&self, out: &mut [(CallContextKey, u64); CAP]) -> usize {
        let mut n = 0;
        for entry in self.iter().filter(|entry| entry.count > 0) {
            let mut i = n;
            while i > 0 && out[i - 1].0 > entry.key {
                out[i] = out[i - 1];
                i -= 1;
            }
            out[i] = (entry.key, entry.count);
            n += 1;
        }
        n
    }
}

impl<const CAP: usize> SpaceSavingSketch<FnCallsiteKey, CAP> {
    pub fn project_body_weights(&self, out: &mut [([u8; 32], u64); CAP]) -> usize {
        let mut n = 0;
        for entry in self.iter() {
            let key = entry.key.fn_key;
            match out[..n].binary_search_by_key(&key, |row| row.0) {
                Ok(i) => out[i].1 = out[i].1.saturating_add(entry.count),
                Err(i) => {
                    out.copy_within(i..n, i + 1);
                    out[i] = (key, entry.count);
                    n += 1;
                }
            }
        }
        n
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::{ContextSketch, FnCallsiteKey, FnCallsiteSketch, SketchKey, SpaceSavingSketch};
    use crate::key::CallContextKey;
    use blaze_ids::ContentId;
    use blaze_sim::{Broken, Config, Tape};
    use core::fmt;

    #[derive(Debug)]
    enum SketchBroken {
        Recall { rank: usize },
        Bounds { rank: usize, actual: u64, lower: u64, upper: u64 },
        ErrorBudget { rank: usize, error: u64, budget: u64 },
        JoinLaw(&'static str),
    }

    impl fmt::Display for SketchBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::Recall { rank } => write!(f, "heavy hitter at rank {rank} was dropped"),
                Self::Bounds { rank, actual, lower, upper } => {
                    write!(f, "rank {rank} has frequency {actual} outside {lower}..={upper}")
                }
                Self::ErrorBudget { rank, error, budget } => {
                    write!(f, "rank {rank} has overcount error {error} above {budget}")
                }
                Self::JoinLaw(law) => write!(f, "join violates {law}"),
            }
        }
    }

    blaze_sim::plants! {
        enum SketchPlant breaks SketchBroken {
            None,
            DropMinCountOnEviction => SketchBroken::Recall { .. } | SketchBroken::Bounds { .. },
            LeftBiasedTieMerge => SketchBroken::JoinLaw("commutativity"),
        }
    }

    pub(crate) fn context(rank: u8) -> CallContextKey {
        CallContextKey {
            caller_body_digest: ContentId([rank; 32]),
            callee_body_digest: ContentId([1; 32]),
            type_arg_shape_digest: ContentId([2; 32]),
        }
    }

    #[test]
    fn sketch_sizes_stay_under_4kib_l1_budget() {
        assert!(core::mem::size_of::<FnCallsiteSketch>() <= 4096);
        assert!(core::mem::size_of::<ContextSketch>() <= 4096);
    }

    fn check_frequencies<K: SketchKey, const CAP: usize>(
        sketch: &SpaceSavingSketch<K, CAP>,
        truth: &[u64],
        key: impl Fn(u8) -> K,
    ) -> Result<(), Broken<SketchBroken>> {
        let total: u64 = truth.iter().sum();
        assert_eq!(sketch.total_observations(), total);
        let budget = total / bstd::int::Cast::<usize, u64>::widen(CAP);
        assert!(sketch.min_count() <= budget);
        for (rank, &actual) in truth.iter().enumerate() {
            let index = u8::try_from(rank).map_err(|_| Broken::Harness("key rank exceeds u8".into()))?;
            if let Some(entry) = sketch.get(&key(index)) {
                let lower = entry.lower_bound();
                if !(lower..=entry.count).contains(&actual) {
                    return Err(Broken::Oracle(SketchBroken::Bounds {
                        rank,
                        actual,
                        lower,
                        upper: entry.count,
                    }));
                }
                if entry.overcount_error > budget {
                    return Err(Broken::Oracle(SketchBroken::ErrorBudget {
                        rank,
                        error: entry.overcount_error,
                        budget,
                    }));
                }
            } else if actual > budget {
                return Err(Broken::Oracle(SketchBroken::Recall { rank }));
            }
        }
        Ok(())
    }

    #[test]
    fn zipfian_heavy_hitter_dst_guarantees_full_recall_and_error_bounds() {
        const KEYS: usize = 96;
        blaze_sim::check(Config::cases(32), |tape| {
            // Mix integer inverse-CDF weights from the s=1 and s=2 Zipf distributions.
            let square_share = tape.below(101, "percent of inverse-square weight");
            let mut cdf = [0; KEYS];
            let mut mass = 0;
            for (i, end) in cdf.iter_mut().enumerate() {
                let rank = bstd::int::Cast::<usize, u64>::widen(i) + 1;
                mass += (100 - square_share) * 1024 / rank + square_share * 1024 / (rank * rank);
                *end = mass;
            }
            let mut truth = [0; KEYS];
            let mut tiny = SpaceSavingSketch::<[u8; 32], 8>::new();
            let mut bodies = FnCallsiteSketch::new();
            let mut contexts = ContextSketch::new();
            let body_key = |rank: u8| FnCallsiteKey::new([rank / 2; 32], u64::from(rank % 2));
            // Seed every rank so every case exceeds all three capacities. Then draw the skew.
            for rank in (0..KEYS).rev().chain((0..2048).map(|_| {
                let draw = tape.below(mass, "Zipfian inverse CDF");
                cdf.partition_point(|&end| end <= draw)
            })) {
                truth[rank] += 1;
                let rank = u8::try_from(rank).map_err(|_| Broken::Harness("key rank exceeds u8".into()))?;
                tiny.observe_one([rank; 32]);
                bodies.observe_one(body_key(rank));
                contexts.observe_one(context(rank));
            }
            check_frequencies(&tiny, &truth, |i| [i; 32])?;
            check_frequencies(&bodies, &truth, body_key)?;
            check_frequencies(&contexts, &truth, context)
        });
    }

    type TinySketch = SpaceSavingSketch<[u8; 32], 4>;

    fn draw_core(tape: &Tape, core: u8) -> TinySketch {
        let mut sketch = TinySketch::new();
        for rank in 4..=8 {
            sketch.observe([rank + core; 32], 1 + tape.below(5, "distinct warmup count"));
        }
        for _ in 0..12 {
            let Ok(offset) = u8::try_from(tape.below(8, "overlapping core key")) else {
                panic!("draw outside core key range");
            };
            let rank = 4 + offset;
            sketch.observe([rank; 32], 1 + tape.below(5, "observation weight"));
        }
        for rank in 0..2 {
            sketch.merge_entry([rank; 32], 100, u64::from(core % 2));
        }
        sketch
    }

    fn merge_with_plant(left: &mut TinySketch, right: &TinySketch, plant: SketchPlant) {
        if matches!(plant, SketchPlant::LeftBiasedTieMerge) {
            let mut filtered = TinySketch::new();
            filtered.total_observations = right.total_observations();
            for entry in right.iter() {
                if left.get(&entry.key).map_or(true, |old| old.count != entry.count) {
                    filtered.merge_entry(entry.key, entry.count, entry.overcount_error);
                }
            }
            left.merge(&filtered);
        } else {
            left.merge(right);
        }
    }

    fn require_join_law(ok: bool, law: &'static str) -> Result<(), Broken<SketchBroken>> {
        if ok { Ok(()) } else { Err(Broken::Oracle(SketchBroken::JoinLaw(law))) }
    }

    fn check_joins(tape: &Tape, plant: SketchPlant) -> Result<(), Broken<SketchBroken>> {
        let n = 4 + tape.index(3, "number of cores");
        let cores = [0, 1, 2, 3, 4, 5].map(|i| draw_core(tape, i));
        let [a, b, c, ..] = &cores;
        let mut ab = *a;
        merge_with_plant(&mut ab, b, plant);
        let mut ba = *b;
        merge_with_plant(&mut ba, a, plant);
        require_join_law(ab == ba, "commutativity")?;

        let mut abc = ab;
        abc.merge(c);
        let mut bc = *b;
        bc.merge(c);
        let mut a_bc = *a;
        a_bc.merge(&bc);
        require_join_law(abc == a_bc, "associativity")?;

        let mut canonical_a = *a;
        canonical_a.canonicalize();
        let mut idempotent = canonical_a;
        idempotent.merge(&canonical_a);
        require_join_law(idempotent == canonical_a, "idempotence")?;
        let mut identity = *a;
        identity.merge(&TinySketch::new());
        require_join_law(identity == canonical_a, "identity")?;

        let baseline = TinySketch::merge_all(&cores[..n]);
        let mut order = [0, 1, 2, 3, 4, 5];
        for i in (1..n).rev() {
            let j = tape.index(i + 1, "permutation swap");
            order.swap(i, j);
        }
        let mut permuted = TinySketch::new();
        for &i in &order[..n] {
            permuted.merge(&cores[i]);
        }
        require_join_law(baseline == permuted, "permutation")?;

        let mut tree: [TinySketch; 6] = core::array::from_fn(|i| cores[order[i]]);
        let mut live = n;
        while live > 1 {
            for i in 0..(live / 2) {
                let mut joined = tree[2 * i];
                joined.merge(&tree[2 * i + 1]);
                tree[i] = joined;
            }
            if live % 2 != 0 {
                tree[live / 2] = tree[live - 1];
            }
            live = live / 2 + live % 2;
        }
        require_join_law(baseline == tree[0], "tree reduction")
    }

    #[test]
    fn join_semilattice_dst_proves_commutativity_associativity_and_idempotence() {
        blaze_sim::check(Config::cases(96), |tape| check_joins(tape, SketchPlant::None));
    }

    fn observe_with_plant(
        sketch: &mut SpaceSavingSketch<[u8; 32], 2>,
        key: [u8; 32],
        plant: SketchPlant,
    ) {
        if matches!(plant, SketchPlant::DropMinCountOnEviction)
            && sketch.len() == 2
            && sketch.get(&key).is_none()
        {
            sketch.total_observations += 1;
            sketch.write_slot(sketch.worst_slot(), key, key.fingerprint(), 1, 0);
        } else {
            sketch.observe_one(key);
        }
    }

    fn check_eviction_control(tape: &Tape, plant: SketchPlant) -> Result<(), Broken<SketchBroken>> {
        let base = u8::try_from(tape.below(254, "first key"))
            .map_err(|_| Broken::Harness("first key exceeds u8".into()))?;
        let mut sketch = SpaceSavingSketch::<[u8; 32], 2>::new();
        for rank in [0, 1, 2, 1] {
            observe_with_plant(&mut sketch, [base + rank; 32], plant);
        }
        check_frequencies(&sketch, &[1, 2, 1], |rank| [base + rank; 32])
    }

    #[test]
    fn sketch_dst_catches_planted_bugs() {
        blaze_sim::controls(Config::cases(24), |tape, plant| {
            check_eviction_control(tape, plant)?;
            check_joins(tape, plant)
        });
    }
}
