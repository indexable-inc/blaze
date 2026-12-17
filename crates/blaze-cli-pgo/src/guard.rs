#![forbid(unsafe_code)]

//! Fixed-capacity advice admission with a seeded Randomized Marking safeguard.

use crate::key::CallContextKey;
use crate::sketch::{ContextSketch, FnCallsiteSketch, SketchKey};
use bstd::int::Cast;

pub const RATIO_SCALE: u64 = 1000;
pub const DEFAULT_GUARD_LAMBDA_MILLI: u64 = 500;
const EMPTY_SLOT: u16 = u16::MAX;

const fn harmonic_nano(k: usize) -> u64 {
    let mut sum = 0;
    let mut i = 1;
    while i <= k && i <= 1_000_000_000 {
        sum += 1 + 999_999_999u64 / Cast::<usize, u64>::widen(i);
        i += 1;
    }
    sum
}

#[cfg(test)]
const fn harmonic_milli(k: usize) -> u64 {
    let nano = harmonic_nano(k);
    nano / 1_000_000 + if nano % 1_000_000 != 0 { 1 } else { 0 }
}

/// Returns the configured `(1 + λ) × 2H_k` comparison target in milli-units,
/// rounding each harmonic term to nanounits and the final scaled result upward.
///
/// Randomized Marking has expected misses at most `2H_k × OPT + O(k)` on a
/// request sequence independent of its random draws. That theorem applies to
/// the Marking shadow. Switching on decayed windows is a heuristic.
pub const fn guard_competitive_ratio_bound_milli(k: usize, lambda_milli: u64) -> u64 {
    let scale = Cast::<u64, u128>::widen(RATIO_SCALE);
    let numerator = 2 * Cast::<u64, u128>::widen(harmonic_nano(k)) * (scale + Cast::<u64, u128>::widen(lambda_milli));
    let denominator = 1_000_000 * scale;
    let scaled = numerator / denominator + if numerator % denominator != 0 { 1 } else { 0 };
    Cast::<u128, u64>::saturate(scaled)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardMode {
    Advice,
    Robust,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardDecision {
    Hit,
    Admit,
    Bypass,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GuardStats {
    pub guard_advice_followed: u64,
    pub guard_robust_overrides: u64,
    /// Milli-units (`RATIO_SCALE` represents 1×).
    pub guard_competitive_ratio_bound: u64,
}

pub trait GuardPolicy<K: Copy + Eq> {
    fn access(&mut self, key: K, predicted_heat: u64) -> GuardDecision;
    fn should_admit_hot(&mut self, key: K, predicted_heat: u64, min_threshold: u64) -> bool;
    fn mode(&self) -> GuardMode;
    fn stats(&self) -> GuardStats;
}

struct Slots<K, const CAP: usize, const BUCKETS: usize> {
    keys: [K; CAP],
    buckets: [u16; BUCKETS],
    len: usize,
}

impl<K: SketchKey, const CAP: usize, const BUCKETS: usize> Slots<K, CAP, BUCKETS> {
    fn new() -> Self {
        const {
            assert!(CAP > 0 && CAP < Cast::<u16, usize>::widen(u16::MAX));
            assert!(BUCKETS.is_power_of_two() && BUCKETS >= CAP * 2);
        }
        Self { keys: [K::EMPTY; CAP], buckets: [EMPTY_SLOT; BUCKETS], len: 0 }
    }

    fn bucket(key: &K) -> usize {
        bstd::int::idx(key.fingerprint()) & (BUCKETS - 1)
    }

    /// Locates a resident key or its first empty probe bucket.
    fn probe(&self, key: &K) -> usize {
        let mut bucket = Self::bucket(key);
        loop {
            let slot = self.buckets[bucket];
            if slot == EMPTY_SLOT || self.keys[usize::from(slot)] == *key {
                return bucket;
            }
            bucket = (bucket + 1) & (BUCKETS - 1);
        }
    }

    fn find(&self, key: &K) -> Option<usize> {
        let slot = self.buckets[self.probe(key)];
        (slot != EMPTY_SLOT).then_some(usize::from(slot))
    }

    fn write(&mut self, slot: usize, key: K) {
        if slot == self.len {
            self.len += 1;
        } else {
            let previous = self.keys[slot];
            let mask = BUCKETS - 1;
            let mut hole = self.probe(&previous);
            let mut scan = (hole + 1) & mask;
            while self.buckets[scan] != EMPTY_SLOT {
                let occupant = self.buckets[scan];
                let home = Self::bucket(&self.keys[usize::from(occupant)]);
                if (hole.wrapping_sub(home) & mask) < (scan.wrapping_sub(home) & mask) {
                    self.buckets[hole] = occupant;
                    hole = scan;
                }
                scan = (scan + 1) & mask;
            }
            self.buckets[hole] = EMPTY_SLOT;
        }
        let bucket = self.probe(&key);
        self.keys[slot] = key;
        self.buckets[bucket] = Cast::<usize, u16>::truncate(slot);
    }
}

struct Marks<const CAP: usize> {
    unmarked_slots: [u16; CAP],
    // Inverse of the live prefix, or EMPTY_SLOT for a marked slot.
    unmarked_pos: [u16; CAP],
    unmarked_len: u16,
    rng_state: u64,
}

impl<const CAP: usize> Marks<CAP> {
    fn new(seed: u64) -> Self {
        Self {
            unmarked_slots: [0; CAP],
            unmarked_pos: [EMPTY_SLOT; CAP],
            unmarked_len: 0,
            rng_state: seed,
        }
    }

    fn mark(&mut self, slot: usize) {
        let pos = self.unmarked_pos[slot];
        if pos != EMPTY_SLOT {
            self.unmarked_len -= 1;
            let last = self.unmarked_slots[usize::from(self.unmarked_len)];
            self.unmarked_slots[usize::from(pos)] = last;
            self.unmarked_pos[usize::from(last)] = pos;
            // Clear after updating the inverse in case last == slot.
            self.unmarked_pos[slot] = EMPTY_SLOT;
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.rng_state = self.rng_state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut bits = self.rng_state;
        bits = (bits ^ (bits >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        bits = (bits ^ (bits >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        bits ^ (bits >> 31)
    }

    fn victim(&mut self) -> usize {
        if self.unmarked_len == 0 {
            for i in 0..CAP {
                self.unmarked_slots[i] = Cast::<usize, u16>::truncate(i);
                self.unmarked_pos[i] = Cast::<usize, u16>::truncate(i);
            }
            self.unmarked_len = Cast::<usize, u16>::truncate(CAP);
        }
        let len = u64::from(self.unmarked_len);
        // Reject the incomplete remainder so every unmarked slot has equal weight.
        let cutoff = len.wrapping_neg() % len;
        loop {
            let bits = self.next_u64();
            if bits >= cutoff {
                return usize::from(self.unmarked_slots[Cast::<u64, usize>::truncate(bits % len)]);
            }
        }
    }
}

struct MarkerCache<K, const CAP: usize, const BUCKETS: usize> {
    slots: Slots<K, CAP, BUCKETS>,
    marks: Marks<CAP>,
}

impl<K: SketchKey, const CAP: usize, const BUCKETS: usize> MarkerCache<K, CAP, BUCKETS> {
    fn new(seed: u64) -> Self {
        Self { slots: Slots::new(), marks: Marks::new(seed) }
    }

    fn access(&mut self, key: K) -> bool {
        if let Some(slot) = self.slots.find(&key) {
            self.marks.mark(slot);
            return false;
        }
        let slot = if self.slots.len == CAP { self.marks.victim() } else { self.slots.len };
        self.slots.write(slot, key);
        self.marks.mark(slot);
        true
    }
}

/// Indexed min-heap with a stable slot tie-break. Point updates cost O(log k).
struct HeatOrder<const CAP: usize> {
    heats: [u64; CAP],
    heap: [u16; CAP],
    positions: [u16; CAP],
}

impl<const CAP: usize> HeatOrder<CAP> {
    fn new() -> Self {
        Self { heats: [0; CAP], heap: [0; CAP], positions: [0; CAP] }
    }

    fn victim(&self) -> usize {
        usize::from(self.heap[0])
    }

    fn rank(&self, pos: usize) -> (u64, u16) {
        let slot = self.heap[pos];
        (self.heats[usize::from(slot)], slot)
    }

    fn swap(&mut self, a: usize, b: usize) {
        self.heap.swap(a, b);
        self.positions[usize::from(self.heap[a])] = Cast::<usize, u16>::truncate(a);
        self.positions[usize::from(self.heap[b])] = Cast::<usize, u16>::truncate(b);
    }

    fn update(&mut self, slot: usize, heat: u64, old_len: usize, len: usize) {
        let mut pos = usize::from(self.positions[slot]);
        if slot == old_len {
            pos = slot;
            self.heap[pos] = Cast::<usize, u16>::truncate(slot);
            self.positions[slot] = Cast::<usize, u16>::truncate(pos);
        } else if self.heats[slot] == heat {
            return;
        }
        self.heats[slot] = heat;
        while pos > 0 {
            let parent = (pos - 1) / 2;
            if self.rank(parent) <= self.rank(pos) {
                break;
            }
            self.swap(parent, pos);
            pos = parent;
        }
        while 2 * pos + 1 < len {
            let left = 2 * pos + 1;
            let right = left + 1;
            let child =
                if right < len && self.rank(right) < self.rank(left) { right } else { left };
            if self.rank(pos) <= self.rank(child) {
                break;
            }
            self.swap(pos, child);
            pos = child;
        }
    }
}

struct AdviceCache<K, const CAP: usize, const BUCKETS: usize> {
    slots: Slots<K, CAP, BUCKETS>,
    heat: HeatOrder<CAP>,
}

impl<K: SketchKey, const CAP: usize, const BUCKETS: usize> AdviceCache<K, CAP, BUCKETS> {
    fn new() -> Self {
        Self { slots: Slots::new(), heat: HeatOrder::new() }
    }

    fn access(&mut self, key: K, heat: u64) -> bool {
        let old_len = self.slots.len;
        if let Some(slot) = self.slots.find(&key) {
            self.heat.update(slot, heat, old_len, old_len);
            return false;
        }
        let slot = if old_len == CAP { self.heat.victim() } else { old_len };
        self.slots.write(slot, key);
        self.heat.update(slot, heat, old_len, self.slots.len);
        true
    }
}

pub struct GuardCache<K: SketchKey, const CAP: usize, const BUCKETS: usize> {
    active: AdviceCache<K, CAP, BUCKETS>,
    active_marks: Marks<CAP>,
    shadow_robust: MarkerCache<K, CAP, BUCKETS>,
    shadow_advice: AdviceCache<K, CAP, BUCKETS>,
    actual_misses: u64,
    robust_misses: u64,
    advice_misses: u64,
    window_accesses: usize,
    cooldown_accesses: usize,
    lambda_milli: u64,
    mode: GuardMode,
    stats: GuardStats,
}

impl<K: SketchKey, const CAP: usize, const BUCKETS: usize> GuardCache<K, CAP, BUCKETS> {
    pub fn new(seed: u64, lambda_milli: u64) -> Self {
        Self {
            active: AdviceCache::new(),
            active_marks: Marks::new(seed ^ 0xa62b_70de_d03a_424b),
            shadow_robust: MarkerCache::new(seed),
            shadow_advice: AdviceCache::new(),
            actual_misses: 0,
            robust_misses: 0,
            advice_misses: 0,
            window_accesses: 0,
            cooldown_accesses: 0,
            lambda_milli,
            mode: GuardMode::Advice,
            stats: GuardStats {
                guard_competitive_ratio_bound: guard_competitive_ratio_bound_milli(
                    CAP,
                    lambda_milli,
                ),
                ..GuardStats::default()
            },
        }
    }

    fn advance(&mut self, actual: bool, robust: bool, advice: bool) {
        self.actual_misses += u64::from(actual);
        self.robust_misses += u64::from(robust);
        self.advice_misses += u64::from(advice);
        self.cooldown_accesses = self.cooldown_accesses.saturating_sub(1);
        let grace = (Cast::<usize, u64>::widen(CAP) / 2).max(2);
        let robust = u128::from(self.robust_misses);
        let limit = robust + robust * u128::from(self.lambda_milli) / u128::from(RATIO_SCALE);
        match self.mode {
            GuardMode::Advice
                if self.cooldown_accesses == 0
                    && u128::from(self.actual_misses) > limit + u128::from(grace) =>
            {
                self.mode = GuardMode::Robust;
                self.cooldown_accesses = CAP;
            }
            GuardMode::Robust
                if self.cooldown_accesses == 0
                    && self.advice_misses + grace < self.actual_misses =>
            {
                self.mode = GuardMode::Advice;
                self.cooldown_accesses = CAP;
            }
            GuardMode::Advice | GuardMode::Robust => {}
        }
        self.window_accesses += 1;
        if self.window_accesses == 4 * CAP {
            self.window_accesses = 0;
            self.actual_misses >>= 1;
            self.robust_misses >>= 1;
            self.advice_misses >>= 1;
        }
    }

    pub fn admission(
        &mut self,
        key: K,
        predicted_heat: u64,
        min_threshold: u64,
    ) -> GuardDecision {
        if self.mode() == GuardMode::Advice && predicted_heat < min_threshold {
            self.stats.guard_advice_followed = self.stats.guard_advice_followed.saturating_add(1);
            return GuardDecision::Bypass;
        }
        self.access(key, predicted_heat)
    }
}

impl<K: SketchKey, const CAP: usize, const BUCKETS: usize> GuardPolicy<K>
    for GuardCache<K, CAP, BUCKETS>
{
    fn access(&mut self, key: K, predicted_heat: u64) -> GuardDecision {
        let mode = self.mode();
        let count = match mode {
            GuardMode::Advice => &mut self.stats.guard_advice_followed,
            GuardMode::Robust => &mut self.stats.guard_robust_overrides,
        };
        *count = count.saturating_add(1);
        let robust = self.shadow_robust.access(key);
        let advice = self.shadow_advice.access(key, predicted_heat);
        let old_len = self.active.slots.len;
        let hit = self.active.slots.find(&key);
        let slot = hit.unwrap_or_else(|| {
            if old_len < CAP {
                old_len
            } else {
                match mode {
                    GuardMode::Advice => self.active.heat.victim(),
                    GuardMode::Robust => self.active_marks.victim(),
                }
            }
        });
        let decision = if hit.is_some() {
            GuardDecision::Hit
        } else {
            self.active.slots.write(slot, key);
            GuardDecision::Admit
        };
        self.active_marks.mark(slot);
        self.active.heat.update(slot, predicted_heat, old_len, self.active.slots.len);
        self.advance(hit.is_none(), robust, advice);
        decision
    }

    fn should_admit_hot(&mut self, key: K, predicted_heat: u64, min_threshold: u64) -> bool {
        matches!(
            self.admission(key, predicted_heat, min_threshold),
            GuardDecision::Hit | GuardDecision::Admit
        )
    }

    fn mode(&self) -> GuardMode {
        self.mode
    }

    fn stats(&self) -> GuardStats {
        self.stats
    }
}

pub type PgoBodyGuard = GuardCache<[u8; 32], 32, 64>;
pub type PgoContextGuard = GuardCache<CallContextKey, 32, 64>;

const _: () = assert!(core::mem::size_of::<PgoBodyGuard>() <= 5 * 1024);
const _: () = assert!(core::mem::size_of::<PgoContextGuard>() <= 12 * 1024);

// Two u16 arrays, a u16 length and a u64 seed, rounded to eight bytes.
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Marks<32>>() == 144);
// Three slot tables, two heat heaps, two mark sets and 80 bytes of policy state.
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<PgoBodyGuard>() == 4616);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<PgoContextGuard>() == 10760);

impl<const CAP: usize, const BUCKETS: usize> GuardCache<[u8; 32], CAP, BUCKETS> {
    pub fn admit_from_body_sketch(
        &mut self,
        key: [u8; 32],
        sketch: &FnCallsiteSketch,
        min_threshold: u64,
    ) -> bool {
        let heat = sketch
            .iter()
            .filter(|entry| entry.key.fn_key == key)
            .fold(0u64, |sum, entry| sum.saturating_add(entry.count));
        self.should_admit_hot(key, heat, min_threshold)
    }
}

impl<const CAP: usize, const BUCKETS: usize> GuardCache<CallContextKey, CAP, BUCKETS> {
    pub fn admit_from_context_sketch(
        &mut self,
        key: CallContextKey,
        sketch: &ContextSketch,
        min_threshold: u64,
    ) -> bool {
        let heat = sketch.iter().find(|entry| entry.key == key).map_or(0, |entry| entry.count);
        self.should_admit_hot(key, heat, min_threshold)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AdviceCache, DEFAULT_GUARD_LAMBDA_MILLI, GuardCache, GuardDecision, GuardMode, GuardPolicy,
        Marks, PgoBodyGuard, PgoContextGuard, RATIO_SCALE, guard_competitive_ratio_bound_milli,
        harmonic_milli,
    };
    use crate::key::CallContextKey;
    use crate::sketch::{ContextSketch, FnCallsiteKey, FnCallsiteSketch, SketchKey};
    use blaze_sim::{Broken, Config, Tape};
    use bstd::int::Cast;
    use core::fmt;

    const CAP: usize = 8;
    const BUCKETS: usize = 16;
    const COLD: u16 = 64;
    const PROBES: usize = 24;
    const ROUND: usize = 4 * (CAP - 1) + 1;
    type TestGuard = GuardCache<u16, CAP, BUCKETS>;

    #[test]
    fn marking_is_idempotent_across_rounds() {
        let mut marks = Marks::<3>::new(0);
        marks.mark(0);
        assert_eq!(marks.unmarked_len, 0);
        for _ in 0..2 {
            assert!(marks.victim() < 3);
            assert_eq!(marks.unmarked_len, 3);
            // Removing 0 moves 2 into its place. Removing 1 then removes the tail.
            marks.mark(0);
            marks.mark(0);
            assert_eq!(marks.unmarked_len, 2);
            marks.mark(1);
            marks.mark(1);
            assert_eq!(marks.unmarked_len, 1);
            assert_eq!(marks.victim(), 2);
            marks.mark(2);
            marks.mark(2);
            assert_eq!(marks.unmarked_len, 0);
        }
    }

    impl SketchKey for u16 {
        const EMPTY: Self = 0;

        fn fingerprint(self) -> u32 {
            u32::from(self).wrapping_mul(0x9e37_79b9)
        }
    }

    #[derive(Debug)]
    enum GuardBroken {
        CompetitiveRatioExceeded { actual: u64, opt: u64 },
        NeverEngagedRobust,
    }

    impl fmt::Display for GuardBroken {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::CompetitiveRatioExceeded { actual, opt } => {
                    write!(f, "guard took {actual} misses against Belady's {opt}")
                }
                Self::NeverEngagedRobust => f.write_str("guard never engaged Marking"),
            }
        }
    }

    blaze_sim::plants! {
        enum GuardPlant breaks GuardBroken {
            None,
            BlindlyTrustAdvice => GuardBroken::CompetitiveRatioExceeded { .. } | GuardBroken::NeverEngagedRobust,
        }
    }

    fn belady_opt_misses(requests: &[u16]) -> u64 {
        let mut resident = [None; CAP];
        let mut misses = 0;
        for (i, &key) in requests.iter().enumerate() {
            if resident.contains(&Some(key)) {
                continue;
            }
            misses += 1;
            let victim = resident.iter().position(Option::is_none).unwrap_or_else(|| {
                let next_use = |slot: usize| {
                    requests[i + 1..]
                        .iter()
                        .position(|&future| Some(future) == resident[slot])
                        .unwrap_or(usize::MAX)
                };
                (1..CAP).fold((next_use(0), 0), |best, slot| best.max((next_use(slot), slot))).1
            });
            resident[victim] = Some(key);
        }
        misses
    }

    fn exact_heat(requests: &[u16], i: usize) -> u64 {
        requests[i + 1..]
            .iter()
            .position(|&future| future == requests[i])
            .map_or(0, |distance| u64::MAX - Cast::<usize, u64>::widen(i + 1 + distance))
    }

    fn accurate_stream(tape: &Tape) -> [u16; 256] {
        core::array::from_fn(|i| {
            if i % 16 == 15 {
                16 + Cast::<usize, u16>::truncate(i / 16)
            } else {
                let a = tape.index(CAP - 1, "hot choice");
                let b = tape.index(CAP - 1, "hot skew");
                Cast::<usize, u16>::truncate(a.min(b))
            }
        })
    }

    fn poisoned_stream(tape: &Tape) -> [u16; PROBES * ROUND] {
        let rotation = tape.index(CAP - 1, "hot cycle rotation");
        core::array::from_fn(|i| {
            let within = i % ROUND;
            if within == 0 {
                COLD + Cast::<usize, u16>::truncate(i / ROUND)
            } else {
                32 + Cast::<usize, u16>::truncate((within - 1 + rotation) % (CAP - 1))
            }
        })
    }

    fn accurate(guard: &mut TestGuard, requests: &[u16]) -> u64 {
        requests
            .iter()
            .enumerate()
            .map(|(i, &key)| {
                u64::from(!matches!(guard.access(key, exact_heat(requests, i)), GuardDecision::Hit))
            })
            .sum()
    }

    fn poisoned(
        guard: &mut TestGuard,
        requests: &[u16],
        plant: GuardPlant,
    ) -> Result<(), Broken<GuardBroken>> {
        let mut blind = AdviceCache::<u16, CAP, BUCKETS>::new();
        let before = guard.stats();
        let mut blind_misses = 0;
        let mut actual_misses = 0;
        let mut first_override = None;
        for (i, &key) in requests.iter().enumerate() {
            let heat = if key >= COLD { u64::MAX } else { 0 };
            if matches!(plant, GuardPlant::BlindlyTrustAdvice) {
                guard.mode = GuardMode::Advice;
            }
            if guard.mode() == GuardMode::Robust {
                first_override.get_or_insert(i);
            }
            blind_misses += u64::from(blind.access(key, heat));
            actual_misses += u64::from(!matches!(guard.access(key, heat), GuardDecision::Hit));
        }
        let opt = belady_opt_misses(requests);
        let stats = guard.stats();
        assert!(blind_misses > 12 * opt);
        if actual_misses * RATIO_SCALE
            > stats.guard_competitive_ratio_bound * opt + 2 * Cast::<usize, u64>::widen(CAP) * RATIO_SCALE
        {
            return Err(Broken::Oracle(GuardBroken::CompetitiveRatioExceeded {
                actual: actual_misses,
                opt,
            }));
        }
        if stats.guard_robust_overrides == before.guard_robust_overrides {
            return Err(Broken::Oracle(GuardBroken::NeverEngagedRobust));
        }
        assert!(first_override.is_some_and(|i| i < 8 * ROUND));
        Ok(())
    }

    fn check_accurate(tape: &Tape) {
        let requests = accurate_stream(tape);
        let mut guard =
            TestGuard::new(tape.below(1 << 32, "marking seed"), DEFAULT_GUARD_LAMBDA_MILLI);
        assert_eq!(accurate(&mut guard, &requests), belady_opt_misses(&requests));
        assert_eq!(guard.mode(), GuardMode::Advice);
        assert!(guard.stats().guard_advice_followed > 0);
        assert_eq!(guard.stats().guard_robust_overrides, 0);
    }

    fn check_phase_shift(tape: &Tape, plant: GuardPlant) -> Result<(), Broken<GuardBroken>> {
        let initial = accurate_stream(tape);
        let hostile = poisoned_stream(tape);
        let mut guard =
            TestGuard::new(tape.below(1 << 32, "shift seed"), DEFAULT_GUARD_LAMBDA_MILLI);
        assert_eq!(accurate(&mut guard, &initial), belady_opt_misses(&initial));
        assert_eq!(guard.mode(), GuardMode::Advice);
        poisoned(&mut guard, &hostile, plant)?;
        assert_eq!(guard.mode(), GuardMode::Robust);

        // Fresh observations replace stale high scores. On this cycle, exact
        // advice misses once per CAP accesses after warmup. Marking can match
        // that rate on favorable draws, so recovery here is a seeded regression.
        let repaired: [u16; PROBES + 1024] = core::array::from_fn(|i| {
            if i < PROBES {
                COLD + Cast::<usize, u16>::truncate(i)
            } else {
                128 + Cast::<usize, u16>::truncate((i - PROBES) % (CAP + 1))
            }
        });
        accurate(&mut guard, &repaired);
        assert_eq!(guard.mode(), GuardMode::Advice);
        let stable: [u16; 64] = core::array::from_fn(|i| 128 + Cast::<usize, u16>::truncate(i % CAP));
        assert!(accurate(&mut guard, &stable) <= belady_opt_misses(&stable));
        assert_eq!(guard.mode(), GuardMode::Advice);
        Ok(())
    }

    #[test]
    fn guard_dst_matches_belady_oracle_with_accurate_advice() {
        blaze_sim::check(Config::cases(48), check_accurate);
        let mut sketch = FnCallsiteSketch::new();
        sketch.observe(FnCallsiteKey::new([1; 32], 1), 200);
        sketch.observe(FnCallsiteKey::new([1; 32], 2), 201);
        let mut guard = PgoBodyGuard::new(0, DEFAULT_GUARD_LAMBDA_MILLI);
        assert!(guard.admit_from_body_sketch([1; 32], &sketch, 400));
        assert!(!guard.admit_from_body_sketch([2; 32], &sketch, 400));
        assert_eq!(guard.stats().guard_advice_followed, 2);

        let mut sketch = ContextSketch::new();
        let key = CallContextKey::EMPTY;
        sketch.observe(key, 402);
        let mut guard = PgoContextGuard::new(0, DEFAULT_GUARD_LAMBDA_MILLI);
        assert!(guard.admit_from_context_sketch(key, &sketch, 400));
        assert_eq!(harmonic_milli(8), 2718);
        assert_eq!(guard_competitive_ratio_bound_milli(8, 500), 8154);
    }

    #[test]
    fn guard_dst_stays_within_competitive_bound_under_adversarial_advice() {
        blaze_sim::check(Config::cases(48), |tape| {
            let mut guard =
                TestGuard::new(tape.below(1 << 32, "poison seed"), DEFAULT_GUARD_LAMBDA_MILLI);
            poisoned(&mut guard, &poisoned_stream(tape), GuardPlant::None)
        });
    }

    #[test]
    fn guard_dst_recovers_fast_after_mid_run_workload_phase_shift() {
        blaze_sim::check(Config::cases(32), |tape| check_phase_shift(tape, GuardPlant::None));
    }

    #[test]
    fn guard_dst_catches_blindly_trust_advice_plant() {
        blaze_sim::controls(Config::cases(24), |tape, plant| {
            check_accurate(tape);
            check_phase_shift(tape, plant)?;
            let mut guard = TestGuard::new(0, DEFAULT_GUARD_LAMBDA_MILLI);
            poisoned(&mut guard, &poisoned_stream(tape), plant)
        });
    }
}
