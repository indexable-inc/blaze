//! Scoped behavioral trait strategies (`OrdStrategy`, `EqStrategy`, `HashStrategy`) and
//! strategy-tagged collections (`StrategyMap`, `StrategySet`) unified with Blaze's `using` / `with`
//! capability mechanism.
//!
//! # Why Strategy Traits Instead of Orphan-Rule Newtype Wrappers?
//! Traditional Rust requires wrapper newtypes (`Reverse<T>`, `CaseInsensitive(String)`,
//! `CustomHash(K)`) to express alternative orderings or hashers on foreign types like `str` or
//! `i32`. Under Blaze's unified `using` mechanism:
//! - Behavioral strategies implement [`OrdStrategy<T>`] / [`HashStrategy<T>`] directly on zero-sized
//!   (or stateful!) witness structs with **zero orphan-rule friction** and **zero wrapper
//!   allocations**.
//! - Callers invoke `sort(&mut names)` with **zero extra syntax** (falling back to the canonical
//!   zero-sized default [`NaturalOrd`]), or lexically override behavior inside an explicit
//!   `with ord = AsciiCaseInsensitiveOrd { sort(&mut names); }` scope.
//! - Stateless ZST strategies ([`NaturalOrd`], [`ReverseOrd`], [`AsciiCaseInsensitiveOrd`],
//!   [`DefaultHash`], [`AsciiCaseInsensitiveHash`]) occupy **0 bytes** and monomorphize identically
//!   to direct static calls; stateful strategies ([`WeightedOrd`]) pass cleanly by reference
//!   through the exact same `using` ABI slot as `using alloc`.
//! - Strategy-tagged [`StrategyMap<K, V, H>`] and [`StrategySet<K, H>`] embed the hashing strategy
//!   type `H` in the container type so two maps with different hashers are **distinct types** and
//!   can never corrupt each other.

#![forbid(unsafe_code)]

use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
use core::mem::{self, size_of};

use blaze_hash::FixedHasher;
use blaze_own::{Alloc, Vec};

/// Native Blaze `using ord: &O` / `with ord = ...` surface and dogfooding tests (compiled under
/// Blaze; gated out under `blaze_stage0_rustc`).
#[cfg(not(blaze_stage0_rustc))]
pub mod scoped;

#[cfg(not(blaze_stage0_rustc))]
pub use scoped::{binary_search, is_sorted, sort};

/// Scoped behavioral equality strategy for values of type `T`.
///
/// The trailing defaulted type parameter `Canonical = NaturalOrd` declares the zero-sized
/// canonical default witness for Blaze's scoped `using` fallback (Rule 3) while remaining 100%
/// compatible with plain Rust without requiring unstable feature flags in downstream crates.
pub trait EqStrategy<T: ?Sized, Canonical = NaturalOrd> {
    /// Returns `true` iff `a` and `b` are equivalent under this strategy.
    fn eq(&self, a: &T, b: &T) -> bool;

    /// Returns `true` iff `a` and `b` are not equivalent under this strategy.
    #[inline]
    fn ne(&self, a: &T, b: &T) -> bool {
        !self.eq(a, b)
    }
}

/// Scoped behavioral total ordering strategy for values of type `T`.
///
/// The trailing defaulted type parameter `Canonical = NaturalOrd` declares the zero-sized
/// canonical default witness used automatically when no `with ord = ...` scope is active.
pub trait OrdStrategy<T: ?Sized, Canonical = NaturalOrd>: EqStrategy<T, Canonical> {
    /// Compares `a` and `b`, returning their total [`Ordering`] under this strategy.
    fn cmp(&self, a: &T, b: &T) -> Ordering;

    #[inline]
    fn lt(&self, a: &T, b: &T) -> bool {
        self.cmp(a, b) == Ordering::Less
    }

    #[inline]
    fn le(&self, a: &T, b: &T) -> bool {
        self.cmp(a, b) != Ordering::Greater
    }

    #[inline]
    fn gt(&self, a: &T, b: &T) -> bool {
        self.cmp(a, b) == Ordering::Greater
    }

    #[inline]
    fn ge(&self, a: &T, b: &T) -> bool {
        self.cmp(a, b) != Ordering::Less
    }

    #[inline]
    fn min<'a>(&self, a: &'a T, b: &'a T) -> &'a T {
        if self.le(a, b) { a } else { b }
    }

    #[inline]
    fn max<'a>(&self, a: &'a T, b: &'a T) -> &'a T {
        if self.ge(a, b) { a } else { b }
    }
}

/// Scoped behavioral hashing + equivalence strategy for keys of type `T`.
///
/// Implementations MUST uphold the standard hash consistency law:
/// `self.eq(a, b)` implies `self.hash_with(a, h) == self.hash_with(b, h)`.
///
/// The trailing defaulted type parameter `Canonical = DefaultHash` declares the zero-sized
/// canonical default witness used automatically when no `with hash = ...` scope is active.
pub trait HashStrategy<T: ?Sized, Canonical = DefaultHash>: EqStrategy<T, Canonical> {
    /// Feeds `value` into `state` according to this strategy's equivalence relation.
    fn hash_with<H: Hasher>(&self, value: &T, state: &mut H);

    /// Deterministic 64-bit hash of `value` using [`FixedHasher`] (zero ambient randomness).
    #[inline]
    fn hash_u64(&self, value: &T) -> u64 {
        let mut h = FixedHasher::default();
        self.hash_with(value, &mut h);
        h.finish()
    }
}

// ---- Zero-sized canonical & built-in strategies (0 bytes) -----------------------------------

/// Canonical default zero-sized ordering strategy delegating directly to `T: core::cmp::Ord`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NaturalOrd;

impl<T: Eq + ?Sized> EqStrategy<T> for NaturalOrd {
    #[inline(always)]
    fn eq(&self, a: &T, b: &T) -> bool {
        a == b
    }
}

impl<T: Ord + ?Sized> OrdStrategy<T> for NaturalOrd {
    #[inline(always)]
    fn cmp(&self, a: &T, b: &T) -> Ordering {
        a.cmp(b)
    }
}

/// Zero-sized reverse ordering strategy — replaces `core::cmp::Reverse<T>` wrapper newtypes with
/// zero layout wrappers and zero runtime bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReverseOrd;

impl<T: Eq + ?Sized> EqStrategy<T> for ReverseOrd {
    #[inline(always)]
    fn eq(&self, a: &T, b: &T) -> bool {
        a == b
    }
}

impl<T: Ord + ?Sized> OrdStrategy<T> for ReverseOrd {
    #[inline(always)]
    fn cmp(&self, a: &T, b: &T) -> Ordering {
        a.cmp(b).reverse()
    }
}

/// Zero-sized ASCII case-insensitive ordering strategy for foreign `str` / `&str` — zero orphan
/// rules, zero `CaseInsensitive(String)` wrapper allocations.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AsciiCaseInsensitiveOrd;

#[inline]
fn cmp_ascii_ci(a: &str, b: &str) -> Ordering {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let len = ab.len().min(bb.len());
    for i in 0..len {
        let ca = ab[i].to_ascii_lowercase();
        let cb = bb[i].to_ascii_lowercase();
        if ca != cb {
            return ca.cmp(&cb);
        }
    }
    ab.len().cmp(&bb.len())
}

impl EqStrategy<str> for AsciiCaseInsensitiveOrd {
    #[inline]
    fn eq(&self, a: &str, b: &str) -> bool {
        a.eq_ignore_ascii_case(b)
    }
}

impl OrdStrategy<str> for AsciiCaseInsensitiveOrd {
    #[inline]
    fn cmp(&self, a: &str, b: &str) -> Ordering {
        cmp_ascii_ci(a, b)
    }
}

impl EqStrategy<&str> for AsciiCaseInsensitiveOrd {
    #[inline]
    fn eq(&self, a: &&str, b: &&str) -> bool {
        (*a).eq_ignore_ascii_case(b)
    }
}

impl OrdStrategy<&str> for AsciiCaseInsensitiveOrd {
    #[inline]
    fn cmp(&self, a: &&str, b: &&str) -> Ordering {
        cmp_ascii_ci(a, b)
    }
}

/// Canonical default zero-sized hashing strategy delegating directly to `T: Hash + Eq`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DefaultHash;

impl<T: Eq + ?Sized> EqStrategy<T, DefaultHash> for DefaultHash {
    #[inline(always)]
    fn eq(&self, a: &T, b: &T) -> bool {
        a == b
    }
}

impl<T: Hash + Eq + ?Sized> HashStrategy<T> for DefaultHash {
    #[inline(always)]
    fn hash_with<H: Hasher>(&self, value: &T, state: &mut H) {
        value.hash(state);
    }
}

/// Zero-sized ASCII case-insensitive hashing + equality strategy for foreign `str` / `&str`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AsciiCaseInsensitiveHash;

#[inline]
fn hash_ascii_ci<H: Hasher>(s: &str, state: &mut H) {
    state.write_usize(s.len());
    for &b in s.as_bytes() {
        state.write_u8(b.to_ascii_lowercase());
    }
}

impl EqStrategy<str, DefaultHash> for AsciiCaseInsensitiveHash {
    #[inline]
    fn eq(&self, a: &str, b: &str) -> bool {
        a.eq_ignore_ascii_case(b)
    }
}

impl HashStrategy<str> for AsciiCaseInsensitiveHash {
    #[inline]
    fn hash_with<H: Hasher>(&self, value: &str, state: &mut H) {
        hash_ascii_ci(value, state);
    }
}

impl EqStrategy<&str, DefaultHash> for AsciiCaseInsensitiveHash {
    #[inline]
    fn eq(&self, a: &&str, b: &&str) -> bool {
        (*a).eq_ignore_ascii_case(b)
    }
}

impl HashStrategy<&str> for AsciiCaseInsensitiveHash {
    #[inline]
    fn hash_with<H: Hasher>(&self, value: &&str, state: &mut H) {
        hash_ascii_ci(value, state);
    }
}

// ---- Stateful runtime comparators -----------------------------------------------------------

/// Stateful runtime comparator ordering `usize` item indices by a borrowed runtime weight table
/// (tie-breaking by index). Proves stateful non-ZST strategies pass cleanly through the exact same
/// `using ord: &O` ABI slot as `using alloc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedOrd<'a> {
    weights: &'a [i32],
}

impl<'a> WeightedOrd<'a> {
    /// Constructs a comparator backed by `weights`.
    #[inline]
    pub const fn new(weights: &'a [i32]) -> Self {
        Self { weights }
    }

    #[inline]
    fn weight_of(&self, ix: usize) -> i32 {
        self.weights.get(ix).copied().unwrap_or(i32::MAX)
    }
}

impl EqStrategy<usize> for WeightedOrd<'_> {
    #[inline]
    fn eq(&self, a: &usize, b: &usize) -> bool {
        self.weight_of(*a) == self.weight_of(*b) && a == b
    }
}

impl OrdStrategy<usize> for WeightedOrd<'_> {
    #[inline]
    fn cmp(&self, a: &usize, b: &usize) -> Ordering {
        self.weight_of(*a).cmp(&self.weight_of(*b)).then_with(|| a.cmp(b))
    }
}

/// Generic key-extracting comparator strategy (`ByKeyOrd::new(|x| x.priority)`).
#[derive(Clone, Copy, Debug)]
pub struct ByKeyOrd<F> {
    key: F,
}

impl<F> ByKeyOrd<F> {
    #[inline]
    pub const fn new(key: F) -> Self {
        Self { key }
    }
}

impl<T, K: Eq, F: Fn(&T) -> K> EqStrategy<T> for ByKeyOrd<F> {
    #[inline]
    fn eq(&self, a: &T, b: &T) -> bool {
        (self.key)(a) == (self.key)(b)
    }
}

impl<T, K: Ord, F: Fn(&T) -> K> OrdStrategy<T> for ByKeyOrd<F> {
    #[inline]
    fn cmp(&self, a: &T, b: &T) -> Ordering {
        (self.key)(a).cmp(&(self.key)(b))
    }
}

// Compile-time zero-size proofs for stateless strategies.
const _: () = assert!(size_of::<NaturalOrd>() == 0);
const _: () = assert!(size_of::<ReverseOrd>() == 0);
const _: () = assert!(size_of::<AsciiCaseInsensitiveOrd>() == 0);
const _: () = assert!(size_of::<DefaultHash>() == 0);
const _: () = assert!(size_of::<AsciiCaseInsensitiveHash>() == 0);

// ---- Portable zero-alloc slice algorithms over `OrdStrategy<T>` -----------------------------

/// Sorts `slice` in place using ordering strategy `ord` (zero allocations, `#![no_std]`).
#[inline]
pub fn sort_with<T, O: OrdStrategy<T> + ?Sized>(slice: &mut [T], ord: &O) {
    slice.sort_unstable_by(|a, b| ord.cmp(a, b));
}

/// Returns `true` iff `slice` is non-decreasing under ordering strategy `ord`.
#[inline]
pub fn is_sorted_with<T, O: OrdStrategy<T> + ?Sized>(slice: &[T], ord: &O) -> bool {
    slice.windows(2).all(|w| ord.le(&w[0], &w[1]))
}

/// Binary-searches a slice sorted under `ord` for `target`.
#[inline]
pub fn binary_search_with<T, O: OrdStrategy<T> + ?Sized>(
    slice: &[T],
    target: &T,
    ord: &O,
) -> Result<usize, usize> {
    slice.binary_search_by(|elem| ord.cmp(elem, target))
}

// ---- Strategy-tagged type-safe `StrategyMap<K, V, H>` & `StrategySet<K, H>` -----------------

enum Bucket<K, V> {
    Empty,
    Tombstone,
    Occupied { hash: u64, key: K, value: V },
}

/// Type-safe hash map tagged by its [`HashStrategy`] type `H` (defaulting to [`DefaultHash`]).
///
/// Because `H` is part of the map's type, `StrategyMap<&str, u32, DefaultHash>` and
/// `StrategyMap<&str, u32, AsciiCaseInsensitiveHash>` are **distinct types** that can never be
/// mixed or corrupt each other's invariants. Zero-sized strategies contribute 0 bytes.
pub struct StrategyMap<'a, K, V, H = DefaultHash> {
    buckets: Vec<Bucket<K, V>, Alloc<'a>>,
    len: usize,
    tombstones: usize,
    strategy: H,
}

impl<'a, K, V, H: Default> StrategyMap<'a, K, V, H> {
    /// Creates an empty map using the default instance of strategy `H` in allocator `alloc`.
    #[inline]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self::with_strategy_in(H::default(), alloc)
    }
}

impl<'a, K, V, H> StrategyMap<'a, K, V, H> {
    /// Creates an empty map tagged with an explicit (stateless or stateful) `strategy` in `alloc`.
    #[inline]
    pub fn with_strategy_in(strategy: H, alloc: Alloc<'a>) -> Self {
        Self { buckets: Vec::new_in(alloc), len: 0, tombstones: 0, strategy }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn strategy(&self) -> &H {
        &self.strategy
    }

    /// Clears all entries while retaining allocated capacity and strategy (panic-safe if a key
    /// or value destructor unwinds).
    pub fn clear(&mut self) {
        for slot in self.buckets.iter_mut() {
            let prev = mem::replace(slot, Bucket::Empty);
            match prev {
                Bucket::Occupied { .. } => self.len -= 1,
                Bucket::Tombstone => self.tombstones -= 1,
                Bucket::Empty => {}
            }
            drop(prev);
        }
    }
}

#[inline(always)]
fn slot_index(hash: u64, mask: usize) -> usize {
    let mask_u64 = u64::try_from(mask).unwrap_or(0);
    usize::try_from(hash & mask_u64).unwrap_or(0)
}

impl<'a, K, V, H: HashStrategy<K>> StrategyMap<'a, K, V, H> {
    fn find_slot(&self, hash: u64, key: &K) -> Option<usize> {
        let cap = self.buckets.len();
        if cap == 0 {
            return None;
        }
        let mask = cap - 1;
        let mut ix = slot_index(hash, mask);
        for _ in 0..cap {
            match &self.buckets[ix] {
                Bucket::Empty => return None,
                Bucket::Tombstone => {}
                Bucket::Occupied { hash: h, key: k, .. }
                    if *h == hash && self.strategy.eq(k, key) =>
                {
                    return Some(ix);
                }
                Bucket::Occupied { .. } => {}
            }
            ix = (ix + 1) & mask;
        }
        None
    }

    fn grow_if_needed(&mut self) {
        let cap = self.buckets.len();
        if cap == 0 || (self.len + self.tombstones + 1) * 4 >= cap * 3 {
            let new_cap = if cap == 0 {
                8
            } else if self.len * 4 < cap {
                // Rehash in place to clear tombstones without doubling unnecessarily.
                cap
            } else {
                cap * 2
            };
            self.rehash(new_cap);
        }
    }

    fn rehash(&mut self, new_cap: usize) {
        let alloc = *self.buckets.allocator();
        let mut next: Vec<Bucket<K, V>, Alloc<'a>> = Vec::with_capacity_in(new_cap, alloc);
        for _ in 0..new_cap {
            next.push(Bucket::Empty);
        }
        let old = mem::replace(&mut self.buckets, next);
        self.tombstones = 0;
        let mask = new_cap - 1;
        for bucket in old {
            if let Bucket::Occupied { hash, key, value } = bucket {
                let mut ix = slot_index(hash, mask);
                while !matches!(self.buckets[ix], Bucket::Empty) {
                    ix = (ix + 1) & mask;
                }
                self.buckets[ix] = Bucket::Occupied { hash, key, value };
            }
        }
    }

    /// Inserts `(key, value)`, returning the replaced value if an equivalent key under `H` existed.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.grow_if_needed();
        let hash = self.strategy.hash_u64(&key);
        let cap = self.buckets.len();
        let mask = cap - 1;
        let mut ix = slot_index(hash, mask);
        let mut first_tombstone: Option<usize> = None;
        for _ in 0..cap {
            match &mut self.buckets[ix] {
                Bucket::Empty => {
                    let target = first_tombstone.unwrap_or(ix);
                    if first_tombstone.is_some() {
                        self.tombstones -= 1;
                    }
                    self.buckets[target] = Bucket::Occupied { hash, key, value };
                    self.len += 1;
                    return None;
                }
                Bucket::Tombstone => {
                    if first_tombstone.is_none() {
                        first_tombstone = Some(ix);
                    }
                }
                Bucket::Occupied { hash: h, key: k, value: v }
                    if *h == hash && self.strategy.eq(k, &key) =>
                {
                    return Some(mem::replace(v, value));
                }
                Bucket::Occupied { .. } => {}
            }
            ix = (ix + 1) & mask;
        }
        if let Some(target) = first_tombstone {
            self.tombstones -= 1;
            self.buckets[target] = Bucket::Occupied { hash, key, value };
            self.len += 1;
        }
        None
    }

    /// Looks up the value associated with `key` under strategy `H`.
    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
        let hash = self.strategy.hash_u64(key);
        let ix = self.find_slot(hash, key)?;
        match &self.buckets[ix] {
            Bucket::Occupied { value, .. } => Some(value),
            _ => None,
        }
    }

    /// Mutably looks up the value associated with `key` under strategy `H`.
    #[inline]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let hash = self.strategy.hash_u64(key);
        let ix = self.find_slot(hash, key)?;
        match &mut self.buckets[ix] {
            Bucket::Occupied { value, .. } => Some(value),
            _ => None,
        }
    }

    /// Returns `true` iff an equivalent key under `H` is present.
    #[inline]
    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// Removes and returns the value associated with `key` under strategy `H`.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        let hash = self.strategy.hash_u64(key);
        let ix = self.find_slot(hash, key)?;
        let prev = mem::replace(&mut self.buckets[ix], Bucket::Tombstone);
        self.len -= 1;
        self.tombstones += 1;
        match prev {
            Bucket::Occupied { value, .. } => Some(value),
            _ => None,
        }
    }
}

/// Type-safe hash set tagged by its [`HashStrategy`] type `H` (defaulting to [`DefaultHash`]).
pub struct StrategySet<'a, K, H = DefaultHash> {
    map: StrategyMap<'a, K, (), H>,
}

impl<'a, K, H: Default> StrategySet<'a, K, H> {
    #[inline]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { map: StrategyMap::new_in(alloc) }
    }
}

impl<'a, K, H> StrategySet<'a, K, H> {
    #[inline]
    pub fn with_strategy_in(strategy: H, alloc: Alloc<'a>) -> Self {
        Self { map: StrategyMap::with_strategy_in(strategy, alloc) }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    #[inline]
    pub fn strategy(&self) -> &H {
        self.map.strategy()
    }
}

impl<'a, K, H: HashStrategy<K>> StrategySet<'a, K, H> {
    #[inline]
    pub fn insert(&mut self, key: K) -> bool {
        self.map.insert(key, ()).is_none()
    }

    #[inline]
    pub fn contains(&self, key: &K) -> bool {
        self.map.contains_key(key)
    }

    #[inline]
    pub fn remove(&mut self, key: &K) -> bool {
        self.map.remove(key).is_some()
    }
}

// Compile-time proof that ZST strategies add 0 bytes to StrategyMap / StrategySet.
const _: () = assert!(
    size_of::<StrategyMap<'static, &str, u32, DefaultHash>>()
        == size_of::<StrategyMap<'static, &str, u32, AsciiCaseInsensitiveHash>>()
);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zst_strategies_sort_without_newtype_wrappers_or_orphan_rules() {
        let mut names = ["beta", "Alpha", "gamma", "delta"];
        sort_with(&mut names, &NaturalOrd);
        assert_eq!(names, ["Alpha", "beta", "delta", "gamma"]);
        assert!(is_sorted_with(&names, &NaturalOrd));

        sort_with(&mut names, &AsciiCaseInsensitiveOrd);
        assert_eq!(names, ["Alpha", "beta", "delta", "gamma"]);
        assert_eq!(binary_search_with(&names, &"DELTA", &AsciiCaseInsensitiveOrd), Ok(2));

        let mut mixed = ["b", "A", "c", "a"];
        sort_with(&mut mixed, &AsciiCaseInsensitiveOrd);
        assert!(mixed[0].eq_ignore_ascii_case("a") && mixed[1].eq_ignore_ascii_case("a"));
        assert_eq!(mixed[2], "b");
        assert_eq!(mixed[3], "c");

        let mut nums = [3u32, 1, 4, 1, 5, 9];
        sort_with(&mut nums, &ReverseOrd);
        assert_eq!(nums, [9, 5, 4, 3, 1, 1]);
        assert!(is_sorted_with(&nums, &ReverseOrd));
    }

    #[test]
    fn stateful_weighted_ord_orders_indices_by_runtime_weights() {
        let weights = [50, 10, 30, 10];
        let ord = WeightedOrd::new(&weights);
        let mut items = [0usize, 1, 2, 3];
        sort_with(&mut items, &ord);
        assert_eq!(items, [1, 3, 2, 0]);
        assert!(is_sorted_with(&items, &ord));
        assert_eq!(binary_search_with(&items, &2, &ord), Ok(2));
    }

    #[test]
    fn strategy_map_and_set_enforce_distinct_hasher_types_and_semantics() {
        let alloc = blaze_own::testing::heap().alloc();

        let mut exact: StrategyMap<'_, &str, u32, DefaultHash> = StrategyMap::new_in(alloc);
        exact.insert("Alpha", 1);
        exact.insert("alpha", 2);
        assert_eq!(exact.len(), 2);
        assert_eq!(exact.get(&"Alpha"), Some(&1));
        assert_eq!(exact.get(&"alpha"), Some(&2));
        assert_eq!(exact.get(&"ALPHA"), None);

        let mut ci: StrategyMap<'_, &str, u32, AsciiCaseInsensitiveHash> =
            StrategyMap::new_in(alloc);
        assert_eq!(ci.insert("Alpha", 1), None);
        assert_eq!(ci.insert("alpha", 2), Some(1));
        assert_eq!(ci.len(), 1);
        assert_eq!(ci.get(&"ALPHA"), Some(&2));
        assert_eq!(ci.remove(&"AlPhA"), Some(2));
        assert!(ci.is_empty());

        let mut ci_set: StrategySet<'_, &str, AsciiCaseInsensitiveHash> =
            StrategySet::new_in(alloc);
        assert!(ci_set.insert("Blaze"));
        assert!(!ci_set.insert("BLAZE"));
        assert!(ci_set.contains(&"blaze"));
        assert_eq!(ci_set.len(), 1);
    }
}
