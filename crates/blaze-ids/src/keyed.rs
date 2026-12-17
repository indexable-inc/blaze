//! The identity of a set of keyed entries, kept as entries are set and removed
//! (docs/plan/design/bottom.md section 3): what a link is given, or what a build made, as one
//! id, without hashing every entry each time.
//!
//! The rule: an identity of many hashes is made here, by a hash of the whole set, and nowhere
//! by adding or XORing them. This module is the one audited place where hashes are combined
//! into an identity that is kept through edits (`blaze::combined_identity` refuses the sum and
//! the XOR elsewhere).
//!
//! A Merkle tree over the keys' bits. The subtree of the keys that share a prefix hashes to
//! zeros when it holds no entry, to its entry's leaf when it holds one, and to the hash of its
//! two halves (the next bit 0, the next bit 1) when it holds more. The root binds the top to
//! the number of entries. The tree's shape is a function of the set alone, never of the order
//! entries came in, so the root kept through any edits is the root [`Keyed::of`] makes of the
//! same entries. Setting or removing one entry hashes its leaf and one node for each bit its
//! key shares with a neighbour: about `log2(n)` nodes for keys that are hashes.
//!
//! It is a sound identity because it is a hash of the whole set: a leaf is the hash of its
//! key and value, in a domain of its own, so by the collision resistance of the hash two sets
//! with one root have the same count and the same top, so the same halves all the way down, so
//! the same keys with the same values. A sum or an XOR of the entries' hashes would update as
//! cheaply and is not one: entries summing to a chosen value are found by linear algebra (XOR)
//! or by a generalized birthday search (a sum of words).

#![forbid(unsafe_code)]

use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_int::Int;
use blaze_own::{BTreeMap, BrandedAlloc, LinearGuard, cap::BrandedVec};

use crate::Hasher;

/// A key, a value, a leaf, a node or a root.
pub type Hash = [u8; 32];

const LEAF: &str = "blaze v2 link keyed leaf 1";
const NODE: &str = "blaze v2 link keyed node 1";
const ROOT: &str = "blaze v2 link keyed set 1";

/// The hash of a subtree that holds no entry.
const EMPTY: Hash = [0; 32];

/// The bits of a key.
const BITS: u16 = 256;

fn leaf(key: &Hash, value: &Hash) -> Hash {
    let mut hasher = Hasher::new(LEAF);
    hasher.update(key).update(value);
    hasher.finish().0
}

fn node(left: &Hash, right: &Hash) -> Hash {
    let mut hasher = Hasher::new(NODE);
    hasher.update(left).update(right);
    hasher.finish().0
}

/// The least and the greatest key that share `key`'s first `depth` bits.
fn bounds(key: &Hash, depth: u16) -> (Hash, Hash) {
    let (mut low, mut high) = (*key, *key);
    let (byte, rest) = (usize::from(depth / 8), depth % 8);
    if let (Some([lo, lo_tail @ ..]), Some([hi, hi_tail @ ..])) =
        (low.get_mut(byte..), high.get_mut(byte..))
    {
        let after = 0xffu8 >> rest;
        *lo &= !after;
        *hi |= after;
        lo_tail.fill(0);
        hi_tail.fill(0xff);
    }
    (low, high)
}

/// What a subtree holds.
enum Under {
    Nothing,
    /// One entry: its leaf.
    One(Hash),
    Many,
}

/// A set of entries by key and its Merkle tree. The invariant: a node is kept for exactly
/// each prefix that two entries or more share, under the prefix's depth and least key, and it
/// is the hash of its two halves. Its entries and nodes are in `A`, the allocator its maker
/// names ([`Keyed::new_in`]).
#[derive(Clone)] // clone: a set kept for one build moved to the next's, no hash made again
pub struct Keyed<A: Allocator + Clone> {
    /// Each entry's value and leaf, by key.
    // BTreeMap: the entries under a prefix are a range of it.
    entries: BTreeMap<Hash, (Hash, Hash), A>,
    nodes: Map<(u16, Hash), Hash, FixedState, A>,
    /// The bytes hashed since it was made: 64 a leaf or a node.
    hashed: u64,
    /// The planted bug of `the_oracle_catches_a_removed_entry_left_in_the_root`: a removal
    /// drops the entry and leaves the nodes above it.
    #[cfg(test)]
    pub(crate) plant_keeps_removed: bool,
}

impl<A: Allocator + Clone> Keyed<A> {
    /// The empty set, its entries and nodes to be in `alloc`; nothing is allocated until an
    /// entry is set.
    pub fn new_in(alloc: A) -> Keyed<A> {
        Keyed {
            // alloc: none until an entry is set, then kept as long as the set
            entries: BTreeMap::new_in(alloc.clone()),
            // alloc: none until two entries are set, then kept as long as the set
            nodes: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            hashed: 0,
            #[cfg(test)]
            plant_keeps_removed: false,
        }
    }

    /// The set of `entries` in `alloc`, every leaf and node hashed: what a set kept through
    /// edits is checked against. A key given twice keeps its last value. The leaves' key-order
    /// copy the build walks is in `alloc` too, freed before it returns.
    pub fn of_in(entries: impl IntoIterator<Item = (Hash, Hash)>, alloc: A) -> Keyed<A> {
        let mut made = Keyed::new_in(alloc.clone());
        for (key, value) in entries {
            made.entries.insert(key, (value, leaf(&key, &value)));
        }
        made.hashed = 64 * made.entries.len().widen_to::<u64>();
        // alloc: once per set made whole, its leaves in key order
        BrandedAlloc::scope(alloc, |cx| {
            let mut leaves = LinearGuard::new(
                BrandedVec::with_capacity_in(cx, made.entries.len()),
                |v| v.free(cx),
            );
            for (key, it) in made.entries.iter() {
                leaves.push(cx, (*key, it.1));
            }
            made.build(leaves.as_slice(), 0);
        });
        made
    }

    /// The hash of the subtree of `leaves` (sorted, sharing their first `depth` bits), its
    /// nodes kept.
    fn build(&mut self, leaves: &[(Hash, Hash)], depth: u16) -> Hash {
        match leaves {
            [] => EMPTY,
            [(_, leaf)] => *leaf,
            [(first, _), ..] => {
                // The lower child's last key partitions this sorted prefix by the next bit.
                let low = bounds(first, depth).0;
                let last_zero = bounds(&low, depth + 1).1;
                let split = leaves.partition_point(|(key, _)| *key <= last_zero);
                let (zeros, ones) = leaves.split_at(split);
                let left = self.build(zeros, depth + 1);
                let right = self.build(ones, depth + 1);
                let hash = node(&left, &right);
                self.hashed = self.hashed.saturating_add(64);
                self.nodes.insert((depth, low), hash);
                hash
            }
        }
    }

    /// How many entries the set holds.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the set holds no entry.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The value of `key`, if the set holds it.
    pub fn get(&self, key: &Hash) -> Option<&Hash> {
        self.entries.get(key).map(|it| &it.0)
    }

    /// How many nodes are kept: one for each prefix two entries share.
    pub fn nodes(&self) -> usize {
        self.nodes.len()
    }

    /// The bytes hashed since the set was made, saturating at `u64::MAX`.
    pub fn hashed(&self) -> u64 {
        self.hashed
    }

    /// The bytes the set holds: its entries and nodes.
    pub fn held(&self) -> u64 {
        self.entries.len().widen_to::<u64>() * 96 + self.nodes.len().widen_to::<u64>() * 66
    }

    /// What the subtree of the keys sharing `key`'s first `depth` bits holds.
    fn under(&self, key: &Hash, depth: u16) -> Under {
        let (low, high) = bounds(key, depth);
        let mut found = self.entries.range(low..=high);
        match found.next() {
            None => Under::Nothing,
            Some((_, (_, leaf))) => match found.next() {
                None => Under::One(*leaf),
                Some(_) => Under::Many,
            },
        }
    }

    /// The hash of that subtree. A subtree of two entries with no node kept breaks the
    /// invariant and panics, naming it.
    fn hash_under(&self, key: &Hash, depth: u16) -> Hash {
        match self.under(key, depth) {
            Under::Nothing => EMPTY,
            Under::One(leaf) => leaf,
            Under::Many => {
                let low = bounds(key, depth).0;
                match self.nodes.get(&(depth, low)) {
                    Some(hash) => *hash,
                    None => panic!(
                        "a keyed set holds two entries under the first {depth} bits of {low:02x?} and no node for them"
                    ),
                }
            }
        }
    }

    /// Count the branch levels after the edit and how many need a new node.
    /// A fresh key turns each singleton prefix it shares into a branch.
    fn path(&self, key: &Hash, inserting: bool) -> (u16, usize) {
        let mut levels = 0;
        let mut additional = 0;
        for depth in 0..BITS {
            match self.under(key, depth) {
                Under::Many => {}
                Under::One(_) if inserting => additional += 1,
                Under::One(_) | Under::Nothing => break,
            }
            levels += 1;
        }
        (levels, additional)
    }

    /// Recompute the edited path from its deepest branch to the root.
    fn refresh(&mut self, key: &Hash, levels: u16) {
        for depth in (0..levels).rev() {
            let (low, high) = bounds(key, depth);
            // The half whose next bit is 0 holds `low`, the other `high`.
            let left = self.hash_under(&low, depth + 1);
            let right = self.hash_under(&high, depth + 1);
            self.hashed = self.hashed.saturating_add(64);
            self.nodes.insert((depth, low), node(&left, &right));
        }
    }

    /// `key` now has `value`; whether that changed the set.
    pub fn set(&mut self, key: Hash, value: Hash) -> bool {
        let previous = self.entries.get(&key);
        if previous.is_some_and(|it| it.0 == value) {
            return false;
        }
        // A refused growth must not leave a new leaf under an old root.
        let (levels, additional) = self.path(&key, previous.is_none());
        if additional != 0 {
            self.nodes.reserve(additional);
        }
        self.entries.insert(key, (value, leaf(&key, &value)));
        self.hashed = self.hashed.saturating_add(64);
        self.refresh(&key, levels);
        true
    }

    /// `key` has no entry any more; whether it had one.
    pub fn remove(&mut self, key: &Hash) -> bool {
        if self.entries.remove(key).is_none() {
            return false;
        }
        #[cfg(test)]
        {
            if self.plant_keeps_removed {
                return true;
            }
        }
        let (levels, _) = self.path(key, false);
        // The prefixes that ceased to branch are contiguous below the new path.
        for depth in levels..BITS {
            if self.nodes.remove(&(depth, bounds(key, depth).0)).is_none() {
                break;
            }
        }
        self.refresh(key, levels);
        true
    }

    /// The set's identity: of how many entries it holds and its top.
    pub fn root(&self) -> Hash {
        let top = self.hash_under(&EMPTY, 0);
        let mut hasher = Hasher::new(ROOT);
        hasher.update(&(self.entries.len().widen_to::<u64>()).to_le_bytes()).update(&top);
        hasher.finish().0
    }
}

#[cfg(test)]
mod tests {
    // The model is std's map and the tapes' vectors std's; they shadow blaze-own's names the
    // glob brings.
    use std::{collections::BTreeMap, vec::Vec};

    use blaze_own::testing::TestHeap;
    use blaze_sim::{Config, Tape};

    use super::*;

    fn empty() -> Keyed<TestHeap> {
        Keyed::new_in(TestHeap)
    }

    fn whole(entries: impl IntoIterator<Item = (Hash, Hash)>) -> Keyed<TestHeap> {
        Keyed::of_in(entries, TestHeap)
    }

    /// One edit of a set.
    #[derive(Clone, Debug)]
    enum Op {
        Set { key: Hash, value: u8 },
        Remove(Hash),
    }

    /// A key of a small space whose members share prefixes of every length: two bits at the
    /// top, two in the middle, two at the very end.
    fn key(tape: &Tape) -> Hash {
        let mut key = [0; 32];
        key[0] = tape.int_in(0..=3u8, "top bits") << 6;
        key[17] = tape.int_in(0..=3u8, "middle bits") << 3;
        key[31] = tape.int_in(0..=3u8, "end bits");
        key
    }

    fn op(tape: &Tape) -> Op {
        match tape.int_in(0..=2u8, "op") {
            0 => Op::Remove(key(tape)),
            _ => Op::Set { key: key(tape), value: tape.int_in(0..=3u8, "value") },
        }
    }

    /// `ops` applied to a set kept through them and to a plain map; `Err` naming the first
    /// step after which the kept root is not the root of the map's entries hashed whole.
    /// `plant` leaves a removed entry's nodes.
    fn kept_is_whole(ops: &[Op], plant: bool) -> Result<(), String> {
        let mut model: BTreeMap<Hash, Hash> = BTreeMap::new();
        let mut kept = empty();
        kept.plant_keeps_removed = plant;
        for (step, op) in ops.iter().enumerate() {
            match op {
                Op::Set { key, value } => {
                    let changed = model.insert(*key, [*value; 32]) != Some([*value; 32]);
                    assert_eq!(kept.set(*key, [*value; 32]), changed, "step {step} ({op:?})");
                }
                Op::Remove(key) => {
                    let had = model.remove(key).is_some();
                    assert_eq!(kept.remove(key), had, "step {step} ({op:?})");
                }
            }
            let made = whole(model.iter().map(|(key, value)| (*key, *value)));
            if kept.root() != made.root() {
                return Err(format!(
                    "after step {step} ({op:?}): the kept root differs from the root of the {} entries",
                    model.len()
                ));
            }
            if kept.nodes() != made.nodes() {
                return Err(format!(
                    "after step {step} ({op:?}): {} nodes kept, {} in the set made whole: not canonical",
                    kept.nodes(),
                    made.nodes()
                ));
            }
        }
        Ok(())
    }

    /// The refinement: after any sequence of sets and removals, the root kept by hashing
    /// only the edited entries' paths is the root of the same entries hashed whole, and so
    /// are the nodes kept.
    #[test]
    fn a_keyed_set_kept_by_edits_is_the_set_made_whole() {
        blaze_sim::check(Config::cases(if cfg!(miri) { 16 } else { 256 }), |tape| {
            let ops: Vec<Op> = tape.vec(0..=24, "ops", op);
            kept_is_whole(&ops, false)
        });
    }

    fn keyed(top: u8, end: u8) -> Hash {
        let mut key = [0; 32];
        (key[0], key[31]) = (top << 6, end);
        key
    }

    #[cfg(panic = "unwind")]
    #[test]
    fn refused_branch_growth_preserves_entries_and_root() {
        use blaze_own::testing::FailAt;
        use std::panic::{AssertUnwindSafe, catch_unwind};

        let alloc = FailAt::never(TestHeap);
        let mut kept = Keyed::new_in(&alloc);
        let (a, b, c) = (keyed(0, 0), keyed(3, 0), keyed(0, 1));
        kept.set(a, [1; 32]);
        kept.set(b, [2; 32]);
        let before = kept.root();
        // The third key shares 255 bits with a, forcing the node table to grow.
        alloc.fail_at(alloc.seen());
        assert!(catch_unwind(AssertUnwindSafe(|| kept.set(c, [3; 32]))).is_err());
        assert_eq!(kept.get(&c), None);
        assert_eq!(kept.nodes(), 1);
        assert_eq!(kept.root(), before);
        assert!(kept.set(c, [3; 32]));
        assert_eq!(kept.root(), whole([(a, [1; 32]), (b, [2; 32]), (c, [3; 32])]).root());
    }

    /// A control of [`a_keyed_set_kept_by_edits_is_the_set_made_whole`]: with a removal that
    /// leaves the nodes above its entry, the root still says the removed entry, and the
    /// oracle says at which step.
    #[test]
    fn the_oracle_catches_a_removed_entry_left_in_the_root() {
        let ops = vec![
            Op::Set { key: keyed(0, 0), value: 1 },
            Op::Set { key: keyed(0, 1), value: 2 },
            Op::Set { key: keyed(3, 0), value: 3 },
            Op::Remove(keyed(0, 1)),
        ];
        assert_eq!(kept_is_whole(&ops, false), Ok(()));
        let why = kept_is_whole(&ops, true).expect_err("the oracle missed a removal not hashed");
        assert!(why.contains("after step 3"), "{why}");
    }

    /// The root is of the set, not of how it was reached, and says each key, each value and
    /// how many entries there are.
    #[test]
    fn the_root_is_of_the_entries_alone() {
        let (a, b, c) = (keyed(0, 0), keyed(0, 1), keyed(2, 0));
        let mut one = empty();
        for key in [a, b, c] {
            one.set(key, [7; 32]);
        }
        let mut other = empty();
        for key in [c, a, b, keyed(1, 1)] {
            other.set(key, [7; 32]);
        }
        other.remove(&keyed(1, 1));
        assert_eq!(one.root(), other.root());
        assert_eq!(one.nodes(), other.nodes());
        assert_ne!(whole([(a, [7; 32])]).root(), whole([(b, [7; 32])]).root(), "the key");
        assert_ne!(whole([(a, [7; 32])]).root(), whole([(a, [8; 32])]).root(), "the value");
        assert_ne!(empty().root(), whole([(EMPTY, EMPTY)]).root(), "the count");
        assert_eq!(whole([]).nodes(), 0);
    }

    /// One entry set among many hashes its leaf and the nodes of its path, not the set: the
    /// bytes hashed among 10,000 entries are within a small multiple of those among 100.
    #[test]
    fn one_entry_set_hashes_its_path() {
        let entry = |at: u32| (crate::ContentId::of("keyed test", &at.to_le_bytes()).0, [1; 32]);
        let mut cost = [0u64; 2];
        let many = if cfg!(miri) { 1_000 } else { 10_000 };
        for (slot, count) in [100u32, many].into_iter().enumerate() {
            let mut kept = whole((0..count).map(entry));
            let before = kept.hashed();
            let (key, _) = entry(7);
            assert!(kept.set(key, [2; 32]));
            cost[slot] = kept.hashed() - before;
            assert_eq!(kept.root(), whole((0..count).map(entry).map(|it| match it.0 == key {
                true => (key, [2; 32]),
                false => it,
            })).root());
        }
        assert!(cost[0] <= 64 * 40 && cost[1] <= 64 * 40, "{cost:?}: a leaf and a node a shared bit");
    }
}
