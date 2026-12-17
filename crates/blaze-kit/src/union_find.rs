//! [`UnionFind<K, V, A>`]: disjoint sets over typed ids with a value per root, union by rank,
//! path halving, and snapshots that roll back exactly what happened since: what type inference
//! needs (one variable table, probes that undo), in place of the `ena` crate and of each
//! checker's own (crates/blaze-typeck/src/toy.rs keeps a parent, a rank and an undo log by hand;
//! this is the one home for it).
//!
//! # Floor
//!
//! A key is one node: a 4-byte parent, a 1-byte rank and its value, in one vector, so
//! `size_of::<V>() + 8` bytes rounded to `V`'s alignment (12 for a 4-byte value). Union by rank
//! keeps every tree at most `log2 n` deep; path halving makes a run of finds near-constant
//! (inverse Ackermann). A find touches one line per step of the path, usually one or two; a
//! unify touches the two roots. Outside a snapshot nothing is logged; inside one, each write
//! (a parent, a rank, a root's value, a new key) logs one record, so a rollback costs what was
//! done since the snapshot, never the table's size.
//!
//! # Snapshots
//!
//! [`UnionFind::snapshot`] opens one; snapshots nest and close in reverse order of opening,
//! each by [`UnionFind::rollback_to`] (undo everything since, newest first, keys made since
//! included) or [`UnionFind::commit`] (keep it; the outermost commit drops the log). A
//! [`Snapshot`] is not `Copy` and is used up by either. Closing a foreign, inert or
//! out-of-order snapshot violates the caller's contract and panics before mutation.
//!
//! # Measured (`examples/union_find.rs`, release, one Mac run, 2026-11-15)
//!
//! ns per unify and find against a naive union-find (no rank, no halving): 20.1 against 66.8; 31.0
//! inside a snapshot that is rolled back.

#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::{any::type_name, marker::PhantomData};

use blaze_int::Int;
use blaze_own::{AllocFailure, Refused, Vec};

use crate::{
    error::{fail, overflow, refused},
    id::Id,
    plant::{self, Plant},
    table::{MOST, out_of_range},
};

/// One key: its parent (itself at a root), its rank (an upper bound on its tree's height, read
/// at roots) and its value (read at roots; a non-root's is the one it had as a root, kept for a
/// rollback that makes it a root again).
struct Node<V> {
    parent: u32,
    rank: u8,
    value: V,
}

/// One undoable write.
enum Undo<V> {
    /// A key was made: a rollback removes the newest key.
    NewKey,
    /// `at`'s parent was `was`.
    Parent { at: u32, was: u32 },
    /// `at`'s rank was `was`.
    Rank { at: u32, was: u8 },
    /// `at`'s value was `was`.
    Value { at: u32, was: V },
}

/// An open snapshot (see the module): closed by [`UnionFind::rollback_to`] or
/// [`UnionFind::commit`].
#[must_use = "a snapshot is closed by rollback_to or commit"]
pub struct Snapshot {
    owner: usize,
    log: usize,
    depth: u32,
}

impl core::fmt::Debug for Snapshot {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Snapshot").field("log", &self.log).field("depth", &self.depth).finish()
    }
}

/// Disjoint sets over the ids `K`, a `V` per set, in `A` (see the module).
pub struct UnionFind<K: Id, V, A: Allocator> {
    nodes: Vec<Node<V>, A>,
    log: Vec<Undo<V>, A>,
    /// Snapshots open.
    open: u32,
    owner: usize,
    _key: PhantomData<fn(K) -> K>,
}

impl<K: Id, V, A: Allocator + Clone> UnionFind<K, V, A> {
    /// An empty table; allocates nothing until a key is made.
    pub fn new_in(alloc: A) -> UnionFind<K, V, A> {
        UnionFind { nodes: Vec::new_in(alloc.clone()), log: Vec::new_in(alloc), open: 0, owner: 0, _key: PhantomData }
    }

    /// An empty table with room for `keys` keys.
    pub fn try_with_capacity_in(keys: usize, alloc: A) -> Result<UnionFind<K, V, A>, AllocFailure> {
        if keys > blaze_int::idx(MOST) {
            return Err(overflow(type_name::<Self>(), 0, keys));
        }
        Ok(UnionFind {
            nodes: Vec::try_with_capacity_in(keys, alloc.clone())?,
            log: Vec::new_in(alloc),
            open: 0,
            owner: 0,
            _key: PhantomData,
        })
    }
}

impl<K: Id, V, A: Allocator> UnionFind<K, V, A> {
    /// How many keys there are.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Snapshots open now.
    pub fn open_snapshots(&self) -> u32 {
        self.open
    }

    /// A new key in a set of its own with `value`; refused with the value back and nothing
    /// changed when there is no room (or no id left).
    pub fn try_new_key(&mut self, value: V) -> Result<K, Refused<V>> {
        let len = self.nodes.len();
        let raw = match len.narrow::<u32>() {
            Ok(raw) if raw < MOST => raw,
            Ok(_) | Err(_) => return Err(Refused { value, why: overflow(type_name::<Self>(), len, 1) }),
        };
        if self.open > 0 {
            if let Err(why) = self.log.try_reserve(1) {
                return Err(Refused { value, why });
            }
        }
        self.nodes.try_push(Node { parent: raw, rank: 0, value }).map_err(|r| Refused { value: r.value.value, why: r.why })?;
        if self.open > 0 {
            self.log.push(Undo::NewKey);
        }
        Ok(K::from_u32(raw))
    }

    /// [`UnionFind::try_new_key`], panicking with the refusal.
    pub fn new_key(&mut self, value: V) -> K {
        match self.try_new_key(value) {
            Ok(key) => key,
            Err(refused) => fail(refused.why),
        }
    }

    #[inline]
    fn root(&self, mut at: u32) -> Option<u32> {
        for _ in 0..self.nodes.len() {
            let parent = self.nodes.get(blaze_int::idx(at))?.parent;
            if parent == at {
                return Some(at);
            }
            at = parent;
        }
        None
    }

    /// The root of `key`'s set, with no writes. Panics on an invalid key or parent chain.
    #[inline]
    #[track_caller]
    pub fn find_root(&self, key: K) -> K {
        let raw = key.to_u32();
        match self.root(raw) {
            Some(root) => K::from_u32(root),
            None => out_of_range(type_name::<Self>(), blaze_int::idx(raw), self.nodes.len()),
        }
    }

    /// The root of `key`'s set, halving the path on the way (each node on it then points to its
    /// grandparent). Inside a snapshot each halving logs one record, which may grow the log.
    #[inline]
    #[track_caller]
    pub fn find(&mut self, key: K) -> K {
        match self.try_find(key) {
            Ok(root) => root,
            Err(_) => self.find_root(key),
        }
    }

    /// [`UnionFind::find`], refused when the key is invalid or the log has no room.
    #[track_caller]
    pub fn try_find(&mut self, key: K) -> Result<K, AllocFailure> {
        self.try_root(key.to_u32()).map(K::from_u32)
    }

    fn invalid_key() -> AllocFailure {
        refused("UnionFind key outside table", core::alloc::Layout::new::<Node<V>>())
    }

    // Keep root indices internal for writes. A user-defined Id round trip cannot
    // redirect a parent link to a descendant and create a cycle.
    fn try_root(&mut self, start: u32) -> Result<u32, AllocFailure> {
        let invalid = Self::invalid_key;
        if self.open > 0 {
            // Room for one record per step first, so the halving below cannot fail half way.
            let mut steps = 0usize;
            let mut at = start;
            loop {
                let parent = self.nodes.get(blaze_int::idx(at)).ok_or_else(invalid)?.parent;
                if parent == at {
                    break;
                }
                if steps >= self.nodes.len() {
                    return Err(invalid());
                }
                steps += 1;
                at = parent;
            }
            self.log.try_reserve(steps)?;
        }
        let logged = self.open > 0 && !plant::on(Plant::HalvingUnlogged);
        let mut at = start;
        for _ in 0..self.nodes.len() {
            let parent = self.nodes.get(blaze_int::idx(at)).ok_or_else(invalid)?.parent;
            if parent == at {
                return Ok(at);
            }
            let grand = self.nodes.get(blaze_int::idx(parent)).ok_or_else(invalid)?.parent;
            if grand != parent {
                let node = self.nodes.get_mut(blaze_int::idx(at)).ok_or_else(invalid)?;
                if logged {
                    self.log.push(Undo::Parent { at, was: parent });
                }
                node.parent = grand;
            }
            at = grand;
        }
        Err(invalid())
    }

    /// Whether `a` and `b` are in one set.
    pub fn same(&mut self, a: K, b: K) -> bool {
        match (self.root(a.to_u32()), self.root(b.to_u32())) {
            (Some(ra), Some(rb)) => ra == rb,
            (None, _) | (Some(_), None) => false,
        }
    }

    /// The value of `key`'s set. Requires a live key in this table.
    pub fn value(&mut self, key: K) -> &V {
        self.value_of(key)
    }

    /// The value of `key`'s set, with no writes. Requires a live key in this table.
    #[track_caller]
    pub fn value_of(&self, key: K) -> &V {
        let raw = key.to_u32();
        match self.root(raw).and_then(|root| self.nodes.get(blaze_int::idx(root))) {
            Some(node) => &node.value,
            None => out_of_range(type_name::<Self>(), blaze_int::idx(raw), self.nodes.len()),
        }
    }

    /// Sets the value of `key`'s set; refused with the value back and nothing changed.
    pub fn try_set_value(&mut self, key: K, value: V) -> Result<(), Refused<V>> {
        self.try_set_raw(key.to_u32(), value)
    }

    fn try_set_raw(&mut self, raw: u32, value: V) -> Result<(), Refused<V>> {
        // The find's halving changes no set, so its writes are no change to undo on a refusal.
        let root = match self.try_root(raw) {
            Ok(root) => root,
            Err(why) => return Err(Refused { value, why }),
        };
        if self.open > 0 {
            if let Err(why) = self.log.try_reserve(1) {
                return Err(Refused { value, why });
            }
        }
        let Some(node) = self.nodes.get_mut(blaze_int::idx(root)) else {
            return Err(Refused { value, why: Self::invalid_key() });
        };
        let was = core::mem::replace(&mut node.value, value);
        if self.open > 0 {
            self.log.push(Undo::Value { at: root, was });
        }
        Ok(())
    }

    /// Ignores unknown keys. Panics if the undo log cannot grow.
    pub fn set_value(&mut self, key: K, value: V) {
        let raw = key.to_u32();
        if blaze_int::idx(raw) >= self.nodes.len() {
            return;
        }
        if let Err(refused) = self.try_set_raw(raw, value) {
            fail(refused.why);
        }
    }

    /// Joins the sets of `a` and `b`, their value `merge(a's, b's)`; the new root. When `merge`
    /// refuses, nothing changes and its error is given back. Panics when memory for the log
    /// cannot be had; [`UnionFind::try_unify`] returns that instead.
    /// Both keys must be live in this table. Invalid keys panic because only
    /// `merge` can produce an error of type `E`.
    pub fn unify<E>(&mut self, a: K, b: K, merge: impl FnOnce(&V, &V) -> Result<V, E>) -> Result<K, E> {
        match self.try_unify(a, b, merge) {
            Ok(done) => done,
            Err(failure) => fail(failure),
        }
    }

    /// [`UnionFind::unify`], with the log's allocation refused as the outer error, nothing
    /// changed then either.
    pub fn try_unify<E>(
        &mut self,
        a: K,
        b: K,
        merge: impl FnOnce(&V, &V) -> Result<V, E>,
    ) -> Result<Result<K, E>, AllocFailure> {
        let (ra, rb) = (self.try_root(a.to_u32())?, self.try_root(b.to_u32())?);
        if ra == rb {
            return Ok(Ok(K::from_u32(ra)));
        }
        if self.open > 0 {
            // A parent, a rank and a value at most.
            self.log.try_reserve(3)?;
        }
        let node_a = self.nodes.get(blaze_int::idx(ra)).ok_or_else(Self::invalid_key)?;
        let node_b = self.nodes.get(blaze_int::idx(rb)).ok_or_else(Self::invalid_key)?;
        let merged = match merge(&node_a.value, &node_b.value) {
            Ok(merged) => merged,
            Err(refused) => return Ok(Err(refused)),
        };
        let (rank_a, rank_b) = (node_a.rank, node_b.rank);
        // The lower tree goes under the higher; on a tie `b`'s under `a`'s, whose rank rises.
        let (root, child) = if rank_a < rank_b { (rb, ra) } else { (ra, rb) };
        let logged = self.open > 0;
        let child_node = self.nodes.get_mut(blaze_int::idx(child)).ok_or_else(Self::invalid_key)?;
        if logged {
            self.log.push(Undo::Parent { at: child, was: child });
        }
        child_node.parent = root;
        // Both roots were checked above and the node vector has not changed length.
        let root_node = self.nodes.get_mut(blaze_int::idx(root)).ok_or_else(Self::invalid_key)?;
        if rank_a == rank_b {
            if logged {
                self.log.push(Undo::Rank { at: root, was: rank_a });
            }
            root_node.rank = rank_a.saturating_add(1);
        }
        let was = core::mem::replace(&mut root_node.value, merged);
        if logged {
            self.log.push(Undo::Value { at: root, was });
        }
        Ok(Ok(K::from_u32(root)))
    }

    /// Opens a snapshot (see the module). If owner ids or depths are exhausted,
    /// returns an inert token and leaves the open snapshot count unchanged.
    pub fn snapshot(&mut self) -> Snapshot {
        if self.owner == 0 {
            // Uniqueness only. The token publishes no data and survives moves and
            // reallocations of the table. Never recycle an abandoned table's token.
            static NEXT: AtomicUsize = AtomicUsize::new(1);
            let Ok(owner) = NEXT.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1)) else {
                return Snapshot { owner: 0, log: 0, depth: 0 };
            };
            self.owner = owner;
        }
        let Some(depth) = self.open.checked_add(1) else {
            return Snapshot { owner: 0, log: 0, depth: 0 };
        };
        self.open = depth;
        Snapshot { owner: self.owner, log: self.log.len(), depth: self.open }
    }

    #[track_caller]
    fn close(&mut self, snapshot: &Snapshot) {
        assert!(snapshot.owner != 0 && snapshot.owner == self.owner, "blaze_kit: foreign snapshot");
        assert!(
            self.open != 0 && snapshot.depth == self.open,
            "blaze_kit: snapshots close newest first, got depth {} with {} open",
            snapshot.depth,
            self.open
        );
        assert!(snapshot.log <= self.log.len(), "blaze_kit: snapshot beyond the undo log");
        self.open -= 1;
    }

    /// Undoes everything since `snapshot` was opened, newest first, and closes it.
    /// Panics unless this is the table's newest open snapshot.
    #[track_caller]
    pub fn rollback_to(&mut self, snapshot: Snapshot) {
        self.close(&snapshot);
        while self.log.len() > snapshot.log {
            match self.log.pop() {
                Some(Undo::NewKey) => {
                    let Some(node) = self.nodes.pop() else { return };
                    drop(node);
                }
                Some(Undo::Parent { at, was }) => {
                    let Some(node) = self.nodes.get_mut(blaze_int::idx(at)) else { return };
                    node.parent = was;
                }
                Some(Undo::Rank { at, was }) => {
                    let Some(node) = self.nodes.get_mut(blaze_int::idx(at)) else { return };
                    node.rank = was;
                }
                Some(Undo::Value { at, was }) => {
                    let Some(node) = self.nodes.get_mut(blaze_int::idx(at)) else { return };
                    node.value = was;
                }
                None => return,
            }
        }
    }

    /// Keeps everything since `snapshot` and closes it; the outermost commit drops the log.
    /// Panics unless this is the table's newest open snapshot.
    #[track_caller]
    pub fn commit(&mut self, snapshot: Snapshot) {
        self.close(&snapshot);
        if self.open == 0 {
            self.log.clear();
        }
    }

    /// Records in the log now (for a cost check: zero outside snapshots).
    pub fn logged(&self) -> usize {
        self.log.len()
    }
}
