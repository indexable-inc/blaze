//! [`BTreeMap`] and [`BTreeSet`]: ordered by key, a B-tree whose nodes keep their keys and their
//! values in two separate arrays (columns), the allocator stored once in the map.
//!
//! # The fan-out
//!
//! `B = 8`: a node holds up to `2B - 1 = 15` entries, an internal node 16 edges, and every node
//! but the root at least `B - 1 = 7`. A node starts with a 4-byte header (its length and its
//! place in its parent) and then its key column, and is aligned to a cache line (128 bytes on
//! Apple's arm64, 64 elsewhere), so header and keys take exactly one 64-byte line for 4-byte
//! keys, 128 bytes for 8-byte keys and 256 for 16-byte keys: a search reads a node's keys from
//! one or two whole lines and touches its value column only for the entry it finds. 15 is the
//! largest count for which that holds with the header; std's 11 leaves a third of the lines
//! empty, and a larger node makes every insert and remove shift more. The values follow the
//! keys, then the parent pointer, then (internal nodes) the edges.
//!
//! # Costs
//!
//! For `n` entries: `get`, `insert` and `remove` are `O(log n)` comparisons (a linear scan of at
//! most 15 keys per level) and `O(B log n)` moves; iteration in order walks the leaves and climbs
//! by parent pointers, `O(1)` amortized per entry; `retain` is `O(n)` plus `O(log n)` per entry
//! removed; `split_off` cuts `O(log n)` nodes and counts until one side runs out; `append` inserts
//! each entry of the other map. Memory: one node per 7 to 15 entries, no per-entry overhead.
//!
//! # Allocation
//!
//! The allocator needs only [`Allocator`]: no `Clone` bound on the type or on any method but
//! [`BTreeMap::split_off`] (two maps that free into one allocator, `AllocatorClone`) and `Clone`
//! itself. Every insertion first makes every node its splits will need, so a refused
//! allocation ([`BTreeMap::try_insert`], [`VacantEntry::try_insert`]) hands the pair back with
//! the map as it was. Removal never allocates.
//!
//! # Panics in user code
//!
//! Comparisons run before anything moves, and a value's drop runs after the tree is whole again:
//! a panic in `Ord`, `Clone`, `Drop` or a `retain` closure leaves a map that holds every value
//! not yet dropped, and drops each once. A comparison that is not a total order gives wrong
//! answers or a panic, never undefined behavior.

use core::{
    alloc::{Allocator, AllocatorClone, Layout},
    borrow::Borrow,
    cmp::Ordering,
    fmt,
    hash::{Hash, Hasher},
    iter::FusedIterator,
    marker::PhantomData,
    mem::{self, DropGuard, ManuallyDrop, MaybeUninit},
    ops::{Bound, Index, RangeBounds},
    ptr::NonNull,
    slice,
};

#[cfg(test)]
use crate::plant::{self, Plant};
use crate::{
    error::{AllocFailure, fail},
    fixed::FixedVec,
    make::CloneIn,
    out_ref::{OutRef, OutSlice},
    vec::Refused,
};

/// Half the fan-out: see the module docs for why 8.
pub(crate) const B: usize = 8;
/// The most entries a node holds.
pub(crate) const CAPACITY: usize = 2 * B - 1;
/// The fewest entries a node other than the root holds.
const MIN: usize = B - 1;

/// The alignment of every node: a cache line.
#[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
const LINE: usize = 128;
#[cfg(not(all(target_arch = "aarch64", target_vendor = "apple")))]
const LINE: usize = 64;

/// More than any tree's height: a tree of height `h` has at least `2 * 8^(h - 1)` leaves of at
/// least 64 bytes each, which passes `isize::MAX` bytes before `h` reaches 20.
const MOST_HEIGHT: usize = 24;
/// The most nodes one insertion or one split makes: one per level and a new root.
const MOST_NODES: usize = MOST_HEIGHT + 1;

const WHAT: &str = "BTreeMap";

/// A raw handle to a live node of either kind; which one is given by its height (`0` for a leaf),
/// tracked by the owning tree or lifetime-scoped handle.
#[repr(transparent)]
struct Node<K, V>(NonNull<Leaf<K, V>>);

// Copy the handle, never the entries. Deriving these impls would require K and V to be Copy.
macro_rules! copy_tree_handle {
    ($handle:ty) => {
        impl<K, V> Clone for $handle {
            #[inline]
            fn clone(&self) -> Self {
                *self
            }
        }

        impl<K, V> Copy for $handle {}
    };
}

copy_tree_handle!(Node<K, V>);

impl<K, V> PartialEq for Node<K, V> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<K, V> Eq for Node<K, V> {}

impl<K, V> fmt::Debug for Node<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Node").field(&self.0).finish()
    }
}

/// A leaf, and the first part of every internal node.
///
/// # Invariants
///
/// `keys[..len]` and `vals[..len]` are written, the keys strictly increasing; `parent` is the
/// internal node whose edge `parent_idx` this is, `None` for the root.
#[repr(C)]
struct Leaf<K, V> {
    len: u16,
    parent_idx: u16,
    keys: [MaybeUninit<K>; CAPACITY],
    vals: [MaybeUninit<V>; CAPACITY],
    parent: Option<Node<K, V>>,
}

/// An internal node: a leaf's columns and `len + 1` edges, every edge's keys between the keys on
/// either side of it.
#[repr(C)]
struct Internal<K, V> {
    leaf: Leaf<K, V>,
    edges: [MaybeUninit<Node<K, V>>; CAPACITY + 1],
}

impl<K, V> Leaf<K, V> {
    #[inline]
    fn len(&self) -> usize {
        usize::from(self.len)
    }

    #[inline]
    fn set_len(&mut self, len: usize) {
        debug_assert!(len <= CAPACITY);
        self.len = u16::try_from(len).expect("B-tree node length fits in u16");
    }

    #[inline]
    fn parent(&self) -> Option<(Node<K, V>, usize)> {
        self.parent.map(|up| (up, usize::from(self.parent_idx)))
    }

    #[inline]
    fn orphan(&mut self) {
        self.parent = None;
    }

    #[inline]
    fn set_parent(&mut self, up: Node<K, V>, idx: usize) {
        debug_assert!(idx <= CAPACITY);
        self.parent = Some(up);
        self.parent_idx = u16::try_from(idx).expect("B-tree edge index fits in u16");
    }

    #[inline]
    fn keys_init(&self) -> &[K] {
        let n = self.len();
        // SAFETY: `Leaf` maintains the invariant that `keys[..n]` are initialized.
        unsafe { slice::from_raw_parts(self.keys.as_ptr().cast::<K>(), n) }
    }

    #[inline]
    fn keys_init_mut(&mut self) -> &mut [K] {
        let n = self.len();
        // SAFETY: `Leaf` maintains the invariant that `keys[..n]` are initialized and `&mut self`
        // grants exclusive access.
        unsafe { slice::from_raw_parts_mut(self.keys.as_mut_ptr().cast::<K>(), n) }
    }

    #[inline]
    fn vals_init(&self) -> &[V] {
        let n = self.len();
        // SAFETY: `Leaf` maintains the invariant that `vals[..n]` are initialized.
        unsafe { slice::from_raw_parts(self.vals.as_ptr().cast::<V>(), n) }
    }

    #[inline]
    fn vals_init_mut(&mut self) -> &mut [V] {
        let n = self.len();
        // SAFETY: `Leaf` maintains the invariant that `vals[..n]` are initialized and `&mut self`
        // grants exclusive access.
        unsafe { slice::from_raw_parts_mut(self.vals.as_mut_ptr().cast::<V>(), n) }
    }

    #[inline]
    fn key_ref(&self, idx: usize) -> &K {
        debug_assert!(idx < self.len());
        // SAFETY: `idx < self.len()` is guaranteed by the caller.
        unsafe { self.keys_init().get_unchecked(idx) }
    }

    #[inline]
    fn key_mut(&mut self, idx: usize) -> &mut K {
        debug_assert!(idx < self.len());
        // SAFETY: `idx < self.len()` is guaranteed by the caller.
        unsafe { self.keys_init_mut().get_unchecked_mut(idx) }
    }

    #[inline]
    fn val_ref(&self, idx: usize) -> &V {
        debug_assert!(idx < self.len());
        // SAFETY: `idx < self.len()` is guaranteed by the caller.
        unsafe { self.vals_init().get_unchecked(idx) }
    }

    #[inline]
    fn val_mut(&mut self, idx: usize) -> &mut V {
        debug_assert!(idx < self.len());
        // SAFETY: `idx < self.len()` is guaranteed by the caller.
        unsafe { self.vals_init_mut().get_unchecked_mut(idx) }
    }

    #[inline]
    fn key_val(&self, idx: usize) -> (&K, &V) {
        (self.key_ref(idx), self.val_ref(idx))
    }

    #[inline]
    fn entry_mut(&mut self, idx: usize) -> (&K, &mut V) {
        let n = self.len();
        debug_assert!(idx < n);
        // SAFETY: `idx < n` is within initialized `keys[..n]`; `self.keys` and `self.vals` are
        // disjoint struct fields.
        let key = unsafe { self.keys.get_unchecked(idx).assume_init_ref() };
        // SAFETY: `idx < n` is within initialized `vals[..n]` and exclusively borrowed via `self`.
        let val = unsafe { self.vals.get_unchecked_mut(idx).assume_init_mut() };
        (key, val)
    }

    /// Where `key` is in this node: `Ok(i)` at entry `i`, `Err(i)` below edge `i`.
    fn search<Q: Ord + ?Sized>(&self, key: &Q) -> Result<usize, usize>
    where
        K: Borrow<Q>,
    {
        for (i, here) in self.keys_init().iter().enumerate() {
            match key.cmp(here.borrow()) {
                Ordering::Greater => {}
                Ordering::Equal => return Ok(i),
                Ordering::Less => return Err(i),
            }
        }
        Err(self.len())
    }

    /// How many keys of this node are below `key`, or (`or_equal`) not above it.
    fn count_below<Q: Ord + ?Sized>(&self, key: &Q, or_equal: bool) -> usize
    where
        K: Borrow<Q>,
    {
        for (i, here) in self.keys_init().iter().enumerate() {
            match here.borrow().cmp(key) {
                Ordering::Less => {}
                Ordering::Equal if or_equal => {}
                Ordering::Equal | Ordering::Greater => return i,
            }
        }
        self.len()
    }

    /// Appends `(key, val)` at the end of a non-full node.
    #[inline]
    fn push_kv(&mut self, key: K, val: V) {
        let n = self.len();
        debug_assert!(n < CAPACITY);
        if let (Some(k), Some(v)) = (self.keys.get_mut(n), self.vals.get_mut(n)) {
            OutRef::from_uninit(k).write(key);
            OutRef::from_uninit(v).write(val);
            self.set_len(n + 1);
        }
    }

    /// Inserts `(key, val)` at `idx` of a non-full node, shifting `idx..len` right by one.
    #[inline]
    fn insert_kv(&mut self, idx: usize, key: K, val: V) {
        let n = self.len();
        debug_assert!(n < CAPACITY && idx <= n);
        if let (Some(ks), Some(vs)) = (self.keys.get_mut(idx..=n), self.vals.get_mut(idx..=n)) {
            ks.rotate_right(1);
            vs.rotate_right(1);
            if let (Some(k), Some(v)) = (ks.first_mut(), vs.first_mut()) {
                OutRef::from_uninit(k).write(key);
                OutRef::from_uninit(v).write(val);
            }
            self.set_len(n + 1);
        }
    }

    /// Removes and returns the entry at `idx`, shifting `idx + 1..len` left by one.
    #[inline]
    fn remove_kv(&mut self, idx: usize) -> (K, V) {
        let n = self.len();
        debug_assert!(idx < n);
        // SAFETY: `idx < n` lies in initialized `keys[..n]`; rotating it past `n - 1` and
        // decrementing `len` transfers ownership out so it is never read or dropped again.
        let key = unsafe { self.keys.get_unchecked(idx).assume_init_read() };
        // SAFETY: `idx < n` lies in initialized `vals[..n]`; ownership transfers out cleanly.
        let val = unsafe { self.vals.get_unchecked(idx).assume_init_read() };
        if let Some(ks) = self.keys.get_mut(idx..n) {
            ks.rotate_left(1);
        }
        if let Some(vs) = self.vals.get_mut(idx..n) {
            vs.rotate_left(1);
        }
        self.set_len(n - 1);
        (key, val)
    }

    /// Replaces the entry at `idx` with `(key, val)`, returning the previous pair.
    #[inline]
    fn replace_kv(&mut self, idx: usize, key: K, val: V) -> (K, V) {
        let old_k = mem::replace(self.key_mut(idx), key);
        let old_v = mem::replace(self.val_mut(idx), val);
        (old_k, old_v)
    }

    /// Swaps entry `idx` of `self` with entry `other_idx` of `other`.
    #[inline]
    fn swap_entry_with(&mut self, idx: usize, other: &mut Leaf<K, V>, other_idx: usize) {
        debug_assert!(idx < self.len() && other_idx < other.len());
        if let (Some(ak), Some(bk)) = (self.keys.get_mut(idx), other.keys.get_mut(other_idx)) {
            mem::swap(ak, bk);
        }
        if let (Some(av), Some(bv)) = (self.vals.get_mut(idx), other.vals.get_mut(other_idx)) {
            mem::swap(av, bv);
        }
    }

    /// Moves entries `from..self.len()` onto the end of `dst`.
    #[inline]
    fn move_suffix_to(&mut self, from: usize, dst: &mut Leaf<K, V>) {
        let n = self.len();
        debug_assert!(from <= n);
        let count = n - from;
        let dst_n = dst.len();
        debug_assert!(dst_n + count <= CAPACITY);
        if let (Some(sk), Some(dk)) = (self.keys.get_mut(from..n), dst.keys.get_mut(dst_n..dst_n + count)) {
            sk.swap_with_slice(dk);
        }
        if let (Some(sv), Some(dv)) = (self.vals.get_mut(from..n), dst.vals.get_mut(dst_n..dst_n + count)) {
            sv.swap_with_slice(dv);
        }
        self.set_len(from);
        dst.set_len(dst_n + count);
    }

    /// Moves the first `count` entries of `self` onto the end of `dst` and empties `self`.
    #[inline]
    fn move_prefix_to(&mut self, count: usize, dst: &mut Leaf<K, V>) {
        let n = self.len();
        debug_assert!(count <= n);
        let dst_n = dst.len();
        debug_assert!(dst_n + count <= CAPACITY);
        if let (Some(sk), Some(dk)) = (self.keys.get_mut(..count), dst.keys.get_mut(dst_n..dst_n + count)) {
            sk.swap_with_slice(dk);
        }
        if let (Some(sv), Some(dv)) = (self.vals.get_mut(..count), dst.vals.get_mut(dst_n..dst_n + count)) {
            sv.swap_with_slice(dv);
        }
        self.set_len(0);
        dst.set_len(dst_n + count);
    }

    /// Moves entries after `m` into empty `dst` and returns entry `m` (the median).
    #[inline]
    fn split_kv_into(&mut self, dst: &mut Leaf<K, V>, m: usize) -> (K, V) {
        debug_assert!(m < self.len() && dst.len() == 0);
        self.move_suffix_to(m + 1, dst);
        self.remove_kv(m)
    }
}

impl<K, V> Internal<K, V> {
    #[inline]
    fn edge(&self, i: usize) -> Node<K, V> {
        debug_assert!(i <= self.leaf.len());
        // SAFETY: `Internal` maintains the invariant that `edges[..=leaf.len()]` are initialized.
        unsafe { self.edges.get_unchecked(i).assume_init() }
    }

    #[inline]
    fn write_edge_slot(&mut self, i: usize, child: Node<K, V>) {
        debug_assert!(i <= CAPACITY);
        if let Some(slot) = self.edges.get_mut(i) {
            OutRef::from_uninit(slot).write(child);
        }
    }

    #[inline]
    fn shift_edges_right(&mut self, from: usize, count: usize) {
        if count > 0 {
            self.edges.copy_within(from..from + count, from + 1);
        }
    }

    #[inline]
    fn shift_edges_left(&mut self, from: usize, count: usize) {
        if count > 0 {
            self.edges.copy_within(from..from + count, from - 1);
        }
    }

    #[inline]
    fn copy_edges_to(&self, from: usize, dst: &mut Internal<K, V>, to: usize, count: usize) {
        if count > 0 {
            if let (Some(src), Some(dst_slice)) =
                (self.edges.get(from..from + count), dst.edges.get_mut(to..to + count))
            {
                dst_slice.copy_from_slice(src);
            }
        }
    }

    /// Points children at edges `from..=to` back at `self_ptr`.
    fn adopt(&mut self, self_ptr: Node<K, V>, from: usize, to: usize) {
        for i in from..=to {
            let mut child = self.edge(i);
            // SAFETY: every child edge of `self` is a live node in a distinct allocation from
            // `self` and from every other sibling edge, exclusively reachable via `&mut self`.
            unsafe { child.0.as_mut() }.set_parent(self_ptr, i);
        }
    }

    /// Writes `child` at edge `i` and points it back at `self_ptr`.
    #[inline]
    fn set_edge(&mut self, self_ptr: Node<K, V>, i: usize, child: Node<K, V>) {
        self.write_edge_slot(i, child);
        self.adopt(self_ptr, i, i);
    }

    /// Borrows `self.leaf` together with its two adjacent leaf children at edges `s` and `s + 1`.
    #[inline]
    fn child_leaves_mut(&mut self, s: usize) -> (&mut Leaf<K, V>, &mut Leaf<K, V>, &mut Leaf<K, V>) {
        debug_assert!(s < self.leaf.len());
        let mut left_ptr = self.edge(s);
        let mut right_ptr = self.edge(s + 1);
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: `left_ptr` and `right_ptr` are distinct height-0 children owned by `self`,
        // disjoint from `self` and from each other, with borrows bounded by `&mut self`.
        let (left, right) = unsafe { (left_ptr.0.as_mut(), right_ptr.0.as_mut()) };
        (&mut self.leaf, left, right)
    }

    /// Borrows `self.leaf` together with its two adjacent internal children at edges `s` and `s + 1`.
    #[inline]
    fn child_internals_mut(
        &mut self,
        s: usize,
    ) -> (&mut Leaf<K, V>, &mut Internal<K, V>, &mut Internal<K, V>, Node<K, V>, Node<K, V>) {
        debug_assert!(s < self.leaf.len());
        let mut left_ptr = self.edge(s);
        let mut right_ptr = self.edge(s + 1);
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: `left_ptr` and `right_ptr` are distinct internal children owned by `self`,
        // disjoint from `self` and from each other, with borrows bounded by `&mut self`.
        let (left, right) = unsafe {
            (
                left_ptr.0.cast::<Internal<K, V>>().as_mut(),
                right_ptr.0.cast::<Internal<K, V>>().as_mut(),
            )
        };
        (&mut self.leaf, left, right, left_ptr, right_ptr)
    }

    /// Inserts `(key, value)` at `idx` and `right` as edge `idx + 1`, updating moved children's
    /// parent indices.
    fn fit_entry(&mut self, self_ptr: Node<K, V>, idx: usize, key: K, value: V, right: Node<K, V>) {
        let n = self.leaf.len();
        self.leaf.insert_kv(idx, key, value);
        self.shift_edges_right(idx + 1, n - idx);
        self.write_edge_slot(idx + 1, right);
        self.adopt(self_ptr, idx + 1, n + 1);
    }

    /// Splits entries after `m` (and their edges) into empty `dst`, returning median `m`.
    fn split_into(&mut self, dst_ptr: Node<K, V>, dst: &mut Internal<K, V>, m: usize) -> (K, V) {
        let n = self.leaf.len();
        let moved = n - m - 1;
        let median = self.leaf.split_kv_into(&mut dst.leaf, m);
        self.copy_edges_to(m + 1, dst, 0, moved + 1);
        dst.adopt(dst_ptr, 0, moved);
        median
    }

    /// Moves one entry from child `s` to child `s + 1` through `self`'s entry `s`.
    fn rotate_right(&mut self, s: usize, child_height: usize) {
        if child_height == 0 {
            let (up_leaf, left, right) = self.child_leaves_mut(s);
            let (lk, lv) = left.remove_kv(left.len() - 1);
            let (uk, uv) = up_leaf.replace_kv(s, lk, lv);
            right.insert_kv(0, uk, uv);
        } else {
            let (up_leaf, left, right, _, right_ptr) = self.child_internals_mut(s);
            let ln = left.leaf.len();
            let rn = right.leaf.len();
            let moved_edge = left.edge(ln);
            let (lk, lv) = left.leaf.remove_kv(ln - 1);
            let (uk, uv) = up_leaf.replace_kv(s, lk, lv);
            right.leaf.insert_kv(0, uk, uv);
            right.shift_edges_right(0, rn + 1);
            right.write_edge_slot(0, moved_edge);
            right.adopt(right_ptr, 0, rn + 1);
        }
    }

    /// Moves one entry from child `s + 1` to child `s` through `self`'s entry `s`.
    fn rotate_left(&mut self, s: usize, child_height: usize) {
        if child_height == 0 {
            let (up_leaf, left, right) = self.child_leaves_mut(s);
            let (rk, rv) = right.remove_kv(0);
            let (uk, uv) = up_leaf.replace_kv(s, rk, rv);
            left.push_kv(uk, uv);
        } else {
            let (up_leaf, left, right, left_ptr, right_ptr) = self.child_internals_mut(s);
            let ln = left.leaf.len();
            let rn = right.leaf.len();
            let moved_edge = right.edge(0);
            let (rk, rv) = right.leaf.remove_kv(0);
            let (uk, uv) = up_leaf.replace_kv(s, rk, rv);
            left.leaf.push_kv(uk, uv);
            left.set_edge(left_ptr, ln + 1, moved_edge);
            right.shift_edges_left(1, rn);
            right.adopt(right_ptr, 0, rn - 1);
        }
    }

    /// Merges children `s` and `s + 1` with `self`'s entry `s` into child `s`, detaching child `s + 1`.
    fn merge(&mut self, self_ptr: Node<K, V>, s: usize, child_height: usize, dead: &mut Detached<K, V>) {
        let un = self.leaf.len();
        let right_ptr = self.edge(s + 1);
        if child_height == 0 {
            let (up_leaf, left, right) = self.child_leaves_mut(s);
            let (uk, uv) = up_leaf.remove_kv(s);
            left.push_kv(uk, uv);
            let rn = right.len();
            right.move_prefix_to(rn, left);
        } else {
            let (up_leaf, left, right, left_ptr, _) = self.child_internals_mut(s);
            let (uk, uv) = up_leaf.remove_kv(s);
            let ln = left.leaf.len();
            let rn = right.leaf.len();
            left.leaf.push_kv(uk, uv);
            let keep = rn;
            // The planted bug (rule 53): the merge forgets the right child's last entry and its
            // last edge, a whole subtree; the tree keeps its shape, and the entries lost are told
            // to the map so its length stays the count of what it holds.
            #[cfg(test)]
            let keep = if rn > 0 && plant::on(Plant::BTreeMergeForgetsChild) {
                let lost_child: NodeRef<'_, K, V> = NodeRef {
                    ptr: right.edge(rn),
                    height: child_height - 1,
                    _borrow: PhantomData,
                };
                plant::lose(1 + lost_child.node_lengths().sum::<usize>());
                rn - 1
            } else {
                keep
            };
            right.leaf.move_prefix_to(keep, &mut left.leaf);
            right.copy_edges_to(0, left, ln + 1, keep + 1);
            left.adopt(left_ptr, ln + 1, ln + 1 + keep);
        }
        self.shift_edges_left(s + 2, un - s - 1);
        if s + 1 <= un - 1 {
            self.adopt(self_ptr, s + 1, un - 1);
        }
        dead.push(right_ptr, child_height);
    }
}

fn node_layout<K, V>(height: usize) -> Result<Layout, AllocFailure> {
    let plain = if height == 0 { Layout::new::<Leaf<K, V>>() } else { Layout::new::<Internal<K, V>>() };
    plain.align_to(LINE).map_err(|_| AllocFailure::CapacityOverflow { what: WHAT, len: 0, additional: CAPACITY })
}

/// A fresh node with no entries, no parent and (internal) no edges written.
fn new_node<K, V, A: Allocator>(height: usize, alloc: &A) -> Result<Node<K, V>, AllocFailure> {
    let layout = node_layout::<K, V>(height)?;
    let Ok(block) = alloc.allocate(layout) else {
        return Err(AllocFailure::Refused { what: WHAT, layout });
    };
    let node = block.cast::<Leaf<K, V>>();
    // SAFETY: `block` is freshly allocated with `node_layout::<K, V>(height)` (at least `Leaf`'s
    // size and alignment); projecting the three disjoint header fields to `&mut MaybeUninit`
    // avoids reading uninit bytes and lets `OutRef` initialize them safely.
    let (len_slot, parent_idx_slot, parent_slot) = unsafe {
        let ptr = node.as_ptr();
        (
            &mut *(&raw mut (*ptr).len).cast::<MaybeUninit<u16>>(),
            &mut *(&raw mut (*ptr).parent_idx).cast::<MaybeUninit<u16>>(),
            &mut *(&raw mut (*ptr).parent).cast::<MaybeUninit<Option<Node<K, V>>>>(),
        )
    };
    OutRef::from_uninit(len_slot).write(0);
    OutRef::from_uninit(parent_idx_slot).write(0);
    OutRef::from_uninit(parent_slot).write(None);
    Ok(Node(node))
}

/// Frees `node`.
///
/// # Safety
/// The caller must own a live node allocated by `alloc` with the layout for `height`,
/// have moved or dropped its contents, and prevent further access to the node.
unsafe fn free_node<K, V, A: Allocator>(node: Node<K, V>, height: usize, alloc: &A) {
    // SAFETY: `node` was allocated from `alloc` by `new_node` with `height`'s layout.
    unsafe { alloc.deallocate(node.0.cast(), node_layout::<K, V>(height).expect("allocated B-tree node layout")) };
    #[cfg(test)]
    plant::after_free();
}

/// Finish repairing the path or advancing the cursor before calling the allocator.
/// A border repair can merge and pop an empty root at every level, detaching up to
/// `2 * MOST_HEIGHT + 1` nodes.
const MOST_DETACHED: usize = 2 * MOST_HEIGHT + 1;

struct Detached<K, V>(FixedVec<(Node<K, V>, usize), MOST_DETACHED>);

impl<K, V> Detached<K, V> {
    fn push(&mut self, node: Node<K, V>, height: usize) {
        assert!(self.0.push((node, height)).is_ok(), "detached more than one tree path");
    }

    fn drain(&mut self, alloc: &impl Allocator) {
        while let Some((node, height)) = self.0.pop() {
            // SAFETY: each detached node has no live entries or owned children,
            // belongs to this tree's allocator and is popped exactly once.
            unsafe { free_node(node, height, alloc) };
        }
    }

    fn free(&mut self, alloc: &impl Allocator) {
        // If cleanup unwinds after a free, finish the other detached nodes once.
        let mut guard = DropGuard::new(self, |dead: &mut Self| dead.drain(alloc));
        guard.drain(alloc);
        DropGuard::dismiss(guard);
    }
}

// Raw field accessors on `Node<K, V>` for `SpanMut` (`IterMut`, `RangeMut`) and `IntoIter`.
//
// `IterMut` and `RangeMut` may yield multiple `&'a mut V` references into the same node
// concurrently, so traversal and value projection MUST use raw field projections rather than
// constructing `&Leaf<K, V>` or `&mut Leaf<K, V>` covering other slots in `vals`.
impl<K, V> Node<K, V> {
    /// # Safety
    /// The node must be live with an initialized, readable length field.
    #[inline]
    unsafe fn raw_len(self) -> usize {
        // SAFETY: `self` points to a live node and `len` is initialized and never mutably aliased.
        usize::from(unsafe { (&raw const (*self.0.as_ptr()).len).read() })
    }

    /// # Safety
    /// The node must be live with initialized, readable parent and parent index fields.
    #[inline]
    unsafe fn raw_parent(self) -> Option<(Node<K, V>, usize)> {
        // SAFETY: `self` points to a live node and `parent`/`parent_idx` are initialized and
        // disjoint from `vals`.
        let (up, at) = unsafe {
            (
                (&raw const (*self.0.as_ptr()).parent).read(),
                (&raw const (*self.0.as_ptr()).parent_idx).read(),
            )
        };
        up.map(|up| (up, usize::from(at)))
    }

    /// # Safety
    /// The node must be a live internal node with an initialized, readable edge at `i <= len`.
    #[inline]
    unsafe fn raw_edge(self, i: usize) -> Node<K, V> {
        // SAFETY: `self` points to a live `Internal<K, V>` (`repr(C)` with `leaf` first) and
        // edge `i <= len` is initialized and disjoint from `vals`.
        unsafe { (&raw const (*self.0.as_ptr().cast::<Internal<K, V>>()).edges).cast::<Node<K, V>>().add(i).read() }
    }

    /// # Safety
    /// The key at `i < len` must remain initialized and shared for all of `'a`.
    #[inline]
    unsafe fn raw_key_ref<'a>(self, i: usize) -> &'a K {
        // SAFETY: `self` is live for `'a` and `keys[i]` (`i < len`) is initialized and read-only.
        unsafe { &*(&raw const (*self.0.as_ptr()).keys).cast::<K>().add(i) }
    }

    /// # Safety
    /// The value at `i < len` must be initialized and exclusively borrowed through
    /// the returned reference for all of `'a`.
    #[inline]
    unsafe fn raw_val_mut<'a>(self, i: usize) -> &'a mut V {
        // SAFETY: `self` is live for `'a`, `vals[i]` (`i < len`) is initialized, and the caller
        // guarantees unique access to slot `i`.
        unsafe { &mut *(&raw mut (*self.0.as_ptr()).vals).cast::<V>().add(i) }
    }

    /// # Safety
    /// The caller must own the initialized entry at `i < len` and treat both slots
    /// as moved out afterwards, even though the stored length is unchanged.
    #[inline]
    unsafe fn raw_read_entry(self, i: usize) -> (K, V) {
        // SAFETY: `self` is live and entry `i < len` is initialized; caller transfers ownership out.
        let key = unsafe { (&raw const (*self.0.as_ptr()).keys).cast::<K>().add(i).read() };
        // SAFETY: `self` is live and `vals[i]` (`i < len`) is initialized; ownership transfers out.
        let val = unsafe { (&raw const (*self.0.as_ptr()).vals).cast::<V>().add(i).read() };
        (key, val)
    }
}

/// Lifetime-scoped shared handle to a live node inside a [`BTreeMap`], keeping full allocation
/// provenance in `ptr` while proving liveness and immutability for `'a`.
struct NodeRef<'a, K, V> {
    ptr: Node<K, V>,
    height: usize,
    _borrow: PhantomData<&'a (K, V)>,
}

copy_tree_handle!(NodeRef<'_, K, V>);

impl<'a, K, V> NodeRef<'a, K, V> {
    #[inline]
    fn leaf(self) -> &'a Leaf<K, V> {
        // SAFETY: `NodeRef<'a>` is constructed only from a live tree borrowed for `'a`.
        unsafe { self.ptr.0.as_ref() }
    }

    #[inline]
    fn internal(self) -> &'a Internal<K, V> {
        debug_assert!(self.height > 0);
        // SAFETY: `self.height > 0` proves `self.ptr` was allocated as `Internal<K, V>` and is
        // immutably borrowed for `'a`.
        unsafe { self.ptr.0.cast::<Internal<K, V>>().as_ref() }
    }

    #[inline]
    fn child(self, i: usize) -> NodeRef<'a, K, V> {
        NodeRef { ptr: self.internal().edge(i), height: self.height - 1, _borrow: PhantomData }
    }

    #[inline]
    fn parent(self) -> Option<(NodeRef<'a, K, V>, usize)> {
        self.leaf()
            .parent()
            .map(|(up, idx)| (NodeRef { ptr: up, height: self.height + 1, _borrow: PhantomData }, idx))
    }

    fn first_gap(self) -> Gap<K, V> {
        let mut cur = self;
        while cur.height > 0 {
            cur = cur.child(0);
        }
        Gap { leaf: cur.ptr, idx: 0 }
    }

    fn last_gap(self) -> Gap<K, V> {
        let mut cur = self;
        while cur.height > 0 {
            let n = cur.leaf().len();
            cur = cur.child(n);
        }
        Gap { leaf: cur.ptr, idx: cur.leaf().len() }
    }

    /// The entry right after `gap`, climbing parent pointers as needed.
    fn next_kv(self, idx: usize) -> At<K, V> {
        let mut cur = self;
        let mut idx = idx;
        while idx == cur.leaf().len() {
            let Some((up, at)) = cur.parent() else {
                panic!("blaze_own::{WHAT}: an iteration passed the last entry: the keys' `Ord` is not a total order")
            };
            cur = up;
            idx = at;
        }
        At { node: cur.ptr, height: cur.height, idx }
    }

    /// The entry right before `gap`, climbing parent pointers as needed.
    fn prev_kv(self, idx: usize) -> At<K, V> {
        let mut cur = self;
        let mut idx = idx;
        while idx == 0 {
            let Some((up, at)) = cur.parent() else {
                panic!("blaze_own::{WHAT}: an iteration passed the first entry: the keys' `Ord` is not a total order")
            };
            cur = up;
            idx = at;
        }
        At { node: cur.ptr, height: cur.height, idx: idx - 1 }
    }

    /// The gap right after entry `idx` of `self`.
    fn gap_after(self, idx: usize) -> Gap<K, V> {
        if self.height == 0 {
            return Gap { leaf: self.ptr, idx: idx + 1 };
        }
        let mut cur = self.child(idx + 1);
        while cur.height > 0 {
            cur = cur.child(0);
        }
        Gap { leaf: cur.ptr, idx: 0 }
    }

    /// The gap right before entry `idx` of `self`.
    fn gap_before(self, idx: usize) -> Gap<K, V> {
        if self.height == 0 {
            return Gap { leaf: self.ptr, idx };
        }
        let mut cur = self.child(idx);
        while cur.height > 0 {
            let n = cur.leaf().len();
            cur = cur.child(n);
        }
        Gap { leaf: cur.ptr, idx: cur.leaf().len() }
    }

    /// The gap past every key below `key`, or (`or_equal`) not above it.
    fn seek<Q: Ord + ?Sized>(self, key: &Q, or_equal: bool) -> Gap<K, V>
    where
        K: Borrow<Q>,
    {
        let mut cur = self;
        loop {
            let i = cur.leaf().count_below(key, or_equal);
            if cur.height == 0 {
                return Gap { leaf: cur.ptr, idx: i };
            }
            cur = cur.child(i);
        }
    }

    /// `key` found, or the gap where it would go.
    fn search<Q: Ord + ?Sized>(self, key: &Q) -> Result<At<K, V>, Gap<K, V>>
    where
        K: Borrow<Q>,
    {
        let mut cur = self;
        loop {
            match cur.leaf().search(key) {
                Ok(idx) => return Ok(At { node: cur.ptr, height: cur.height, idx }),
                Err(idx) if cur.height == 0 => return Err(Gap { leaf: cur.ptr, idx }),
                Err(idx) => cur = cur.child(idx),
            }
        }
    }

    /// Visit this subtree in preorder, using the parent links as the traversal stack.
    fn node_lengths(self) -> impl Iterator<Item = usize> + 'a {
        core::iter::successors(Some(self), move |node| {
            if node.height > 0 {
                return Some(node.child(0));
            }
            let mut cur = *node;
            while cur.ptr != self.ptr {
                let (up, edge) = cur.parent().expect("non-root B-tree node has a parent");
                if edge < up.leaf().len() {
                    return Some(up.child(edge + 1));
                }
                cur = up;
            }
            None
        })
        .map(|node| node.leaf().len())
    }
}

/// Lifetime-scoped exclusive handle to a live node inside a [`BTreeMap`].
struct NodeMut<'a, K, V> {
    ptr: Node<K, V>,
    height: usize,
    _borrow: PhantomData<&'a mut (K, V)>,
}

impl<'a, K, V> NodeMut<'a, K, V> {
    #[inline]
    fn as_ref(&self) -> NodeRef<'_, K, V> {
        NodeRef { ptr: self.ptr, height: self.height, _borrow: PhantomData }
    }

    #[inline]
    fn leaf(&self) -> &Leaf<K, V> {
        self.as_ref().leaf()
    }

    #[inline]
    fn leaf_mut(&mut self) -> &mut Leaf<K, V> {
        // SAFETY: `NodeMut<'a>` has exclusive access to `self.ptr` for `'a`.
        unsafe { self.ptr.0.as_mut() }
    }

    #[inline]
    fn into_leaf_mut(mut self) -> &'a mut Leaf<K, V> {
        // SAFETY: `NodeMut<'a>` owns exclusive access to `self.ptr` for `'a`.
        unsafe { self.ptr.0.as_mut() }
    }

    #[inline]
    fn internal_mut(&mut self) -> &mut Internal<K, V> {
        debug_assert!(self.height > 0);
        // SAFETY: `self.height > 0` proves `self.ptr` is an `Internal<K, V>` exclusively borrowed.
        unsafe { self.ptr.0.cast::<Internal<K, V>>().as_mut() }
    }

    #[inline]
    fn into_child(self, i: usize) -> NodeMut<'a, K, V> {
        let ptr = self.as_ref().internal().edge(i);
        NodeMut { ptr, height: self.height - 1, _borrow: PhantomData }
    }

    #[inline]
    fn into_parent(self) -> Option<(NodeMut<'a, K, V>, usize)> {
        self.leaf()
            .parent()
            .map(|(up, idx)| (NodeMut { ptr: up, height: self.height + 1, _borrow: PhantomData }, idx))
    }

    /// Puts `(key, value)` in at `idx` of a node with room; for an internal node, `right` becomes
    /// edge `idx + 1`.
    fn fit(&mut self, idx: usize, key: K, value: V, right: Option<Node<K, V>>) {
        match right {
            None => self.leaf_mut().insert_kv(idx, key, value),
            Some(right_child) => {
                let ptr = self.ptr;
                self.internal_mut().fit_entry(ptr, idx, key, value, right_child);
            }
        }
    }

    /// Moves entries after `m` (and their edges) into empty `dst` and returns median `m`.
    fn split_into(&mut self, dst: &mut OwnedNode<K, V>, m: usize) -> (K, V) {
        if self.height == 0 {
            self.leaf_mut().split_kv_into(dst.leaf_mut(), m)
        } else {
            let dst_ptr = dst.ptr;
            self.internal_mut().split_into(dst_ptr, dst.internal_mut(), m)
        }
    }
}

/// An unattached, freshly allocated node owned exclusively until spliced into a tree or freed.
struct OwnedNode<K, V> {
    ptr: Node<K, V>,
    height: usize,
}

impl<K, V> OwnedNode<K, V> {
    fn new<A: Allocator>(height: usize, alloc: &A) -> Result<Self, AllocFailure> {
        Ok(Self { ptr: new_node(height, alloc)?, height })
    }

    #[inline]
    fn leaf_mut(&mut self) -> &mut Leaf<K, V> {
        // SAFETY: `OwnedNode` has sole unaliased ownership of `self.ptr`.
        unsafe { self.ptr.0.as_mut() }
    }

    #[inline]
    fn internal_mut(&mut self) -> &mut Internal<K, V> {
        debug_assert!(self.height > 0);
        // SAFETY: `OwnedNode` has sole unaliased ownership of `self.ptr` allocated as `Internal`.
        unsafe { self.ptr.0.cast::<Internal<K, V>>().as_mut() }
    }
}

/// An entry: entry `idx` of `node`, at `height`.
struct At<K, V> {
    node: Node<K, V>,
    height: usize,
    idx: usize,
}

copy_tree_handle!(At<K, V>);

/// A place between two entries in order: edge `idx` of a leaf. Each place has exactly one gap,
/// so two gaps are the same place exactly when they are equal.
struct Gap<K, V> {
    leaf: Node<K, V>,
    idx: usize,
}

copy_tree_handle!(Gap<K, V>);

impl<K, V> PartialEq for Gap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.leaf == other.leaf && self.idx == other.idx
    }
}

/// The gap right after `at` using raw field projections (never aliasing `vals`).
///
/// # Safety
/// `at` must identify an in-bounds position at the recorded height. For an internal
/// position, the path down the left edge of its right subtree must remain live.
unsafe fn gap_after_raw<K, V>(at: At<K, V>) -> Gap<K, V> {
    if at.height == 0 {
        return Gap { leaf: at.node, idx: at.idx + 1 };
    }
    // SAFETY: `at.height > 0` implies `at.node` is internal with edge `at.idx + 1` and all
    // descendants down to height 0 are internal.
    let mut node = unsafe { at.node.raw_edge(at.idx + 1) };
    for _ in 1..at.height {
        // SAFETY: every node above height 0 is internal with edge 0.
        node = unsafe { node.raw_edge(0) };
    }
    Gap { leaf: node, idx: 0 }
}

/// The gap right before `at` using raw field projections (never aliasing `vals`).
///
/// # Safety
/// `at` must identify an in-bounds position at the recorded height. For an internal
/// position, the path down the right edge of its left subtree must remain live.
unsafe fn gap_before_raw<K, V>(at: At<K, V>) -> Gap<K, V> {
    if at.height == 0 {
        return Gap { leaf: at.node, idx: at.idx };
    }
    // SAFETY: `at.height > 0` implies `at.node` is internal with edge `at.idx` and all
    // descendants down to height 0 are internal.
    let mut node = unsafe { at.node.raw_edge(at.idx) };
    for _ in 1..at.height {
        // SAFETY: `node` is a live internal node.
        let n = unsafe { node.raw_len() };
        // SAFETY: edge `n` of a live internal node is initialized.
        node = unsafe { node.raw_edge(n) };
    }
    // SAFETY: `node` is a live leaf of the tree.
    let idx = unsafe { node.raw_len() };
    Gap { leaf: node, idx }
}

/// The entries between two gaps in a shared borrow of a tree (`Iter`, `Range`).
struct SpanRef<'a, K, V> {
    front: Gap<K, V>,
    back: Gap<K, V>,
    _borrow: PhantomData<&'a (K, V)>,
}

copy_tree_handle!(SpanRef<'_, K, V>);

impl<'a, K, V> SpanRef<'a, K, V> {
    fn new(front: Gap<K, V>, back: Gap<K, V>) -> Self {
        Self { front, back, _borrow: PhantomData }
    }

    fn whole(root: NodeRef<'a, K, V>) -> Self {
        Self::new(root.first_gap(), root.last_gap())
    }

    #[inline]
    fn leaf_ref(&self, ptr: Node<K, V>) -> NodeRef<'a, K, V> {
        NodeRef { ptr, height: 0, _borrow: PhantomData }
    }

    #[inline]
    fn at_ref(&self, at: At<K, V>) -> NodeRef<'a, K, V> {
        NodeRef { ptr: at.node, height: at.height, _borrow: PhantomData }
    }

    fn next(&mut self) -> Option<(&'a K, &'a V)> {
        if self.front == self.back {
            return None;
        }
        let at = self.leaf_ref(self.front.leaf).next_kv(self.front.idx);
        let at_ref = self.at_ref(at);
        self.front = at_ref.gap_after(at.idx);
        Some(at_ref.leaf().key_val(at.idx))
    }

    fn next_back(&mut self) -> Option<(&'a K, &'a V)> {
        if self.front == self.back {
            return None;
        }
        let at = self.leaf_ref(self.back.leaf).prev_kv(self.back.idx);
        let at_ref = self.at_ref(at);
        self.back = at_ref.gap_before(at.idx);
        Some(at_ref.leaf().key_val(at.idx))
    }
}

/// The entries between two gaps in a mutable borrow of a tree (`IterMut`, `RangeMut`), using raw
/// field projections so concurrently live `&'a mut V` values in the same node never alias.
struct SpanMut<'a, K, V> {
    front: Gap<K, V>,
    back: Gap<K, V>,
    _borrow: PhantomData<(&'a K, &'a mut V)>,
}

impl<'a, K, V> SpanMut<'a, K, V> {
    fn new(front: Gap<K, V>, back: Gap<K, V>) -> Self {
        Self { front, back, _borrow: PhantomData }
    }

    fn next(&mut self) -> Option<(&'a K, &'a mut V)> {
        if self.front == self.back {
            return None;
        }
        let (mut node, mut idx, mut height) = (self.front.leaf, self.front.idx, 0);
        // SAFETY: `front != back` in a tree mutably borrowed for `'a`; raw field reads never alias `vals`.
        while idx == unsafe { node.raw_len() } {
            // SAFETY: every climbed node is live for `'a`.
            let Some((up, at)) = (unsafe { node.raw_parent() }) else {
                panic!("blaze_own::{WHAT}: an iteration passed the last entry: the keys' `Ord` is not a total order")
            };
            (node, idx, height) = (up, at, height + 1);
        }
        let at = At { node, height, idx };
        // SAFETY: `at` is a live entry of the tree borrowed for `'a`.
        self.front = unsafe { gap_after_raw(at) };
        // SAFETY: `front` advanced past `at` and never crosses `back`, so `(k, v)` is yielded uniquely.
        Some(unsafe { (at.node.raw_key_ref(at.idx), at.node.raw_val_mut(at.idx)) })
    }

    fn next_back(&mut self) -> Option<(&'a K, &'a mut V)> {
        if self.front == self.back {
            return None;
        }
        let (mut node, mut idx, mut height) = (self.back.leaf, self.back.idx, 0);
        while idx == 0 {
            // SAFETY: `front != back` in a tree mutably borrowed for `'a`; raw field reads never alias `vals`.
            let Some((up, at)) = (unsafe { node.raw_parent() }) else {
                panic!("blaze_own::{WHAT}: an iteration passed the first entry: the keys' `Ord` is not a total order")
            };
            (node, idx, height) = (up, at, height + 1);
        }
        let at = At { node, height, idx: idx - 1 };
        // SAFETY: `at` is a live entry of the tree borrowed for `'a`.
        self.back = unsafe { gap_before_raw(at) };
        // SAFETY: `back` retreated past `at` and never crosses `front`, so `(k, v)` is yielded uniquely.
        Some(unsafe { (at.node.raw_key_ref(at.idx), at.node.raw_val_mut(at.idx)) })
    }
}

/// The nodes one change pre-allocates before it moves anything; unconsumed spares are freed on drop.
struct Spares<'a, K, V, A: Allocator> {
    leaf: Option<OwnedNode<K, V>>,
    internals: FixedVec<OwnedNode<K, V>, MOST_NODES>,
    alloc: &'a A,
}

impl<'a, K, V, A: Allocator> Spares<'a, K, V, A> {
    /// A leaf (when `leaf`) and `internals` internal nodes, or none and why.
    fn make(leaf: bool, internals: usize, alloc: &'a A) -> Result<Self, AllocFailure> {
        assert!(internals <= MOST_NODES, "blaze_own::{WHAT}: a tree taller than {MOST_HEIGHT}");
        let mut made = Spares { leaf: None, internals: FixedVec::new(), alloc };
        if leaf {
            made.leaf = Some(OwnedNode::new(0, alloc)?);
        }
        for _ in 0..internals {
            let node = OwnedNode::new(1, alloc)?;
            let pushed = made.internals.push(node).is_ok();
            debug_assert!(pushed, "at most {MOST_NODES} internal nodes, checked above");
        }
        Ok(made)
    }

    fn take_leaf(&mut self) -> OwnedNode<K, V> {
        match self.leaf.take() {
            Some(leaf) => leaf,
            None => unreachable!("the leaves a change needs were counted before it"),
        }
    }

    fn take_internal(&mut self, height: usize) -> OwnedNode<K, V> {
        match self.internals.pop() {
            Some(mut node) => {
                node.height = height;
                node
            }
            None => unreachable!("the internal nodes a change needs were counted before it"),
        }
    }

    fn drain(&mut self) {
        if let Some(leaf) = self.leaf.take() {
            // SAFETY: unconsumed leaf spare was allocated from `self.alloc` and holds no entries.
            unsafe { free_node(leaf.ptr, 0, self.alloc) };
        }
        while let Some(node) = self.internals.pop() {
            // SAFETY: unconsumed internal spare was allocated from `self.alloc` with internal layout
            // and holds no entries.
            unsafe { free_node(node.ptr, 1, self.alloc) };
        }
    }
}

impl<K, V, A: Allocator> Drop for Spares<'_, K, V, A> {
    fn drop(&mut self) {
        // A refused allocation may leave several spares. Each is removed before its
        // deallocator runs, so an unwind can resume with exactly the remaining nodes.
        let mut guard = DropGuard::new(self, |spares: &mut Self| spares.drain());
        guard.drain();
        DropGuard::dismiss(guard);
    }
}

/// An owned root subtree under construction during [`clone_tree`]; drops all entries and frees
/// all nodes on error or panic unless released via [`OwnedSubtree::into_parts`].
struct OwnedSubtree<'a, K, V, A: Allocator> {
    root: Node<K, V>,
    height: usize,
    len: usize,
    alloc: &'a A,
}

impl<'a, K, V, A: Allocator> OwnedSubtree<'a, K, V, A> {
    fn new(root: Node<K, V>, height: usize, len: usize, alloc: &'a A) -> Self {
        Self { root, height, len, alloc }
    }

    fn into_parts(self) -> (Node<K, V>, usize) {
        let parts = (self.root, self.len);
        mem::forget(self);
        parts
    }
}

impl<K, V, A: Allocator> Drop for OwnedSubtree<'_, K, V, A> {
    fn drop(&mut self) {
        // SAFETY: `self.root` is an exclusively owned root allocated from `self.alloc` at
        // `self.height` holding `self.len` entries; `into_parts` forgets `self` so `drop`
        // runs only on error or unwind.
        drop(unsafe { IntoIter::from_root(Some(self.root), self.height, self.len, self.alloc) });
    }
}

/// Copies the subtree of `root` with `copy`, into nodes of `alloc`: the copy and its entries'
/// count. A failure or a panic in `copy` drops what was copied and frees its nodes.
fn clone_tree<K, V, K2, V2, B: Allocator>(
    root: NodeRef<'_, K, V>,
    alloc: &B,
    copy: &mut impl FnMut(&K, &V) -> Result<(K2, V2), AllocFailure>,
) -> Result<(Node<K2, V2>, usize), AllocFailure> {
    enum FrameState<'b, K2, V2, B: Allocator> {
        First,
        Child { dst: OwnedSubtree<'b, K2, V2, B>, next_i: usize, pending: (K2, V2) },
    }
    struct Frame<'a, 'b, K, V, K2, V2, B: Allocator> {
        src: NodeRef<'a, K, V>,
        state: FrameState<'b, K2, V2, B>,
    }
    let mut stack: FixedVec<Frame<'_, '_, K, V, K2, V2, B>, MOST_NODES> = FixedVec::new();
    let mut cur_src = root;
    loop {
        while cur_src.height > 0 {
            assert!(
                stack.push(Frame { src: cur_src, state: FrameState::First }).is_ok(),
                "blaze_own::{WHAT}: a tree taller than {MOST_HEIGHT}"
            );
            cur_src = cur_src.child(0);
        }
        let src_leaf = cur_src.leaf();
        let leaf_n = src_leaf.len();
        let mut leaf = OwnedNode::<K2, V2>::new(0, alloc)?;
        let leaf_guard = DropGuard::new(leaf.ptr, |ptr| {
            // SAFETY: `ptr` is a freshly allocated empty leaf from `alloc`; `keys_out`/`vals_out`
            // already dropped any partially initialized prefix on error or unwind.
            unsafe { free_node(ptr, 0, alloc) };
        });
        {
            let dst = leaf.leaf_mut();
            if let (Some(ks), Some(vs)) = (dst.keys.get_mut(..leaf_n), dst.vals.get_mut(..leaf_n)) {
                let mut keys_out = OutSlice::from_uninit_slice(ks);
                let mut vals_out = OutSlice::from_uninit_slice(vs);
                for (src_k, src_v) in src_leaf.keys_init().iter().zip(src_leaf.vals_init().iter()) {
                    let (key, value) = copy(src_k, src_v)?;
                    let k_ok = keys_out.push_init(key).is_ok();
                    let v_ok = vals_out.push_init(value).is_ok();
                    debug_assert!(k_ok && v_ok, "OutSlice capacity equals `leaf_n`");
                }
                debug_assert!(keys_out.is_full() && vals_out.is_full(), "all `leaf_n` leaf entries were initialized");
                let _ = keys_out.finish_prefix();
                let _ = vals_out.finish_prefix();
                dst.set_len(leaf_n);
            }
        }
        let mut child = OwnedSubtree::new(DropGuard::dismiss(leaf_guard), 0, leaf_n, alloc);
        loop {
            let Some(frame) = stack.pop() else {
                return Ok(child.into_parts());
            };
            let (dst, next_i) = match frame.state {
                FrameState::First => {
                    let mut node = OwnedNode::<K2, V2>::new(frame.src.height, alloc)?;
                    let (child_ptr, child_len) = child.into_parts();
                    let node_ptr = node.ptr;
                    node.internal_mut().set_edge(node_ptr, 0, child_ptr);
                    (OwnedSubtree::new(node_ptr, frame.src.height, child_len, alloc), 0)
                }
                FrameState::Child { dst, next_i, pending: (key, value) } => {
                    let (child_ptr, child_len) = child.into_parts();
                    let dst_h = dst.height;
                    let (dst_ptr, made) = dst.into_parts();
                    let mut dst_node = OwnedNode { ptr: dst_ptr, height: dst_h };
                    let dst_int = dst_node.internal_mut();
                    dst_int.leaf.push_kv(key, value);
                    dst_int.set_edge(dst_ptr, next_i + 1, child_ptr);
                    (OwnedSubtree::new(dst_ptr, dst_h, made + 1 + child_len, alloc), next_i + 1)
                }
            };
            let src_leaf = frame.src.leaf();
            if next_i < src_leaf.len() {
                let (src_k, src_v) = src_leaf.key_val(next_i);
                let pending = copy(src_k, src_v)?;
                assert!(
                    stack.push(Frame {
                        src: frame.src,
                        state: FrameState::Child { dst, next_i, pending },
                    }).is_ok(),
                    "blaze_own::{WHAT}: a tree taller than {MOST_HEIGHT}"
                );
                cur_src = frame.src.child(next_i + 1);
                break;
            }
            child = dst;
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The map.

/// A map ordered by key: a B-tree of nodes of up to 15 entries, keys and values in separate
/// columns (see the module docs).
pub struct BTreeMap<K, V, A: Allocator> {
    root: Option<Node<K, V>>,
    /// Edges from the root down to the leaves; 0 for an empty map.
    height: usize,
    len: usize,
    /// Taken by the drop, which hands it to the `IntoIter` that frees the nodes.
    alloc: ManuallyDrop<A>,
    _owns: PhantomData<(K, V)>,
}

// SAFETY: the map owns its keys, values and allocator, reached only through it.
unsafe impl<K: Send, V: Send, A: Allocator + Send> Send for BTreeMap<K, V, A> {}
// SAFETY: `&BTreeMap` gives only `&K`, `&V` and `&A`.
unsafe impl<K: Sync, V: Sync, A: Allocator + Sync> Sync for BTreeMap<K, V, A> {}

// BTreeMap and RawBTree borrow the same node layout. Only operations that allocate
// or release nodes need to know which map owns them.
macro_rules! btree_views {
    ($vis:vis) => {
        #[inline]
        fn root_ref(&self) -> Option<NodeRef<'_, K, V>> {
            self.root.map(|ptr| NodeRef { ptr, height: self.height, _borrow: PhantomData })
        }

        #[inline]
        fn node_ref(&self, ptr: Node<K, V>, height: usize) -> NodeRef<'_, K, V> {
            NodeRef { ptr, height, _borrow: PhantomData }
        }

        #[inline]
        fn node_mut(&mut self, ptr: Node<K, V>, height: usize) -> NodeMut<'_, K, V> {
            NodeMut { ptr, height, _borrow: PhantomData }
        }

        #[inline]
        $vis fn iter(&self) -> Iter<'_, K, V> {
            Iter { span: self.root_ref().map(SpanRef::whole), left: self.len }
        }

        #[inline]
        $vis fn iter_mut(&mut self) -> IterMut<'_, K, V> {
            let left = self.len;
            let span = self.root_ref().map(|r| SpanMut::new(r.first_gap(), r.last_gap()));
            IterMut { span, left }
        }

        #[inline]
        $vis fn keys(&self) -> Keys<'_, K, V> {
            Keys { inner: self.iter() }
        }

        #[inline]
        $vis fn values(&self) -> Values<'_, K, V> {
            Values { inner: self.iter() }
        }

        #[inline]
        $vis fn values_mut(&mut self) -> ValuesMut<'_, K, V> {
            ValuesMut { inner: self.iter_mut() }
        }

        #[inline]
        $vis fn first_key_value(&self) -> Option<(&K, &V)> {
            let gap = self.root_ref()?.first_gap();
            Some(self.node_ref(gap.leaf, 0).leaf().key_val(0))
        }

        #[inline]
        $vis fn last_key_value(&self) -> Option<(&K, &V)> {
            let gap = self.root_ref()?.last_gap();
            Some(self.node_ref(gap.leaf, 0).leaf().key_val(gap.idx - 1))
        }
    };
}

macro_rules! btree_lookup {
    ($vis:vis) => {
        #[inline]
        fn find<Q: Ord + ?Sized>(&self, key: &Q) -> Option<At<K, V>>
        where
            K: Borrow<Q>,
        {
            self.root_ref()?.search(key).ok()
        }

        #[inline]
        $vis fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&V>
        where
            K: Borrow<Q>,
        {
            let at = self.find(key)?;
            Some(self.node_ref(at.node, at.height).leaf().val_ref(at.idx))
        }

        #[inline]
        $vis fn get_key_value<Q: Ord + ?Sized>(&self, key: &Q) -> Option<(&K, &V)>
        where
            K: Borrow<Q>,
        {
            let at = self.find(key)?;
            Some(self.node_ref(at.node, at.height).leaf().key_val(at.idx))
        }

        #[inline]
        $vis fn get_mut<Q: Ord + ?Sized>(&mut self, key: &Q) -> Option<&mut V>
        where
            K: Borrow<Q>,
        {
            let at = self.find(key)?;
            Some(self.node_mut(at.node, at.height).into_leaf_mut().val_mut(at.idx))
        }

        #[inline]
        $vis fn contains_key<Q: Ord + ?Sized>(&self, key: &Q) -> bool
        where
            K: Borrow<Q>,
        {
            self.find(key).is_some()
        }
    };
}

impl<K, V, A: Allocator> BTreeMap<K, V, A> {
    /// Empty in `alloc`; nothing is allocated until the first insert.
    pub const fn new_in(alloc: A) -> BTreeMap<K, V, A> {
        BTreeMap { root: None, height: 0, len: 0, alloc: ManuallyDrop::new(alloc), _owns: PhantomData }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    btree_views!(pub);

    /// The first entry, taken out.
    pub fn pop_first(#[blaze::consumes] &mut self) -> Option<(K, V)> {
        let gap = self.root_ref()?.first_gap();
        Some(self.remove_at(At { node: gap.leaf, height: 0, idx: 0 }))
    }

    /// The last entry, taken out.
    pub fn pop_last(#[blaze::consumes] &mut self) -> Option<(K, V)> {
        let gap = self.root_ref()?.last_gap();
        Some(self.remove_at(At { node: gap.leaf, height: 0, idx: gap.idx - 1 }))
    }

    /// Drops every entry and frees every node; a panicking drop drops the rest.
    pub fn clear(&mut self) {
        let (root, height, len) = (self.root.take(), mem::take(&mut self.height), mem::take(&mut self.len));
        // SAFETY: the nodes belonged exclusively to `self` and were allocated from `self.alloc`.
        drop(unsafe { IntoIter::from_root(root, height, len, &*self.alloc) });
    }

    /// A copy of every entry, made with `copy`, in a map over `alloc`.
    fn copy_into<K2, V2, B: Allocator>(
        &self,
        alloc: B,
        mut copy: impl FnMut(&K, &V) -> Result<(K2, V2), AllocFailure>,
    ) -> Result<BTreeMap<K2, V2, B>, AllocFailure> {
        let mut out = BTreeMap::new_in(alloc);
        if let Some(root) = self.root_ref() {
            let (copied, len) = clone_tree(root, &*out.alloc, &mut copy)?;
            (out.root, out.height, out.len) = (Some(copied), self.height, len);
        }
        Ok(out)
    }

    /// A deep copy in another allocator, of the same shape: each key and value copied with
    /// [`CloneIn`] into `alloc` too. A refusal drops what was copied.
    pub fn try_clone_in<B: Allocator + Clone>(&self, alloc: B) -> Result<BTreeMap<K::In, V::In, B>, AllocFailure>
    where
        K: CloneIn<B>,
        V: CloneIn<B>,
    {
        let each = alloc.clone();
        self.copy_into(alloc, |k, v| Ok((k.try_clone_in(each.clone())?, v.try_clone_in(each.clone())?)))
    }

    /// [`BTreeMap::try_clone_in`], panicking with the [`AllocFailure`].
    #[track_caller]
    pub fn clone_in<B: Allocator + Clone>(&self, alloc: B) -> BTreeMap<K::In, V::In, B>
    where
        K: CloneIn<B>,
        V: CloneIn<B>,
    {
        match self.try_clone_in(alloc) {
            Ok(copy) => copy,
            Err(failure) => fail(failure),
        }
    }

    /// Detaches the root when it holds 0 entries, promoting its single child if internal.
    fn pop_empty_root(&mut self, dead: &mut Detached<K, V>) {
        let Some(root) = self.root else { return };
        let old_height = self.height;
        debug_assert_eq!(self.node_ref(root, old_height).leaf().len(), 0);
        if old_height == 0 {
            (self.root, self.height) = (None, 0);
        } else {
            let child = self.node_ref(root, old_height).internal().edge(0);
            self.node_mut(child, old_height - 1).leaf_mut().orphan();
            (self.root, self.height) = (Some(child), old_height - 1);
        }
        dead.push(root, old_height);
    }

    /// Takes the entry at `at` out and restores the least fill before freeing nodes.
    fn remove_at(&mut self, at: At<K, V>) -> (K, V) {
        let (leaf, entry) = if at.height == 0 {
            let entry = self.node_mut(at.node, 0).leaf_mut().remove_kv(at.idx);
            (at.node, entry)
        } else {
            let gap = self.node_ref(at.node, at.height).gap_before(at.idx);
            let mut at_ptr = at.node;
            let mut leaf_ptr = gap.leaf;
            debug_assert_ne!(at_ptr, leaf_ptr);
            // SAFETY: `at.height > 0` and `gap.leaf` is at height 0, so they are distinct live
            // nodes owned exclusively by `self`.
            let (at_leaf, pred_leaf) = unsafe { (at_ptr.0.as_mut(), leaf_ptr.0.as_mut()) };
            at_leaf.swap_entry_with(at.idx, pred_leaf, gap.idx - 1);
            let entry = pred_leaf.remove_kv(gap.idx - 1);
            (gap.leaf, entry)
        };
        self.len -= 1;
        let mut dead = Detached(FixedVec::new());
        self.rebalance(leaf, &mut dead);
        dead.free(&*self.alloc);
        entry
    }

    /// From a leaf that lost an entry up: a node under the least fill borrows from a sibling
    /// that has one to spare, else merges with one, which takes an entry from its parent; the
    /// root goes when it empties.
    fn rebalance(&mut self, leaf: Node<K, V>, dead: &mut Detached<K, V>) {
        let mut cur_ptr = leaf;
        let mut height = 0usize;
        loop {
            let (n, parent) = {
                let r = self.node_ref(cur_ptr, height);
                (r.leaf().len(), r.leaf().parent())
            };
            let Some((up_ptr, at)) = parent else {
                if n == 0 {
                    self.pop_empty_root(dead);
                }
                return;
            };
            if n >= MIN {
                return;
            }
            let (can_borrow_left, can_borrow_right) = {
                let up_ref = self.node_ref(up_ptr, height + 1);
                (
                    at > 0 && up_ref.child(at - 1).leaf().len() > MIN,
                    at < up_ref.leaf().len() && up_ref.child(at + 1).leaf().len() > MIN,
                )
            };
            if can_borrow_left {
                self.node_mut(up_ptr, height + 1).internal_mut().rotate_right(at - 1, height);
                return;
            }
            if can_borrow_right {
                self.node_mut(up_ptr, height + 1).internal_mut().rotate_left(at, height);
                return;
            }
            let merge_at = if at > 0 { at - 1 } else { at };
            let mut up_node = NodeMut { ptr: up_ptr, height: height + 1, _borrow: PhantomData };
            up_node.internal_mut().merge(up_ptr, merge_at, height, dead);
            #[cfg(test)]
            {
                self.len -= plant::take_lost();
            }
            (cur_ptr, height) = (up_ptr, height + 1);
        }
    }

    /// Detaches roots left with no entries: an internal one gives way to its only child.
    fn drop_empty_roots(&mut self, dead: &mut Detached<K, V>) {
        while let Some(root) = self.root {
            if self.node_ref(root, self.height).leaf().len() != 0 {
                break;
            }
            self.pop_empty_root(dead);
        }
    }

    /// After a cut that left the right border's nodes with any number of entries: from the root
    /// down, each border child takes from or merges with its left sibling until it holds more
    /// than the least fill, so a merge below it leaves it at the least fill or more.
    fn fix_right_border(&mut self, dead: &mut Detached<K, V>) {
        self.drop_empty_roots(dead);
        let Some(mut cur_ptr) = self.root else { return };
        let mut height = self.height;
        while height > 0 {
            let cur_ref = self.node_ref(cur_ptr, height);
            let n = cur_ref.leaf().len();
            let mut child_ptr = cur_ref.internal().edge(n);
            let c = cur_ref.child(n).leaf().len();
            if c <= MIN {
                let sibling_ptr = cur_ref.internal().edge(n - 1);
                let sib_len = cur_ref.child(n - 1).leaf().len();
                if sib_len + c < CAPACITY {
                    let mut cur_node = NodeMut { ptr: cur_ptr, height, _borrow: PhantomData };
                    cur_node.internal_mut().merge(cur_ptr, n - 1, height - 1, dead);
                    child_ptr = sibling_ptr;
                    if self.node_ref(cur_ptr, height).leaf().len() == 0 {
                        self.pop_empty_root(dead);
                    }
                } else {
                    let mut cur_node = NodeMut { ptr: cur_ptr, height, _borrow: PhantomData };
                    let cur_int = cur_node.internal_mut();
                    for _ in c..=MIN {
                        cur_int.rotate_right(n - 1, height - 1);
                    }
                }
            }
            (cur_ptr, height) = (child_ptr, height - 1);
        }
    }

    /// [`BTreeMap::fix_right_border`], mirrored: the left border, taking from right siblings.
    fn fix_left_border(&mut self, dead: &mut Detached<K, V>) {
        self.drop_empty_roots(dead);
        let Some(mut cur_ptr) = self.root else { return };
        let mut height = self.height;
        while height > 0 {
            let cur_ref = self.node_ref(cur_ptr, height);
            let child_ptr = cur_ref.internal().edge(0);
            let c = cur_ref.child(0).leaf().len();
            if c <= MIN {
                let sib_len = cur_ref.child(1).leaf().len();
                if c + sib_len < CAPACITY {
                    let mut cur_node = NodeMut { ptr: cur_ptr, height, _borrow: PhantomData };
                    cur_node.internal_mut().merge(cur_ptr, 0, height - 1, dead);
                    if self.node_ref(cur_ptr, height).leaf().len() == 0 {
                        self.pop_empty_root(dead);
                    }
                } else {
                    let mut cur_node = NodeMut { ptr: cur_ptr, height, _borrow: PhantomData };
                    let cur_int = cur_node.internal_mut();
                    for _ in c..=MIN {
                        cur_int.rotate_left(0, height - 1);
                    }
                }
            }
            (cur_ptr, height) = (child_ptr, height - 1);
        }
    }
}

impl<K: Ord, V, A: Allocator> BTreeMap<K, V, A> {
    btree_lookup!(pub);

    /// The value under `key`; on a miss, `make(key)` gives the owned key and its value, put in
    /// where the one search left off. So the owned key is made only on a miss, where
    /// `map.entry(key.to_owned())` makes it on every hit.
    ///
    /// # Panics
    ///
    /// When `make` gives a key not equal to `key` (it would sit out of order), or there is no
    /// memory.
    #[track_caller]
    pub fn get_or_insert_with<Q: Ord + ?Sized>(&mut self, key: &Q, make: impl FnOnce(&Q) -> (K, V)) -> &mut V
    where
        K: Borrow<Q>,
    {
        match self.try_get_or_insert_with(key, make) {
            Ok(value) => value,
            Err(refused) => fail(refused.why),
        }
    }

    /// [`BTreeMap::get_or_insert_with`], or the made pair handed back when a node could not be
    /// had, with the map as it was.
    ///
    /// # Panics
    ///
    /// When `make` gives a key not equal to `key`.
    #[track_caller]
    pub fn try_get_or_insert_with<Q: Ord + ?Sized>(
        &mut self,
        key: &Q,
        make: impl FnOnce(&Q) -> (K, V),
    ) -> Result<&mut V, Refused<(K, V)>>
    where
        K: Borrow<Q>,
    {
        let found = match self.root_ref() {
            None => Err(None),
            Some(root) => match root.search(key) {
                Ok(at) => Ok(at),
                Err(gap) => Err(Some(gap)),
            },
        };
        match found {
            Ok(at) => Ok(self.node_mut(at.node, at.height).into_leaf_mut().val_mut(at.idx)),
            Err(gap) => {
                let (owned, value) = make(key);
                if owned.borrow().cmp(key) != Ordering::Equal {
                    panic!("BTreeMap::get_or_insert_with: `make` gave a key not equal to the one looked up");
                }
                // The gap is where any key equal to `key` goes, and nothing changed the map since.
                VacantEntry { key: owned, gap, map: self }.try_insert(value)
            }
        }
    }

    /// The entry for `key`, there or not.
    pub fn entry(#[blaze::consumes] &mut self, key: K) -> Entry<'_, K, V, A> {
        let Some(root) = self.root_ref() else {
            return Entry::Vacant(VacantEntry { key, gap: None, map: self });
        };
        match root.search(&key) {
            Ok(at) => Entry::Occupied(OccupiedEntry { at, map: self }),
            Err(gap) => Entry::Vacant(VacantEntry { key, gap: Some(gap), map: self }),
        }
    }

    /// Puts `value` under `key`, giving back the value it replaced (the key already there is
    /// kept); or, when a node could not be had, the pair, with the map as it was.
    pub fn try_insert(#[blaze::consumes] &mut self, key: K, #[blaze::consumes] value: V) -> Result<Option<V>, Refused<(K, V)>> {
        match self.entry(key) {
            Entry::Occupied(mut there) => Ok(Some(there.insert(value))),
            Entry::Vacant(free) => free.try_insert(value).map(|_| None),
        }
    }

    /// [`BTreeMap::try_insert`], panicking with the [`AllocFailure`].
    #[track_caller]
    pub fn insert(#[blaze::consumes] &mut self, key: K, #[blaze::consumes] value: V) -> Option<V> {
        match self.try_insert(key, value) {
            Ok(old) => old,
            Err(refused) => fail(refused.why),
        }
    }

    pub fn remove<Q: Ord + ?Sized>(#[blaze::consumes] &mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        self.remove_entry(key).map(|(_, value)| value)
    }

    pub fn remove_entry<Q: Ord + ?Sized>(#[blaze::consumes] &mut self, key: &Q) -> Option<(K, V)>
    where
        K: Borrow<Q>,
    {
        let at = self.find(key)?;
        Some(self.remove_at(at))
    }

    /// The bounding gaps of `range`; panics, as std's does, on a range whose start is past its
    /// end or that starts and ends at one excluded key.
    fn range_gaps<Q: Ord + ?Sized, R: RangeBounds<Q>>(&self, range: &R) -> Option<(Gap<K, V>, Gap<K, V>)>
    where
        K: Borrow<Q>,
    {
        let (start, end) = (range.start_bound(), range.end_bound());
        if let (Bound::Included(s) | Bound::Excluded(s), Bound::Included(e) | Bound::Excluded(e)) = (start, end) {
            match s.cmp(e) {
                Ordering::Greater => panic!("blaze_own::{WHAT}::range: the range starts after it ends"),
                Ordering::Equal if matches!((start, end), (Bound::Excluded(_), Bound::Excluded(_))) => {
                    panic!("blaze_own::{WHAT}::range: the range starts and ends at one key, excluded")
                }
                Ordering::Less | Ordering::Equal => {}
            }
        }
        let root = self.root_ref()?;
        let front = match start {
            Bound::Included(s) => root.seek(s, false),
            Bound::Excluded(s) => root.seek(s, true),
            Bound::Unbounded => root.first_gap(),
        };
        let back = match end {
            Bound::Included(e) => root.seek(e, true),
            Bound::Excluded(e) => root.seek(e, false),
            Bound::Unbounded => root.last_gap(),
        };
        Some((front, back))
    }

    pub fn range<Q: Ord + ?Sized, R: RangeBounds<Q>>(&self, range: R) -> Range<'_, K, V>
    where
        K: Borrow<Q>,
    {
        Range { span: self.range_gaps(&range).map(|(front, back)| SpanRef::new(front, back)) }
    }

    pub fn range_mut<Q: Ord + ?Sized, R: RangeBounds<Q>>(&mut self, range: R) -> RangeMut<'_, K, V>
    where
        K: Borrow<Q>,
    {
        RangeMut { span: self.range_gaps(&range).map(|(front, back)| SpanMut::new(front, back)) }
    }

    /// Keeps the entries `keep` says to, in order. A panic in `keep` or in a dropped value's
    /// drop leaves the map holding the entries not yet taken out.
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        let Some(root) = self.root_ref() else { return };
        let mut gap = root.first_gap();
        // Entries after `gap`, each looked at once.
        let mut after = self.len;
        while after > 0 {
            after -= 1;
            let at = self.node_ref(gap.leaf, 0).next_kv(gap.idx);
            let (k, v) = self.node_mut(at.node, at.height).into_leaf_mut().entry_mut(at.idx);
            if keep(k, v) {
                gap = self.node_ref(at.node, at.height).gap_after(at.idx);
                continue;
            }
            let (key, value) = self.remove_at(at);
            drop(value);
            let Some(root) = self.root_ref() else { return };
            // The rebalance moved entries: the rest follow the gap where the key was.
            gap = root.seek(&key, false);
        }
    }

    /// Moves every entry of `other` into this map; an entry of `other` replaces the value of one
    /// here with its key. `other` is left empty. Panics, as `insert` does, when a node cannot be
    /// had: the entries not yet moved are dropped.
    pub fn append<B: Allocator>(&mut self, other: &mut BTreeMap<K, V, B>) {
        let (root, height, len) = (other.root.take(), mem::take(&mut other.height), mem::take(&mut other.len));
        // SAFETY: the nodes belonged exclusively to `other` and were allocated from `other.alloc`.
        let theirs = unsafe { IntoIter::from_root(root, height, len, &*other.alloc) };
        for (key, value) in theirs {
            self.insert(key, value);
        }
    }

    /// The entries from `key` on, moved into a new map over a clone of this map's allocator,
    /// which frees the nodes it is given (`AllocatorClone`). Cuts one node per level and counts
    /// until one side runs out; the nodes the cut makes are made first, so a refusal leaves
    /// the map as it was, and the comparisons run before anything moves.
    pub fn try_split_off<Q: Ord + ?Sized>(&mut self, key: &Q) -> Result<BTreeMap<K, V, A>, AllocFailure>
    where
        K: Borrow<Q>,
        A: AllocatorClone,
    {
        let mut right = BTreeMap::new_in((*self.alloc).clone());
        let Some(root) = self.root_ref() else { return Ok(right) };
        // The cut's place on each level, from the root down.
        let mut cuts: FixedVec<usize, MOST_NODES> = FixedVec::new();
        let mut cur = root;
        loop {
            let i = cur.leaf().count_below(key, false);
            let pushed = cuts.push(i).is_ok();
            debug_assert!(pushed, "a tree is at most {MOST_HEIGHT} high");
            if cur.height == 0 {
                break;
            }
            cur = cur.child(i);
        }
        let root_ptr = root.ptr;
        let mut spares = Spares::make(true, self.height, &*self.alloc)?;
        let mut left_node: NodeMut<'_, K, V> = NodeMut { ptr: root_ptr, height: self.height, _borrow: PhantomData };
        let mut above: Option<(Node<K, V>, usize)> = None;
        let mut top: Option<Node<K, V>> = None;
        for (level, &i) in cuts.iter().enumerate() {
            let height = self.height - level;
            let mut new = if height == 0 { spares.take_leaf() } else { spares.take_internal(height) };
            let new_ptr = new.ptr;
            if height == 0 {
                left_node.leaf_mut().move_suffix_to(i, new.leaf_mut());
            } else {
                let left_int = left_node.internal_mut();
                let n = left_int.leaf.len();
                let moved = n - i;
                let new_int = new.internal_mut();
                left_int.leaf.move_suffix_to(i, &mut new_int.leaf);
                left_int.copy_edges_to(i + 1, new_int, 1, moved);
                if moved > 0 {
                    new_int.adopt(new_ptr, 1, moved);
                }
            }
            match above {
                Some((up_ptr, up_h)) => {
                    let mut up = NodeMut { ptr: up_ptr, height: up_h, _borrow: PhantomData };
                    up.internal_mut().set_edge(up_ptr, 0, new_ptr);
                }
                None => top = Some(new_ptr),
            }
            above = Some((new_ptr, height));
            if height > 0 {
                left_node = left_node.into_child(i);
            }
        }
        (right.root, right.height) = (top, self.height);
        // Splitting off successive small prefixes must not rescan the entire suffix.
        // Both trees still have their cut spine, even when one has no entries.
        let moved = {
            let mut left_nodes = self.root_ref().expect("left cut root").node_lengths();
            let mut right_nodes = right.root_ref().expect("right cut root").node_lengths();
            let (mut left_len, mut right_len) = (0, 0);
            loop {
                let Some(l) = left_nodes.next() else { break self.len - left_len };
                let Some(r) = right_nodes.next() else { break right_len };
                left_len += l;
                right_len += r;
            }
        };
        right.len = moved;
        self.len -= moved;
        drop(spares);
        let mut dead_self = Detached(FixedVec::new());
        let mut dead_right = Detached(FixedVec::new());
        self.fix_right_border(&mut dead_self);
        #[cfg(test)]
        {
            self.len -= plant::take_lost();
        }
        right.fix_left_border(&mut dead_right);
        #[cfg(test)]
        {
            right.len -= plant::take_lost();
        }
        {
            let free_right = DropGuard::new(dead_right, |mut dead: Detached<K, V>| {
                dead.free(&*right.alloc);
            });
            dead_self.free(&*self.alloc);
            drop(free_right);
        }
        Ok(right)
    }

    /// [`BTreeMap::try_split_off`], panicking with the [`AllocFailure`].
    #[track_caller]
    pub fn split_off<Q: Ord + ?Sized>(&mut self, key: &Q) -> BTreeMap<K, V, A>
    where
        K: Borrow<Q>,
        A: AllocatorClone,
    {
        match self.try_split_off(key) {
            Ok(right) => right,
            Err(failure) => fail(failure),
        }
    }

    /// Puts `(key, value)` in the empty map.
    fn try_insert_first(&mut self, key: K, value: V) -> Result<At<K, V>, Refused<(K, V)>> {
        let mut leaf = match OwnedNode::<K, V>::new(0, &*self.alloc) {
            Ok(leaf) => leaf,
            Err(why) => return Err(Refused { value: (key, value), why }),
        };
        leaf.leaf_mut().push_kv(key, value);
        let ptr = leaf.ptr;
        (self.root, self.height, self.len) = (Some(ptr), 0, 1);
        Ok(At { node: ptr, height: 0, idx: 0 })
    }

    /// Puts `(key, value)` in at `idx` of `leaf`, splitting full nodes on the way up: where the
    /// entry ended up, or the pair back when the nodes the splits need could not be had (made
    /// before anything moves, so the map is as it was).
    fn insert_at(&mut self, leaf: Node<K, V>, idx: usize, key: K, value: V) -> Result<At<K, V>, Refused<(K, V)>> {
        // Count the splits: every full node from the leaf up, and a new root when all are.
        let (mut splits_leaf, mut internals) = (false, 0usize);
        let mut probe = self.node_ref(leaf, 0);
        while probe.leaf().len() == CAPACITY {
            if probe.height == 0 {
                splits_leaf = true;
            } else {
                internals += 1;
            }
            match probe.parent() {
                Some((up, _)) => probe = up,
                None => {
                    internals += 1;
                    break;
                }
            }
        }
        let mut spares = match Spares::make(splits_leaf, internals, &*self.alloc) {
            Ok(spares) => spares,
            Err(why) => return Err(Refused { value: (key, value), why }),
        };
        let mut cur = NodeMut { ptr: leaf, height: 0, _borrow: PhantomData };
        let mut idx = idx;
        let (mut key, mut value, mut right) = (key, value, None);
        // Where the new entry went, once it is in a node and not the median going up.
        let mut landed: Option<At<K, V>> = None;
        let at = loop {
            if cur.leaf().len() < CAPACITY {
                cur.fit(idx, key, value, right);
                break landed.unwrap_or(At { node: cur.ptr, height: cur.height, idx });
            }
            let height = cur.height;
            let mut new = if height == 0 { spares.take_leaf() } else { spares.take_internal(height) };
            let new_ptr = new.ptr;
            let median = if idx < B - 1 {
                let median = cur.split_into(&mut new, B - 2);
                cur.fit(idx, key, value, right);
                if landed.is_none() {
                    landed = Some(At { node: cur.ptr, height, idx });
                }
                median
            } else if idx == B - 1 {
                if height == 0 {
                    cur.leaf_mut().move_suffix_to(B - 1, new.leaf_mut());
                } else {
                    let cur_int = cur.internal_mut();
                    let new_int = new.internal_mut();
                    cur_int.leaf.move_suffix_to(B - 1, &mut new_int.leaf);
                    if let Some(right_child) = right {
                        new_int.write_edge_slot(0, right_child);
                        cur_int.copy_edges_to(B, new_int, 1, B);
                        new_int.adopt(new_ptr, 0, B);
                    }
                }
                (key, value)
            } else {
                let median = cur.split_into(&mut new, B - 1);
                let mut new_mut = NodeMut { ptr: new_ptr, height, _borrow: PhantomData };
                new_mut.fit(idx - B, key, value, right);
                if landed.is_none() {
                    landed = Some(At { node: new_ptr, height, idx: idx - B });
                }
                median
            };
            let cur_ptr = cur.ptr;
            match cur.into_parent() {
                Some((up, at)) => {
                    cur = up;
                    idx = at;
                    (key, value) = median;
                    right = Some(new_ptr);
                }
                None => {
                    let new_height = self.height + 1;
                    let mut root = spares.take_internal(new_height);
                    let root_ptr = root.ptr;
                    let root_int = root.internal_mut();
                    root_int.set_edge(root_ptr, 0, cur_ptr);
                    root_int.fit_entry(root_ptr, 0, median.0, median.1, new_ptr);
                    (self.root, self.height) = (Some(root_ptr), new_height);
                    break landed.unwrap_or(At { node: root_ptr, height: new_height, idx: 0 });
                }
            }
        };
        self.len += 1;
        drop(spares);
        Ok(at)
    }
}

// SAFETY: `PhantomData<(K, V)>` records ownership for drop checking. The destructor
// only moves keys and values into drop glue and never follows borrowed data itself.
unsafe impl<#[may_dangle] K, #[may_dangle] V, A: Allocator> Drop for BTreeMap<K, V, A> {
    fn drop(&mut self) {
        // SAFETY: the allocator is taken once, here, and the map is not used after.
        let alloc = unsafe { ManuallyDrop::take(&mut self.alloc) };
        // SAFETY: the nodes belonged exclusively to `self` and were allocated from `alloc`.
        drop(unsafe { IntoIter::from_root(self.root.take(), self.height, self.len, alloc) });
    }
}

impl<K: Clone, V: Clone, A: Allocator + Clone> Clone for BTreeMap<K, V, A> {
    /// Allocates from the collection's own allocator: prefer `clone_in`. Of the same shape.
    fn clone(&self) -> BTreeMap<K, V, A> {
        match self.copy_into((*self.alloc).clone(), |k, v| Ok((k.clone(), v.clone()))) {
            Ok(copy) => copy,
            Err(failure) => fail(failure),
        }
    }
}

impl<K: fmt::Debug, V: fmt::Debug, A: Allocator> fmt::Debug for BTreeMap<K, V, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<K: PartialEq, V: PartialEq, A: Allocator, B: Allocator> PartialEq<BTreeMap<K, V, B>> for BTreeMap<K, V, A> {
    fn eq(&self, other: &BTreeMap<K, V, B>) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<K: Eq, V: Eq, A: Allocator> Eq for BTreeMap<K, V, A> {}

impl<K: PartialOrd, V: PartialOrd, A: Allocator> PartialOrd for BTreeMap<K, V, A> {
    fn partial_cmp(&self, other: &BTreeMap<K, V, A>) -> Option<Ordering> {
        self.iter().partial_cmp(other.iter())
    }
}

impl<K: Ord, V: Ord, A: Allocator> Ord for BTreeMap<K, V, A> {
    fn cmp(&self, other: &BTreeMap<K, V, A>) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

impl<K: Hash, V: Hash, A: Allocator> Hash for BTreeMap<K, V, A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_usize(self.len);
        for (k, v) in self.iter() {
            k.hash(state);
            v.hash(state);
        }
    }
}

impl<K: Borrow<Q> + Ord, Q: Ord + ?Sized, V, A: Allocator> Index<&Q> for BTreeMap<K, V, A> {
    type Output = V;

    #[track_caller]
    fn index(&self, key: &Q) -> &V {
        match self.get(key) {
            Some(value) => value,
            None => panic!("blaze_own::{WHAT}: no entry for the key indexed"),
        }
    }
}

impl<K: Ord, V, A: Allocator> Extend<(K, V)> for BTreeMap<K, V, A> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, iter: I) {
        for (key, value) in iter {
            self.insert(key, value);
        }
    }
}

impl<'a, K, V, A: Allocator> IntoIterator for &'a BTreeMap<K, V, A> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    fn into_iter(self) -> Iter<'a, K, V> {
        self.iter()
    }
}

impl<'a, K, V, A: Allocator> IntoIterator for &'a mut BTreeMap<K, V, A> {
    type Item = (&'a K, &'a mut V);
    type IntoIter = IterMut<'a, K, V>;

    fn into_iter(self) -> IterMut<'a, K, V> {
        self.iter_mut()
    }
}

impl<K, V, A: Allocator> IntoIterator for BTreeMap<K, V, A> {
    type Item = (K, V);
    type IntoIter = IntoIter<K, V, A>;

    fn into_iter(self) -> IntoIter<K, V, A> {
        let mut map = ManuallyDrop::new(self);
        // SAFETY: the allocator is taken once and the map is never dropped.
        let alloc = unsafe { ManuallyDrop::take(&mut map.alloc) };
        // SAFETY: the nodes belonged exclusively to `map` and were allocated from `alloc`.
        unsafe { IntoIter::from_root(map.root, map.height, map.len, alloc) }
    }
}

// ---------------------------------------------------------------------------------------------
// Entries.

/// An entry of a map, there or not.
pub enum Entry<'a, K, V, A: Allocator> {
    Vacant(VacantEntry<'a, K, V, A>),
    Occupied(OccupiedEntry<'a, K, V, A>),
}

/// A key not in the map, and where it would go.
pub struct VacantEntry<'a, K, V, A: Allocator> {
    key: K,
    /// `None` when the map is empty.
    gap: Option<Gap<K, V>>,
    map: &'a mut BTreeMap<K, V, A>,
}

/// An entry in the map.
pub struct OccupiedEntry<'a, K, V, A: Allocator> {
    at: At<K, V>,
    map: &'a mut BTreeMap<K, V, A>,
}

impl<'a, K: Ord, V, A: Allocator> Entry<'a, K, V, A> {
    pub fn key(&self) -> &K {
        match self {
            Entry::Vacant(free) => &free.key,
            Entry::Occupied(there) => there.key(),
        }
    }

    #[track_caller]
    pub fn or_insert(self, value: V) -> &'a mut V {
        match self {
            Entry::Vacant(free) => free.insert(value),
            Entry::Occupied(there) => there.into_mut(),
        }
    }

    #[track_caller]
    pub fn or_insert_with(self, make: impl FnOnce() -> V) -> &'a mut V {
        match self {
            Entry::Vacant(free) => free.insert(make()),
            Entry::Occupied(there) => there.into_mut(),
        }
    }

    #[track_caller]
    pub fn or_insert_with_key(self, make: impl FnOnce(&K) -> V) -> &'a mut V {
        match self {
            Entry::Vacant(free) => {
                let value = make(&free.key);
                free.insert(value)
            }
            Entry::Occupied(there) => there.into_mut(),
        }
    }

    #[track_caller]
    pub fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }

    pub fn and_modify(self, change: impl FnOnce(&mut V)) -> Entry<'a, K, V, A> {
        match self {
            Entry::Occupied(mut there) => {
                change(there.get_mut());
                Entry::Occupied(there)
            }
            Entry::Vacant(free) => Entry::Vacant(free),
        }
    }
}

impl<'a, K: Ord, V, A: Allocator> VacantEntry<'a, K, V, A> {
    pub fn key(&self) -> &K {
        &self.key
    }

    pub fn into_key(self) -> K {
        self.key
    }

    /// Puts `value` in under the key: a borrow of it, or the pair back when a node could not be
    /// had, with the map as it was.
    pub fn try_insert(#[blaze::consumes] self, #[blaze::consumes] value: V) -> Result<&'a mut V, Refused<(K, V)>> {
        let VacantEntry { key, gap, map } = self;
        let at = match gap {
            None => map.try_insert_first(key, value)?,
            Some(gap) => map.insert_at(gap.leaf, gap.idx, key, value)?,
        };
        Ok(map.node_mut(at.node, at.height).into_leaf_mut().val_mut(at.idx))
    }

    /// [`VacantEntry::try_insert`], panicking with the [`AllocFailure`].
    #[track_caller]
    pub fn insert(#[blaze::consumes] self, #[blaze::consumes] value: V) -> &'a mut V {
        match self.try_insert(value) {
            Ok(value) => value,
            Err(refused) => fail(refused.why),
        }
    }
}

impl<'a, K: Ord, V, A: Allocator> OccupiedEntry<'a, K, V, A> {
    pub fn key(&self) -> &K {
        self.map.node_ref(self.at.node, self.at.height).leaf().key_ref(self.at.idx)
    }

    pub fn get(&self) -> &V {
        self.map.node_ref(self.at.node, self.at.height).leaf().val_ref(self.at.idx)
    }

    pub fn get_mut(&mut self) -> &mut V {
        self.map.node_mut(self.at.node, self.at.height).into_leaf_mut().val_mut(self.at.idx)
    }

    pub fn into_mut(self) -> &'a mut V {
        self.map.node_mut(self.at.node, self.at.height).into_leaf_mut().val_mut(self.at.idx)
    }

    /// Puts `value` in place of the one there, given back.
    pub fn insert(&mut self, value: V) -> V {
        mem::replace(self.get_mut(), value)
    }

    pub fn remove_entry(self) -> (K, V) {
        self.map.remove_at(self.at)
    }

    pub fn remove(self) -> V {
        self.remove_entry().1
    }
}

// ---------------------------------------------------------------------------------------------
// Iterators.

/// The entries in order, borrowed; from either end.
pub struct Iter<'a, K, V> {
    span: Option<SpanRef<'a, K, V>>,
    left: usize,
}

// SAFETY: it hands out `&K` and `&V` only.
unsafe impl<K: Sync, V: Sync> Send for Iter<'_, K, V> {}
// SAFETY: it hands out `&K` and `&V` only.
unsafe impl<K: Sync, V: Sync> Sync for Iter<'_, K, V> {}

impl<K, V> Clone for Iter<'_, K, V> {
    fn clone(&self) -> Self {
        Iter { span: self.span, left: self.left }
    }
}

macro_rules! btree_entries {
    ($iter:ident<$lt:lifetime>, $value:ty) => {
        impl<$lt, K: $lt, V: $lt> Iterator for $iter<$lt, K, V> {
            type Item = (&$lt K, $value);

            fn next(&mut self) -> Option<(&$lt K, $value)> {
                if self.left == 0 {
                    return None;
                }
                self.left -= 1;
                self.span.as_mut()?.next()
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                (self.left, Some(self.left))
            }
        }

        impl<$lt, K: $lt, V: $lt> DoubleEndedIterator for $iter<$lt, K, V> {
            fn next_back(&mut self) -> Option<(&$lt K, $value)> {
                if self.left == 0 {
                    return None;
                }
                self.left -= 1;
                self.span.as_mut()?.next_back()
            }
        }

        impl<$lt, K: $lt, V: $lt> ExactSizeIterator for $iter<$lt, K, V> {}

        // SAFETY: `size_hint` is `left`, the entries left, which each `next` and `next_back` lowers by one.
        unsafe impl<K, V> core::iter::TrustedLen for $iter<'_, K, V> {}

        impl<$lt, K: $lt, V: $lt> FusedIterator for $iter<$lt, K, V> {}
    };
}

btree_entries!(Iter<'a>, &'a V);

/// The entries in order, values borrowed mutably; from either end.
pub struct IterMut<'a, K, V> {
    span: Option<SpanMut<'a, K, V>>,
    left: usize,
}

// SAFETY: it hands out `&K` and `&mut V`, each entry once.
unsafe impl<K: Sync, V: Send> Send for IterMut<'_, K, V> {}
// SAFETY: `&IterMut` gives nothing.
unsafe impl<K: Sync, V: Sync> Sync for IterMut<'_, K, V> {}

btree_entries!(IterMut<'a>, &'a mut V);

/// The keys in order.
pub struct Keys<'a, K, V> {
    inner: Iter<'a, K, V>,
}

impl<K, V> Clone for Keys<'_, K, V> {
    fn clone(&self) -> Self {
        Keys { inner: self.inner.clone() }
    }
}

macro_rules! btree_projection {
    ($iter:ident<$lt:lifetime>, $item:ty, $project:expr) => {
        impl<$lt, K: $lt, V: $lt> Iterator for $iter<$lt, K, V> {
            type Item = $item;

            fn next(&mut self) -> Option<$item> {
                self.inner.next().map($project)
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                self.inner.size_hint()
            }
        }

        impl<$lt, K: $lt, V: $lt> DoubleEndedIterator for $iter<$lt, K, V> {
            fn next_back(&mut self) -> Option<$item> {
                self.inner.next_back().map($project)
            }
        }

        impl<$lt, K: $lt, V: $lt> ExactSizeIterator for $iter<$lt, K, V> {}

        // SAFETY: each inner entry yields one item, preserving the exact size hint.
        unsafe impl<K, V> core::iter::TrustedLen for $iter<'_, K, V> {}

        impl<$lt, K: $lt, V: $lt> FusedIterator for $iter<$lt, K, V> {}
    };
}

btree_projection!(Keys<'a>, &'a K, |(k, _)| k);

/// The values in their keys' order.
pub struct Values<'a, K, V> {
    inner: Iter<'a, K, V>,
}

impl<K, V> Clone for Values<'_, K, V> {
    fn clone(&self) -> Self {
        Values { inner: self.inner.clone() }
    }
}

btree_projection!(Values<'a>, &'a V, |(_, v)| v);

/// The values in their keys' order, borrowed mutably.
pub struct ValuesMut<'a, K, V> {
    inner: IterMut<'a, K, V>,
}

btree_projection!(ValuesMut<'a>, &'a mut V, |(_, v)| v);

/// The entries of a range of keys, in order; from either end.
pub struct Range<'a, K, V> {
    span: Option<SpanRef<'a, K, V>>,
}

// SAFETY: it hands out `&K` and `&V` only.
unsafe impl<K: Sync, V: Sync> Send for Range<'_, K, V> {}
// SAFETY: it hands out `&K` and `&V` only.
unsafe impl<K: Sync, V: Sync> Sync for Range<'_, K, V> {}

impl<K, V> Clone for Range<'_, K, V> {
    fn clone(&self) -> Self {
        Range { span: self.span }
    }
}

macro_rules! btree_range {
    ($iter:ident<$lt:lifetime>, $value:ty) => {
        impl<$lt, K: $lt, V: $lt> Iterator for $iter<$lt, K, V> {
            type Item = (&$lt K, $value);

            fn next(&mut self) -> Option<(&$lt K, $value)> {
                self.span.as_mut()?.next()
            }
        }

        impl<$lt, K: $lt, V: $lt> DoubleEndedIterator for $iter<$lt, K, V> {
            fn next_back(&mut self) -> Option<(&$lt K, $value)> {
                self.span.as_mut()?.next_back()
            }
        }

        impl<$lt, K: $lt, V: $lt> FusedIterator for $iter<$lt, K, V> {}
    };
}

btree_range!(Range<'a>, &'a V);

/// The entries of a range of keys, values borrowed mutably.
pub struct RangeMut<'a, K, V> {
    span: Option<SpanMut<'a, K, V>>,
}

// SAFETY: it hands out `&K` and `&mut V`, each entry once.
unsafe impl<K: Sync, V: Send> Send for RangeMut<'_, K, V> {}
// SAFETY: `&RangeMut` gives nothing.
unsafe impl<K: Sync, V: Sync> Sync for RangeMut<'_, K, V> {}

btree_range!(RangeMut<'a>, &'a mut V);

/// The entries in order, owned; from either end. Each node is freed as both ends have left it.
pub struct IntoIter<K, V, A: Allocator> {
    ends: Option<(Gap<K, V>, Gap<K, V>)>,
    left: usize,
    alloc: A,
    _owns: PhantomData<(K, V)>,
}

// SAFETY: it owns what it hands out and its allocator.
unsafe impl<K: Send, V: Send, A: Allocator + Send> Send for IntoIter<K, V, A> {}
// SAFETY: `&IntoIter` gives nothing.
unsafe impl<K: Sync, V: Sync, A: Allocator + Sync> Sync for IntoIter<K, V, A> {}

impl<K, V, A: Allocator> IntoIter<K, V, A> {
    /// # Safety
    ///
    /// The caller gives up the tree under `root` (`height`, `len` entries, no parent), whose
    /// nodes are `alloc`'s.
    unsafe fn from_root(root: Option<Node<K, V>>, height: usize, len: usize, alloc: A) -> IntoIter<K, V, A> {
        let ends = root.map(|ptr| {
            let root_ref: NodeRef<'_, K, V> = NodeRef { ptr, height, _borrow: PhantomData };
            (root_ref.first_gap(), root_ref.last_gap())
        });
        IntoIter { ends, left: len, alloc, _owns: PhantomData }
    }

    /// The next entry, read out; the nodes the front climbs out of are freed, all their entries
    /// taken (by this end, or by the back before it passed them).
    fn dying_next(&mut self) -> Option<(K, V)> {
        if self.left == 0 {
            return None;
        }
        let mut dead = Detached(FixedVec::new());
        let (front, _) = self.ends.as_mut()?;
        let (mut node, mut idx, mut height) = (front.leaf, front.idx, 0);
        // SAFETY: `left` entries remain between `front` and `back`; every node climbed out of
        // is owned by `self`, holds no remaining entries, and has its parent read before freeing.
        while idx == unsafe { node.raw_len() } {
            // SAFETY: `node` is live and owned by `self`.
            let Some((up, at)) = (unsafe { node.raw_parent() }) else {
                debug_assert!(false, "an entry is left after the front");
                return None;
            };
            dead.push(node, height);
            (node, idx, height) = (up, at, height + 1);
        }
        let at = At { node, height, idx };
        // SAFETY: `at` is an unyielded entry owned by `self`.
        let entry = unsafe { node.raw_read_entry(idx) };
        // SAFETY: `at` lies in the live portion of `self`'s tree.
        *front = unsafe { gap_after_raw(at) };
        self.left -= 1;
        dead.free(&self.alloc);
        Some(entry)
    }

    /// [`IntoIter::dying_next`] from the back.
    fn dying_next_back(&mut self) -> Option<(K, V)> {
        if self.left == 0 {
            return None;
        }
        let mut dead = Detached(FixedVec::new());
        let (_, back) = self.ends.as_mut()?;
        let (mut node, mut idx, mut height) = (back.leaf, back.idx, 0);
        while idx == 0 {
            // SAFETY: `node` is live and owned by `self`.
            let Some((up, at)) = (unsafe { node.raw_parent() }) else {
                debug_assert!(false, "an entry is left before the back");
                return None;
            };
            dead.push(node, height);
            (node, idx, height) = (up, at, height + 1);
        }
        let at = At { node, height, idx: idx - 1 };
        // SAFETY: `at` is an unyielded entry owned by `self`.
        let entry = unsafe { node.raw_read_entry(idx - 1) };
        // SAFETY: `at` lies in the live portion of `self`'s tree.
        *back = unsafe { gap_before_raw(at) };
        self.left -= 1;
        dead.free(&self.alloc);
        Some(entry)
    }

    /// With every entry taken: frees the front's leaf and its parents, the only nodes left.
    fn free_rest(&mut self) {
        let Some((front, _)) = self.ends.take() else { return };
        let (mut node, mut height) = (front.leaf, 0);
        let mut dead = Detached(FixedVec::new());
        loop {
            // SAFETY: the remaining spine nodes are owned by `self` and hold no entries.
            let up = unsafe { node.raw_parent() };
            dead.push(node, height);
            match up {
                Some((up, _)) => (node, height) = (up, height + 1),
                None => break,
            }
        }
        dead.free(&self.alloc);
    }
}

impl<K, V, A: Allocator> Iterator for IntoIter<K, V, A> {
    type Item = (K, V);

    fn next(&mut self) -> Option<(K, V)> {
        self.dying_next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl<K, V, A: Allocator> DoubleEndedIterator for IntoIter<K, V, A> {
    fn next_back(&mut self) -> Option<(K, V)> {
        self.dying_next_back()
    }
}

impl<K, V, A: Allocator> ExactSizeIterator for IntoIter<K, V, A> {}

// SAFETY: `size_hint` is `left`, the entries left, which each dying step lowers by one.
unsafe impl<K, V, A: Allocator> core::iter::TrustedLen for IntoIter<K, V, A> {}

impl<K, V, A: Allocator> FusedIterator for IntoIter<K, V, A> {}

// SAFETY: `PhantomData<(K, V)>` records ownership for drop checking. The iterator
// drops its remaining entries without otherwise inspecting their keys or values.
unsafe impl<#[may_dangle] K, #[may_dangle] V, A: Allocator> Drop for IntoIter<K, V, A> {
    fn drop(&mut self) {
        // A panicking drop leaves the guard to drop the rest and free the nodes.
        let mut rest = DropGuard::new(self, |rest: &mut IntoIter<K, V, A>| {
            while let Some(entry) = rest.dying_next() {
                drop(entry);
            }
            rest.free_rest();
        });
        while let Some(entry) = rest.dying_next() {
            drop(entry);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The set.

/// A set ordered by value: a [`BTreeMap`] of the values to `()`, whose value column takes no
/// room.
pub struct BTreeSet<T, A: Allocator> {
    map: BTreeMap<T, (), A>,
}

impl<T, A: Allocator> BTreeSet<T, A> {
    pub const fn new_in(alloc: A) -> BTreeSet<T, A> {
        BTreeSet { map: BTreeMap::new_in(alloc) }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    pub fn allocator(&self) -> &A {
        self.map.allocator()
    }

    pub fn iter(&self) -> SetIter<'_, T> {
        SetIter { inner: self.map.keys() }
    }

    pub fn first(&self) -> Option<&T> {
        self.map.first_key_value().map(|(k, ())| k)
    }

    pub fn last(&self) -> Option<&T> {
        self.map.last_key_value().map(|(k, ())| k)
    }

    pub fn pop_first(&mut self) -> Option<T> {
        self.map.pop_first().map(|(k, ())| k)
    }

    pub fn pop_last(&mut self) -> Option<T> {
        self.map.pop_last().map(|(k, ())| k)
    }

    pub fn clear(&mut self) {
        self.map.clear();
    }

    /// A deep copy in another allocator, each value copied with [`CloneIn`].
    pub fn try_clone_in<B: Allocator + Clone>(&self, alloc: B) -> Result<BTreeSet<T::In, B>, AllocFailure>
    where
        T: CloneIn<B>,
    {
        let each = alloc.clone();
        let map = self.map.copy_into(alloc, |k, ()| Ok((k.try_clone_in(each.clone())?, ())))?;
        Ok(BTreeSet { map })
    }

    /// [`BTreeSet::try_clone_in`], panicking with the [`AllocFailure`].
    #[track_caller]
    pub fn clone_in<B: Allocator + Clone>(&self, alloc: B) -> BTreeSet<T::In, B>
    where
        T: CloneIn<B>,
    {
        match self.try_clone_in(alloc) {
            Ok(copy) => copy,
            Err(failure) => fail(failure),
        }
    }
}

impl<T: Ord, A: Allocator> BTreeSet<T, A> {
    pub fn contains<Q: Ord + ?Sized>(&self, value: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.map.contains_key(value)
    }

    pub fn get<Q: Ord + ?Sized>(&self, value: &Q) -> Option<&T>
    where
        T: Borrow<Q>,
    {
        self.map.get_key_value(value).map(|(k, ())| k)
    }

    /// Adds `value`: whether it was not there (one already there is kept); or the value back
    /// when a node could not be had, the set as it was.
    pub fn try_insert(&mut self, value: T) -> Result<bool, Refused<T>> {
        match self.map.try_insert(value, ()) {
            Ok(old) => Ok(old.is_none()),
            Err(Refused { value: (value, ()), why }) => Err(Refused { value, why }),
        }
    }

    /// [`BTreeSet::try_insert`], panicking with the [`AllocFailure`].
    #[track_caller]
    pub fn insert(&mut self, value: T) -> bool {
        self.map.insert(value, ()).is_none()
    }

    pub fn remove<Q: Ord + ?Sized>(&mut self, value: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.map.remove(value).is_some()
    }

    pub fn take<Q: Ord + ?Sized>(&mut self, value: &Q) -> Option<T>
    where
        T: Borrow<Q>,
    {
        self.map.remove_entry(value).map(|(k, ())| k)
    }

    pub fn range<Q: Ord + ?Sized, R: RangeBounds<Q>>(&self, range: R) -> SetRange<'_, T>
    where
        T: Borrow<Q>,
    {
        SetRange { inner: self.map.range(range) }
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.map.retain(|k, ()| keep(k));
    }

    pub fn append<B: Allocator>(&mut self, other: &mut BTreeSet<T, B>) {
        self.map.append(&mut other.map);
    }

    pub fn try_split_off<Q: Ord + ?Sized>(&mut self, value: &Q) -> Result<BTreeSet<T, A>, AllocFailure>
    where
        T: Borrow<Q>,
        A: AllocatorClone,
    {
        Ok(BTreeSet { map: self.map.try_split_off(value)? })
    }

    #[track_caller]
    pub fn split_off<Q: Ord + ?Sized>(&mut self, value: &Q) -> BTreeSet<T, A>
    where
        T: Borrow<Q>,
        A: AllocatorClone,
    {
        BTreeSet { map: self.map.split_off(value) }
    }
}

impl<T: Clone, A: Allocator + Clone> Clone for BTreeSet<T, A> {
    /// Allocates from the collection's own allocator: prefer `clone_in`.
    fn clone(&self) -> BTreeSet<T, A> {
        BTreeSet { map: self.map.clone() }
    }
}

impl<T: fmt::Debug, A: Allocator> fmt::Debug for BTreeSet<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl<T: PartialEq, A: Allocator, B: Allocator> PartialEq<BTreeSet<T, B>> for BTreeSet<T, A> {
    fn eq(&self, other: &BTreeSet<T, B>) -> bool {
        self.map == other.map
    }
}

impl<T: Eq, A: Allocator> Eq for BTreeSet<T, A> {}

impl<T: PartialOrd, A: Allocator> PartialOrd for BTreeSet<T, A> {
    fn partial_cmp(&self, other: &BTreeSet<T, A>) -> Option<Ordering> {
        self.iter().partial_cmp(other.iter())
    }
}

impl<T: Ord, A: Allocator> Ord for BTreeSet<T, A> {
    fn cmp(&self, other: &BTreeSet<T, A>) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

impl<T: Hash, A: Allocator> Hash for BTreeSet<T, A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_usize(self.len());
        for value in self.iter() {
            value.hash(state);
        }
    }
}

impl<T: Ord, A: Allocator> Extend<T> for BTreeSet<T, A> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        for value in iter {
            self.insert(value);
        }
    }
}

impl<'a, T, A: Allocator> IntoIterator for &'a BTreeSet<T, A> {
    type Item = &'a T;
    type IntoIter = SetIter<'a, T>;

    fn into_iter(self) -> SetIter<'a, T> {
        self.iter()
    }
}

impl<T, A: Allocator> IntoIterator for BTreeSet<T, A> {
    type Item = T;
    type IntoIter = SetIntoIter<T, A>;

    fn into_iter(self) -> SetIntoIter<T, A> {
        SetIntoIter { inner: self.map.into_iter() }
    }
}

/// A set's values in order, borrowed; from either end.
pub struct SetIter<'a, T> {
    inner: Keys<'a, T, ()>,
}

impl<T> Clone for SetIter<'_, T> {
    fn clone(&self) -> Self {
        SetIter { inner: self.inner.clone() }
    }
}

impl<'a, T: 'a> Iterator for SetIter<'a, T> {
    type Item = &'a T;

    fn next(&mut self) -> Option<&'a T> {
        self.inner.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl<'a, T: 'a> DoubleEndedIterator for SetIter<'a, T> {
    fn next_back(&mut self) -> Option<&'a T> {
        self.inner.next_back()
    }
}

impl<'a, T: 'a> ExactSizeIterator for SetIter<'a, T> {}

// SAFETY: it forwards `Keys`'s exact `size_hint`.
unsafe impl<T> core::iter::TrustedLen for SetIter<'_, T> {}

impl<'a, T: 'a> FusedIterator for SetIter<'a, T> {}

/// A set's values in a range, in order; from either end.
pub struct SetRange<'a, T> {
    inner: Range<'a, T, ()>,
}

impl<T> Clone for SetRange<'_, T> {
    fn clone(&self) -> Self {
        SetRange { inner: self.inner.clone() }
    }
}

impl<'a, T: 'a> Iterator for SetRange<'a, T> {
    type Item = &'a T;

    fn next(&mut self) -> Option<&'a T> {
        self.inner.next().map(|(k, ())| k)
    }
}

impl<'a, T: 'a> DoubleEndedIterator for SetRange<'a, T> {
    fn next_back(&mut self) -> Option<&'a T> {
        self.inner.next_back().map(|(k, ())| k)
    }
}

impl<'a, T: 'a> FusedIterator for SetRange<'a, T> {}

/// A set's values in order, owned; from either end.
pub struct SetIntoIter<T, A: Allocator> {
    inner: IntoIter<T, (), A>,
}

impl<T, A: Allocator> Iterator for SetIntoIter<T, A> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.inner.next().map(|(k, ())| k)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl<T, A: Allocator> DoubleEndedIterator for SetIntoIter<T, A> {
    fn next_back(&mut self) -> Option<T> {
        self.inner.next_back().map(|(k, ())| k)
    }
}

impl<T, A: Allocator> ExactSizeIterator for SetIntoIter<T, A> {}

// SAFETY: it forwards `IntoIter`'s exact `size_hint`.
unsafe impl<T, A: Allocator> core::iter::TrustedLen for SetIntoIter<T, A> {}

impl<T, A: Allocator> FusedIterator for SetIntoIter<T, A> {}

// ---------------------------------------------------------------------------------------------
// Zero-stored-allocator core (`RawBTree<K, V>`) for `crate::cap::BTreeMap` / `BTreeSet`
// (Rule 30: one concept, one home — delegates 100% of balancing & splitting to `BTreeMap`).

/// ZST allocator whose `deallocate` is a no-op, used solely by [`RawBTree::drop_elements_only`]
/// to run `K`/`V` destructors in bump/arena storage without freeing individual nodes.
struct NoopDealloc;

// SAFETY: `allocate` always fails; `deallocate` is a no-op for bump-owned nodes whose backing
// arena reclaims all memory in O(1) on exit.
unsafe impl Allocator for NoopDealloc {
    #[inline]
    fn allocate(&self, _layout: Layout) -> Result<NonNull<[u8]>, core::alloc::AllocError> {
        Err(core::alloc::AllocError)
    }

    /// # Safety
    /// The caller relinquishes the node under the allocator contract. The arena
    /// reclaims the backing storage, so this method never accesses the pointer.
    #[inline]
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

/// Zero-stored-allocator B-tree core (`24 B` on 64-bit, `3 * usize`) with no `Drop` impl so
/// [`crate::cap::BTreeMap`] stays purely `#[blaze::linear]`.
pub(crate) struct RawBTree<K, V> {
    root: Option<Node<K, V>>,
    height: usize,
    len: usize,
    _owns: PhantomData<(K, V)>,
}

const _: () = assert!(mem::size_of::<RawBTree<u64, u64>>() == 3 * mem::size_of::<usize>());

// SAFETY: `RawBTree` uniquely owns its nodes and `(K, V)` entries and stores no allocator.
unsafe impl<K: Send, V: Send> Send for RawBTree<K, V> {}
// SAFETY: `&RawBTree` exposes only shared `&K` and `&V` references.
unsafe impl<K: Sync, V: Sync> Sync for RawBTree<K, V> {}

impl<K, V> RawBTree<K, V> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self { root: None, height: 0, len: 0, _owns: PhantomData }
    }

    #[inline]
    pub(crate) const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) const fn is_empty(&self) -> bool {
        self.len == 0
    }

    btree_views!(pub(crate));

    /// Runs `f` on a zero-cost temporary [`BTreeMap<K, V, &A>`] view of `self`, restoring
    /// `(root, height, len)` back into `self` even if `f` unwinds.
    #[inline]
    fn with_map<A: Allocator, R>(&mut self, alloc: &A, f: impl FnOnce(&mut BTreeMap<K, V, &A>) -> R) -> R {
        let map = ManuallyDrop::new(BTreeMap {
            root: self.root.take(),
            height: mem::take(&mut self.height),
            len: mem::take(&mut self.len),
            alloc: ManuallyDrop::new(alloc),
            _owns: PhantomData,
        });
        let mut guard = DropGuard::new((self, map), |(raw, map)| {
            raw.root = map.root;
            raw.height = map.height;
            raw.len = map.len;
        });
        f(&mut guard.1)
    }

    #[inline]
    pub(crate) fn pop_first_in<A: Allocator>(&mut self, alloc: &A) -> Option<(K, V)> {
        self.with_map(alloc, |m| m.pop_first())
    }

    #[inline]
    pub(crate) fn pop_last_in<A: Allocator>(&mut self, alloc: &A) -> Option<(K, V)> {
        self.with_map(alloc, |m| m.pop_last())
    }

    #[inline]
    pub(crate) fn clear_in<A: Allocator>(&mut self, alloc: &A) {
        self.with_map(alloc, |m| m.clear());
    }

    #[inline]
    pub(crate) fn try_clone_in<A: Allocator>(&self, alloc: &A) -> Result<Self, AllocFailure>
    where
        K: Clone,
        V: Clone,
    {
        let Some(root) = self.root_ref() else {
            return Ok(Self::new());
        };
        let (copied, len) = clone_tree(root, alloc, &mut |k, v| Ok((k.clone(), v.clone())))?;
        Ok(Self { root: Some(copied), height: self.height, len, _owns: PhantomData })
    }

    /// Drops every entry and frees every node in `alloc`.
    ///
    /// # Safety
    /// Every node reachable from `self.root` was allocated in `alloc`.
    #[inline]
    pub(crate) unsafe fn free_in<A: Allocator>(self, alloc: &A) {
        let Self { root, height, len, .. } = self;
        // SAFETY: caller guarantees every node belongs to `alloc` and `self` is consumed once.
        drop(unsafe { IntoIter::from_root(root, height, len, alloc) });
    }

    /// Drops every entry without freeing nodes (for O(1) bulk-reclaimed bump arenas).
    /// Compiles to 0 instructions when `!core::mem::needs_drop::<(K, V)>()`.
    #[inline]
    pub(crate) fn drop_elements_only(self) {
        if !mem::needs_drop::<(K, V)>() {
            return;
        }
        let Self { root, height, len, .. } = self;
        // SAFETY: `NoopDealloc::deallocate` is a no-op; `IntoIter` drops every initialized `(K, V)`
        // once without freeing arena-owned node memory.
        drop(unsafe { IntoIter::from_root(root, height, len, NoopDealloc) });
    }
}

impl<K: Ord, V> RawBTree<K, V> {
    btree_lookup!(pub(crate));

    #[inline]
    pub(crate) fn try_insert_in<A: Allocator>(
        &mut self,
        alloc: &A,
        key: K,
        value: V,
    ) -> Result<Option<V>, Refused<(K, V)>> {
        self.with_map(alloc, |m| m.try_insert(key, value))
    }

    #[inline]
    pub(crate) fn remove_entry_in<Q: Ord + ?Sized, A: Allocator>(
        &mut self,
        alloc: &A,
        key: &Q,
    ) -> Option<(K, V)>
    where
        K: Borrow<Q>,
    {
        self.with_map(alloc, |m| m.remove_entry(key))
    }

    #[inline]
    pub(crate) fn retain_in<A: Allocator>(&mut self, alloc: &A, keep: impl FnMut(&K, &mut V) -> bool) {
        self.with_map(alloc, |m| m.retain(keep));
    }

    pub(crate) fn range<Q: Ord + ?Sized, R: RangeBounds<Q>>(&self, range: R) -> Range<'_, K, V>
    where
        K: Borrow<Q>,
    {
        let (start, end) = (range.start_bound(), range.end_bound());
        if let (Bound::Included(s) | Bound::Excluded(s), Bound::Included(e) | Bound::Excluded(e)) =
            (start, end)
        {
            match s.cmp(e) {
                Ordering::Greater => panic!("blaze_own::cap::BTreeMap::range: start > end"),
                Ordering::Equal if matches!((start, end), (Bound::Excluded(_), Bound::Excluded(_))) => {
                    panic!("blaze_own::cap::BTreeMap::range: excluded equal bounds")
                }
                Ordering::Less | Ordering::Equal => {}
            }
        }
        let span = self.root_ref().map(|root| {
            let front = match start {
                Bound::Included(s) => root.seek(s, false),
                Bound::Excluded(s) => root.seek(s, true),
                Bound::Unbounded => root.first_gap(),
            };
            let back = match end {
                Bound::Included(e) => root.seek(e, true),
                Bound::Excluded(e) => root.seek(e, false),
                Bound::Unbounded => root.last_gap(),
            };
            SpanRef::new(front, back)
        });
        Range { span }
    }
}

// ---------------------------------------------------------------------------------------------
// The shape's invariants, for the tests.

#[cfg(test)]
impl<K: Ord + fmt::Debug, V, A: Allocator> BTreeMap<K, V, A> {
    pub(crate) fn height(&self) -> usize {
        self.height
    }

    /// Every invariant of the tree: leaves at one depth, every node but the root at least the
    /// least fill and the root not empty, keys strictly increasing in order, each child pointing
    /// back at its parent and edge, and the length the count of entries.
    pub(crate) fn invariants(&self) -> Result<(), std::string::String> {
        let Some(root) = self.root_ref() else {
            return match (self.len, self.height) {
                (0, 0) => Ok(()),
                (len, height) => Err(std::format!("no root, but a length of {len} and a height of {height}")),
            };
        };
        if root.leaf().parent().is_some() {
            return Err(std::string::String::from("the root has a parent"));
        }
        let count = check_tree(root)?;
        if count != self.len {
            return Err(std::format!("{count} entries, but a length of {}", self.len));
        }
        Ok(())
    }
}

#[cfg(test)]
impl<T: Ord + fmt::Debug, A: Allocator> BTreeSet<T, A> {
    /// The map's invariants.
    pub(crate) fn invariants(&self) -> Result<(), std::string::String> {
        self.map.invariants()
    }
}

#[cfg(test)]
fn check_tree<'a, K: Ord + fmt::Debug, V>(root: NodeRef<'a, K, V>) -> Result<usize, std::string::String> {
    struct Frame<'a, K, V> {
        node: NodeRef<'a, K, V>,
        low: Option<&'a K>,
        high: Option<&'a K>,
        next_edge: usize,
    }
    fn validate_node<'a, K: Ord + fmt::Debug, V>(
        node: NodeRef<'a, K, V>,
        low: Option<&'a K>,
        high: Option<&'a K>,
        is_root: bool,
    ) -> Result<usize, std::string::String> {
        let leaf = node.leaf();
        let n = leaf.len();
        if is_root && n == 0 {
            return Err(std::string::String::from("the root is empty"));
        }
        if !is_root && n < MIN {
            return Err(std::format!("a node at height {} holds {n}, under {MIN}", node.height));
        }
        let mut before = low;
        for key in leaf.keys_init() {
            if let Some(prev) = before {
                if prev >= key {
                    return Err(std::format!("{key:?} at height {} follows {prev:?}", node.height));
                }
            }
            before = Some(key);
        }
        if let (Some(last), Some(high)) = (before, high) {
            if last >= high {
                return Err(std::format!("{last:?} at height {} is not below {high:?}", node.height));
            }
        }
        Ok(n)
    }

    let mut stack: FixedVec<Frame<'a, K, V>, MOST_NODES> = FixedVec::new();
    let mut count = validate_node(root, None, None, true)?;
    if root.height > 0 {
        let _ = stack.push(Frame { node: root, low: None, high: None, next_edge: 0 });
    }
    while let Some(frame) = stack.last_mut() {
        let parent_node = frame.node;
        let parent_int = parent_node.internal();
        let n = parent_int.leaf.len();
        let i = frame.next_edge;
        if i > n {
            let _ = stack.pop();
            continue;
        }
        frame.next_edge = i + 1;
        let child = parent_node.child(i);
        if child.leaf().parent() != Some((parent_node.ptr, i)) {
            return Err(std::format!("edge {i} at height {} points back elsewhere", parent_node.height));
        }
        let keys = parent_int.leaf.keys_init();
        let low = if i == 0 { frame.low } else { Some(&keys[i - 1]) };
        let high = if i == n { frame.high } else { Some(&keys[i]) };
        count += validate_node(child, low, high, false)?;
        if child.height > 0 {
            let _ = stack.push(Frame { node: child, low, high, next_edge: 0 });
        }
    }
    Ok(count)
}

#[cfg(test)]
mod dealloc_tests {
    use super::{BTreeMap, CAPACITY, Spares};
    use crate::{
        plant::expect_unwind_after_free,
        testing::{Counting, TestHeap},
    };

    #[test]
    fn spare_cleanup_resumes_after_the_first_free() {
        for leaf in [false, true] {
            let alloc = Counting::new(TestHeap);
            let spares = Spares::<u32, u32, _>::make(leaf, 2, &alloc).expect("allocate spare nodes");
            expect_unwind_after_free(|| drop(spares));
            alloc.assert_empty();
        }
    }

    #[test]
    fn remove_detaches_empty_root_and_finishes_merges_before_free() {
        for len in [1, CAPACITY] {
            let alloc = Counting::new(TestHeap);
            let mut map = BTreeMap::new_in(&alloc);
            for key in 0..len {
                map.insert(key, key);
            }
            if len == CAPACITY {
                // Split the full leaf and leave both children at minimum fill.
                map.insert(len, len);
                assert_eq!(map.remove(&len), Some(len));
            }
            expect_unwind_after_free(|| map.remove(&0));
            assert_eq!(map.invariants(), Ok(()));
            assert!(map.keys().copied().eq(1..len));
            assert_eq!(map.insert(0, 0), None);
            drop(map);
            alloc.assert_empty();
        }
    }

    #[test]
    fn split_commits_lengths_and_repairs_the_retained_border_before_free() {
        for cut in [1, 9, 255] {
            let alloc = Counting::new(TestHeap);
            let mut map = BTreeMap::new_in(&alloc);
            for key in 0..256 {
                map.insert(key, key);
            }
            expect_unwind_after_free(|| map.split_off(&cut));
            assert_eq!(map.invariants(), Ok(()));
            assert!(map.keys().copied().eq(0..cut));
            drop(map);
            alloc.assert_empty();
        }
    }

    #[test]
    fn consuming_cursor_passes_the_entry_before_free_from_either_end() {
        for back in [false, true] {
            let alloc = Counting::new(TestHeap);
            let mut map = BTreeMap::new_in(&alloc);
            for key in 0..64 {
                map.insert(key, key);
            }
            let mut iter = map.into_iter();
            let mut expected = 0..64;
            expect_unwind_after_free(|| {
                while let Some(key) = if back { expected.next_back() } else { expected.next() } {
                    let pair = if back { iter.next_back() } else { iter.next() };
                    assert_eq!(pair, Some((key, key)));
                }
            });
            assert_eq!(iter.len(), expected.len());
            assert!(iter.eq(expected.map(|key| (key, key))));
            alloc.assert_empty();
        }
    }
}
