//! Memoization for pure functions and incremental dependency graphs.
//!
//! Fingerprints frame the writes made by core's Hash implementations. They are
//! local to this program, since Hash does not promise a stable wire format.

#![forbid(unsafe_code)]

use core::fmt;
use core::hash::{Hash, Hasher};

use blaze_hash::cap::{Entry, Map};
use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec, replace_linear};

use crate::digest::{BLAKE3_LEN, Blake3};

/// The empty effect row excludes computations with observable side effects.
pub type PureCompute<In, Out> = fn(&In) -> Out / {};
/// Arguments follow the order of the node's declared dependencies.
pub type PureNodeCompute<V> = fn(&[&V]) -> V / {};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct Fingerprint([u8; BLAKE3_LEN]);

impl Fingerprint {
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

struct FingerprintHasher(Blake3);

impl Hasher for FingerprintHasher {
    fn write(&mut self, bytes: &[u8]) {
        let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        self.0.update(&len.to_le_bytes()).update(bytes);
    }

    fn finish(&self) -> u64 {
        let [a, b, c, d, e, f, g, h, ..] = self.0.finalize();
        u64::from_le_bytes([a, b, c, d, e, f, g, h])
    }
}

pub fn fingerprint<T: Hash + ?Sized>(value: &T) -> Fingerprint {
    let mut hasher = FingerprintHasher(Blake3::new_derive_key("bstd::memo::fingerprint::v1"));
    value.hash(&mut hasher);
    Fingerprint(hasher.0.finalize())
}

struct MemoEntry<V> {
    value: V,
    input_fp: Fingerprint,
    output_fp: Fingerprint,
}

impl<V: Hash> MemoEntry<V> {
    fn new(input_fp: Fingerprint, value: V) -> Self {
        Self { input_fp, output_fp: fingerprint(&value), value }
    }
}

/// A single cached result and a clone of the input for collision-safe hits.
pub struct Memo<In, Out> {
    compute: PureCompute<In, Out>,
    last_input: Option<(In, Fingerprint)>,
    cached: Option<(Out, Fingerprint)>,
    hits: u64,
    recomputations: u64,
    changed_count: u64,
}

impl<In, Out> Memo<In, Out> {
    pub const fn new(compute: PureCompute<In, Out>) -> Self {
        Self { compute, last_input: None, cached: None, hits: 0, recomputations: 0, changed_count: 0 }
    }

    pub fn eval(&mut self, input: &In) -> &Out
    where
        In: PartialEq + Clone + Hash,
        Out: PartialEq + Hash,
    {
        let fp = fingerprint(input);
        match &mut self.cached {
            Some(entry) => {
                if matches!(
                    &self.last_input,
                    Some((prev_in, prev_fp)) if *prev_fp == fp && prev_in == input
                ) {
                    self.hits = self.hits.saturating_add(1);
                    return &entry.0;
                }
                let next = (self.compute)(input);
                self.recomputations = self.recomputations.saturating_add(1);
                let saved = input.clone();
                if entry.0 != next {
                    let next_fp = fingerprint(&next);
                    self.changed_count = self.changed_count.saturating_add(1);
                    *entry = (next, next_fp);
                }
                self.last_input = Some((saved, fp));
                &entry.0
            }
            slot @ None => {
                let next = (self.compute)(input);
                let next_fp = fingerprint(&next);
                self.last_input = Some((input.clone(), fp));
                self.recomputations = self.recomputations.saturating_add(1);
                self.changed_count = self.changed_count.saturating_add(1);
                &slot.insert((next, next_fp)).0
            }
        }
    }

    /// Forget the entry while preserving lifetime statistics.
    pub fn invalidate(&mut self) {
        self.last_input = None;
        self.cached = None;
    }

    pub const fn hits(&self) -> u64 {
        self.hits
    }

    pub const fn recomputations(&self) -> u64 {
        self.recomputations
    }

    pub const fn changed_count(&self) -> u64 {
        self.changed_count
    }

    pub fn output_fingerprint(&self) -> Option<Fingerprint> {
        self.cached.as_ref().map(|(_, fp)| *fp)
    }
}

/// A cache keyed by equality. Hits require only a table lookup.
///
/// Like `blaze_hash::cap::Map`, this cell stores no allocator. Pass the same
/// backing `Alloc<'_>` to every growing operation and to `drop_with` or `free`.
/// The cell must not outlive that allocator. Both `K` and `V` must be ordinary
/// drop values, with no linear obligations.
#[blaze::linear]
pub struct MemoCell<K, V> {
    compute: PureCompute<K, V>,
    entries: Map<K, MemoEntry<V>>,
    hits: u64,
    recomputations: u64,
}

impl<K, V> MemoCell<K, V> {
    pub const fn new(compute: PureCompute<K, V>) -> Self {
        Self { compute, entries: Map::new(), hits: 0, recomputations: 0 }
    }

    pub fn clear(&mut self) {
        self.entries.clear();
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub const fn hits(&self) -> u64 {
        self.hits
    }

    pub const fn recomputations(&self) -> u64 {
        self.recomputations
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<K: Eq + Hash, V> MemoCell<K, V> {
    pub fn eval(&mut self, key: K) -> Result<&V, MemoError>
    using alloc: Alloc<'_>
    where
        V: Hash,
    {
        match self.entries.try_entry(key).map_err(|refused| refused.why)? {
            Entry::Occupied(entry) => {
                self.hits = self.hits.saturating_add(1);
                Ok(&entry.into_mut().value)
            }
            Entry::Vacant(slot) => {
                let entry = MemoEntry::new(fingerprint(slot.key()), (self.compute)(slot.key()));
                self.recomputations = self.recomputations.saturating_add(1);
                Ok(&slot.insert(entry).value)
            }
        }
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        self.entries.get(key).map(|entry| &entry.value)
    }

    /// Return the cached input and output fingerprints without rehashing the value.
    pub fn fingerprints(&self, key: &K) -> Option<(Fingerprint, Fingerprint)> {
        self.entries.get(key).map(|entry| (entry.input_fp, entry.output_fp))
    }

    pub fn invalidate(&mut self, key: &K) -> bool {
        self.entries.remove(key).is_some()
    }
}

impl<'a, K, V> DropWith<Alloc<'a>> for MemoCell<K, V> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.entries.drop_with(alloc);
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Revision(u64);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemoError {
    Cycle,
    MissingNode,
    RevisionOverflow,
    Alloc(AllocFailure),
}

impl fmt::Display for MemoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cycle => f.write_str("cycle in memo graph"),
            Self::MissingNode => f.write_str("missing memo graph node"),
            Self::RevisionOverflow => f.write_str("memo graph revision exhausted"),
            Self::Alloc(error) => fmt::Display::fmt(error, f),
        }
    }
}

impl core::error::Error for MemoError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Cycle | Self::MissingNode | Self::RevisionOverflow => None,
            Self::Alloc(error) => Some(error),
        }
    }
}

impl From<AllocFailure> for MemoError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EvalState {
    Idle,
    Active,
}

#[blaze::linear]
enum NodeKind<K, V> {
    Input,
    Derived { deps: Vec<K>, compute: PureNodeCompute<V> },
}

impl<'a, K, V> DropWith<Alloc<'a>> for NodeKind<K, V> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Input => {}
            Self::Derived { deps, .. } => deps.drop_with(alloc),
        }
    }
}

#[blaze::linear]
struct GraphNode<K, V> {
    kind: NodeKind<K, V>,
    value: Option<V>,
    value_fp: Option<Fingerprint>,
    verified_at: Revision,
    changed_at: Revision,
    recomputations: u64,
    state: EvalState,
}

impl<'a, K, V> DropWith<Alloc<'a>> for GraphNode<K, V> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.kind.drop_with(alloc);
    }
}

struct Frame {
    index: usize,
    next_dep: usize,
    dirty: bool,
}

/// A demand-driven graph. Redefinitions preserve the last output so equal
/// results stop invalidation at that node.
///
/// Like `blaze_own::cap::Vec` and `blaze_hash::cap::Map`, the graph stores no
/// allocator. Pass the same backing `Alloc<'_>` to every growing operation,
/// including evaluation, and to `drop_with` or `free`. The graph must not
/// outlive that allocator. Both `K` and `V` must be ordinary drop values,
/// with no linear obligations.
#[blaze::linear]
pub struct MemoGraph<K, V> {
    revision: Revision,
    index: Map<K, usize>,
    nodes: Vec<GraphNode<K, V>>,
}

impl<K, V> MemoGraph<K, V> {
    pub const fn new() -> Self {
        Self { revision: Revision(0), index: Map::new(), nodes: Vec::new() }
    }

    pub const fn revision(&self) -> Revision {
        self.revision
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a, K, V> DropWith<Alloc<'a>> for MemoGraph<K, V> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.nodes.drop_with_alloc_elems(alloc);
        self.index.drop_with(alloc);
    }
}

impl<K: Eq + Hash, V> MemoGraph<K, V> {
    fn node(&self, key: &K) -> Option<&GraphNode<K, V>> {
        self.nodes.as_slice().get(*self.index.get(key)?)
    }

    pub fn recomputations(&self, key: &K) -> Option<u64> {
        Some(self.node(key)?.recomputations)
    }

    pub fn changed_at(&self, key: &K) -> Option<Revision> {
        Some(self.node(key)?.changed_at)
    }

    pub fn verified_at(&self, key: &K) -> Option<Revision> {
        Some(self.node(key)?.verified_at)
    }

    fn next_revision(&self) -> Result<Revision, MemoError> {
        self.revision.0.checked_add(1).map(Revision).ok_or(MemoError::RevisionOverflow)
    }

    // Publish the index and revision only after all fallible growth has succeeded.
    fn install(
        &mut self,
        key: K,
        #[blaze::consumes] kind: NodeKind<K, V>,
        input: Option<(V, Fingerprint)>,
        revision: Revision,
    ) -> Result<(), MemoError>
    using alloc: Alloc<'_>
    {
        let (value, value_fp, stamp) = match input {
            Some((value, fp)) => (Some(value), Some(fp), revision),
            None => (None, None, Revision(0)),
        };
        match self.index.try_entry(key) {
            Err(refused) => {
                kind.drop_with(alloc);
                return Err(refused.why.into());
            }
            Ok(Entry::Occupied(entry)) => {
                let Some(node) = self.nodes.get_mut_at(*entry.get()) else {
                    kind.drop_with(alloc);
                    return Err(MemoError::MissingNode);
                };
                replace_linear(&mut node.kind, kind).drop_with(alloc);
                node.verified_at = stamp;
                if value.is_some() {
                    node.value = value;
                    node.value_fp = value_fp;
                    node.changed_at = stamp;
                }
            }
            Ok(Entry::Vacant(entry)) => {
                let index = self.nodes.len();
                let node = GraphNode {
                    kind,
                    value,
                    value_fp,
                    verified_at: stamp,
                    changed_at: stamp,
                    recomputations: 0,
                    state: EvalState::Idle,
                };
                if let Err(refused) = self.nodes.try_push(node) {
                    refused.value.drop_with(alloc);
                    return Err(refused.why.into());
                }
                let _ = entry.insert(index);
            }
        }
        self.revision = revision;
        Ok(())
    }

    /// Returns false for a repeated input without advancing the graph revision.
    pub fn set_input(&mut self, key: K, value: V) -> Result<bool, MemoError>
    using alloc: Alloc<'_>
    where
        V: PartialEq + Hash,
    {
        let fp = fingerprint(&value);
        if let Some(node) = self.node(&key) {
            if matches!(&node.kind, NodeKind::Input)
                && node.value_fp == Some(fp)
                && node.value.as_ref() == Some(&value)
            {
                return Ok(false);
            }
        }
        let revision = self.next_revision()?;
        self.install(key, NodeKind::Input, Some((value, fp)), revision)?;
        Ok(true)
    }

    /// Dependencies may be forward references. Resolution and cycle checks happen at eval.
    pub fn define_derived(
        &mut self,
        key: K,
        deps: &[K],
        compute: PureNodeCompute<V>,
    ) -> Result<(), MemoError>
    using alloc: Alloc<'_>
    where
        K: Clone,
    {
        let revision = self.next_revision()?;
        let mut owned = Vec::new();
        for dep in deps {
            if let Err(refused) = owned.try_push(dep.clone()) {
                owned.drop_with(alloc);
                return Err(refused.why.into());
            }
        }
        self.install(key, NodeKind::Derived { deps: owned, compute }, None, revision)
    }

    fn enter(&mut self, index: usize, stack: &mut Vec<Frame>) -> Result<(), MemoError>
    using alloc: Alloc<'_>
    {
        let node = self.nodes.get_mut_at(index).ok_or(MemoError::MissingNode)?;
        if node.state == EvalState::Active {
            return Err(MemoError::Cycle);
        }
        // A replacement compute function must run even with no dependencies.
        let dirty = node.verified_at == Revision(0) || node.value.is_none();
        stack.try_push(Frame { index, next_dep: 0, dirty }).map_err(|e| e.why)?;
        node.state = EvalState::Active;
        Ok(())
    }

    fn compute_node(&self, deps: &[K], compute: PureNodeCompute<V>) -> Result<V, MemoError>
    using alloc: Alloc<'_>
    {
        let mut args = Vec::new();
        for dep in deps {
            let Some(value) = self.node(dep).and_then(|n| n.value.as_ref()) else {
                args.drop_with(alloc);
                return Err(MemoError::MissingNode);
            };
            if let Err(refused) = args.try_push(value) {
                args.drop_with(alloc);
                return Err(refused.why.into());
            }
        }
        let next = compute(args.as_slice());
        args.drop_with(alloc);
        Ok(next)
    }

    // The caller owns the stack and unwinds every still-active node on error.
    fn verify(&mut self, root: usize, stack: &mut Vec<Frame>) -> Result<(), MemoError>
    using alloc: Alloc<'_>
    where
        V: PartialEq + Hash,
    {
        self.enter(root, stack)?;
        while let Some(frame) = stack.as_mut_slice().last_mut() {
            let index = frame.index;
            let node = self.nodes.as_slice().get(index).ok_or(MemoError::MissingNode)?;
            if let NodeKind::Derived { deps, compute } = &node.kind {
                if let Some(dep) = deps.as_slice().get(frame.next_dep) {
                    let child = *self.index.get(dep).ok_or(MemoError::MissingNode)?;
                    let dependency = self.nodes.as_slice().get(child).ok_or(MemoError::MissingNode)?;
                    if dependency.verified_at != self.revision || dependency.value.is_none() {
                        // Revisit this edge after the child has established changed_at.
                        self.enter(child, stack)?;
                    } else {
                        frame.dirty |= dependency.changed_at > node.verified_at;
                        frame.next_dep += 1;
                    }
                    continue;
                }
                if frame.dirty {
                    let next = self.compute_node(deps.as_slice(), *compute)?;
                    let next_fp = fingerprint(&next);
                    let target = self.nodes.get_mut_at(index).ok_or(MemoError::MissingNode)?;
                    target.recomputations = target.recomputations.saturating_add(1);
                    if target.value_fp != Some(next_fp) || target.value.as_ref() != Some(&next) {
                        target.value = Some(next);
                        target.value_fp = Some(next_fp);
                        target.changed_at = self.revision;
                    }
                }
            }
            let finished = self.nodes.get_mut_at(index).ok_or(MemoError::MissingNode)?;
            finished.verified_at = self.revision;
            finished.state = EvalState::Idle;
            let _ = stack.pop();
        }
        Ok(())
    }

    /// Verify the reachable subgraph in dependency order, reusing current results.
    /// Within a revision, caching pure child results is monotonic. Completed
    /// children stay valid even if a parent cannot allocate temporary storage.
    /// Every error clears all active traversal marks before returning.
    pub fn eval(&mut self, key: &K) -> Result<&V, MemoError>
    using alloc: Alloc<'_>
    where
        V: PartialEq + Hash,
    {
        let root = *self.index.get(key).ok_or(MemoError::MissingNode)?;
        let node = self.nodes.as_slice().get(root).ok_or(MemoError::MissingNode)?;
        if node.verified_at != self.revision || node.value.is_none() {
            let mut stack = Vec::new();
            let result = self.verify(root, &mut stack);
            while let Some(frame) = stack.pop() {
                if let Some(active) = self.nodes.get_mut_at(frame.index) {
                    active.state = EvalState::Idle;
                }
            }
            stack.drop_with(alloc);
            result?;
        }
        self.nodes.as_slice().get(root).and_then(|n| n.value.as_ref()).ok_or(MemoError::MissingNode)
    }
}

#[cfg(test)]
mod tests {
    use super::{EvalState, Memo, MemoCell, MemoError, MemoGraph, Revision, fingerprint};
    use blaze_own::DropWith;
    use core::hash::{Hash, Hasher};

    fn parity(value: &i64) -> i64 / {} {
        *value % 2
    }

    fn node_parity(args: &[&i64]) -> i64 / {} {
        parity(&sum(args))
    }

    fn scale(args: &[&i64]) -> i64 / {} {
        sum(args).wrapping_mul(100)
    }

    fn sum(args: &[&i64]) -> i64 / {} {
        args.iter().fold(0_i64, |total, value| total.wrapping_add(**value))
    }

    #[test]
    fn memo_single_cell_hits_and_early_cutoff() {
        let mut memo = Memo::new(parity);
        assert_eq!(memo.output_fingerprint(), None);
        assert_eq!(memo.eval(&10), &0);
        assert_eq!(memo.eval(&10), &0);
        assert_eq!(memo.hits(), 1);
        assert_eq!(memo.eval(&12), &0);
        assert_eq!(memo.output_fingerprint(), Some(fingerprint(&0_i64)));
        assert_eq!(memo.recomputations(), 2);
        assert_eq!(memo.changed_count(), 1);
        assert_eq!(memo.eval(&13), &1);
        assert_eq!(memo.changed_count(), 2);
        memo.invalidate();
        assert_eq!(memo.output_fingerprint(), None);
        assert_eq!(memo.eval(&13), &1);
        assert_eq!(memo.recomputations(), 4);
    }

    #[test]
    fn memo_constant_hash_does_not_return_stale_value() {
        #[derive(Clone, PartialEq)]
        struct Key(i64);

        impl Hash for Key {
            fn hash<H: Hasher>(&self, state: &mut H) {
                state.write_u8(0);
            }
        }

        fn compute(key: &Key) -> i64 / {} {
            parity(&key.0)
        }

        let mut memo = Memo::new(compute);
        assert_eq!(fingerprint(&Key(1)), fingerprint(&Key(2)));
        assert_eq!(memo.eval(&Key(1)), &1);
        assert_eq!(memo.eval(&Key(2)), &0);
        assert_eq!(memo.eval(&Key(4)), &0);
        assert_eq!(memo.eval(&Key(4)), &0);
        assert_eq!(memo.hits(), 1);
        assert_eq!(memo.recomputations(), 3);
        assert_eq!(memo.changed_count(), 2);
    }

    #[test]
    fn memo_cell_multi_key_caches_and_invalidates() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut cell = MemoCell::new(parity);
            assert!(cell.is_empty());
            assert_eq!(cell.eval(10), Ok(&0));
            assert_eq!(cell.eval(11), Ok(&1));
            assert_eq!(cell.fingerprints(&11), Some((fingerprint(&11_i64), fingerprint(&1_i64))));
            assert_eq!(cell.eval(10), Ok(&0));
            assert_eq!(cell.len(), 2);
            assert_eq!(cell.hits(), 1);
            assert_eq!(cell.recomputations(), 2);
            assert!(cell.invalidate(&10));
            assert!(!cell.invalidate(&10));
            assert_eq!(cell.get(&10), None);
            assert_eq!(cell.get(&11), Some(&1));
            assert_eq!(cell.eval(10), Ok(&0));
            assert_eq!(cell.recomputations(), 3);
            cell.clear();
            assert!(cell.is_empty());
            cell.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_early_cutoff_skips_downstream_recomputation() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.set_input("A", 10), Ok(true));
            assert_eq!(graph.define_derived("B", &["A"], node_parity), Ok(()));
            assert_eq!(graph.define_derived("C", &["B"], scale), Ok(()));
            assert_eq!(graph.eval(&"C"), Ok(&0));
            let first = graph.revision();
            assert_eq!(graph.set_input("A", 12), Ok(true));
            assert_eq!(graph.eval(&"C"), Ok(&0));
            assert_eq!(graph.recomputations(&"B"), Some(2));
            assert_eq!(graph.changed_at(&"B"), Some(first));
            assert_eq!(graph.recomputations(&"C"), Some(1));
            assert_eq!(graph.verified_at(&"C"), Some(graph.revision()));
            assert_eq!(graph.set_input("A", 13), Ok(true));
            assert_eq!(graph.eval(&"C"), Ok(&100));
            assert_eq!(graph.recomputations(&"B"), Some(3));
            assert_eq!(graph.recomputations(&"C"), Some(2));
            assert_eq!(graph.changed_at(&"C"), Some(graph.revision()));
            graph.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_diamond_dag_computes_shared_node_once() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.set_input("input", 3), Ok(true));
            assert_eq!(graph.define_derived("A", &["input"], sum), Ok(()));
            assert_eq!(graph.define_derived("B", &["A"], node_parity), Ok(()));
            assert_eq!(graph.define_derived("C", &["A"], scale), Ok(()));
            assert_eq!(graph.define_derived("D", &["B", "C"], sum), Ok(()));
            assert_eq!(graph.eval(&"D"), Ok(&301));
            assert_eq!(graph.eval(&"D"), Ok(&301));
            assert_eq!(graph.recomputations(&"A"), Some(1));
            assert_eq!(graph.recomputations(&"D"), Some(1));
            graph.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_detects_direct_and_indirect_cycles_without_poisoning() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.define_derived("A", &["A"], sum), Ok(()));
            assert_eq!(graph.eval(&"A"), Err(MemoError::Cycle));
            assert_eq!(graph.define_derived("A", &["B"], sum), Ok(()));
            assert_eq!(graph.define_derived("B", &["C"], sum), Ok(()));
            assert_eq!(graph.define_derived("C", &["A"], sum), Ok(()));
            assert_eq!(graph.define_derived("D", &[], sum), Ok(()));
            assert_eq!(graph.eval(&"A"), Err(MemoError::Cycle));
            assert_eq!(graph.eval(&"D"), Ok(&0));
            assert_eq!(graph.set_input("C", 7), Ok(true));
            assert_eq!(graph.eval(&"A"), Ok(&7));
            graph.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_missing_dependency_returns_typed_error_without_poisoning() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.define_derived("A", &["B"], sum), Ok(()));
            assert_eq!(graph.define_derived("B", &["C"], sum), Ok(()));
            assert_eq!(graph.eval(&"C"), Err(MemoError::MissingNode));
            assert_eq!(graph.eval(&"A"), Err(MemoError::MissingNode));
            assert_eq!(graph.set_input("C", 5), Ok(true));
            assert_eq!(graph.eval(&"A"), Ok(&5));
            graph.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_unchanged_input_does_not_bump_revision() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            assert!(graph.is_empty());
            assert_eq!(graph.set_input("A", 10_i64), Ok(true));
            let first = graph.revision();
            assert_eq!(graph.set_input("A", 10), Ok(false));
            assert_eq!(graph.revision(), first);
            assert_eq!(graph.len(), 1);
            assert_eq!(graph.changed_at(&"A"), Some(first));
            graph.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_revision_overflow_preserves_input() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            graph.revision = Revision(u64::MAX - 1);
            assert_eq!(graph.set_input("A", 1_i64), Ok(true));
            assert_eq!(graph.set_input("A", 2), Err(MemoError::RevisionOverflow));
            assert_eq!(graph.revision(), Revision(u64::MAX));
            assert_eq!(graph.eval(&"A"), Ok(&1));
            graph.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_mid_traversal_oom_clears_active_nodes_and_keeps_completed_children() {
        let scratch = blaze_own::Inline::<8192>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.define_derived(0_u8, &[], sum), Ok(()));
            assert_eq!(graph.define_derived(1, &[0; 128], sum), Ok(()));
            assert_eq!(graph.define_derived(2, &[1], sum), Ok(()));

            // Leave room for the DFS stack but not 128 argument references.
            let mut pressure = crate::cap::Vec::<u8>::new();
            assert_eq!(pressure.try_reserve_exact(scratch.remaining() - 256), Ok(()));
            assert!(matches!(graph.eval(&2), Err(MemoError::Alloc(_))));
            assert_eq!(graph.recomputations(&0), Some(1));
            assert_eq!(graph.recomputations(&1), Some(0));
            assert!(graph.nodes.as_slice().iter().all(|node| node.state == EvalState::Idle));
            assert_eq!(graph.eval(&0), Ok(&0));

            pressure.drop_with(handle);
            assert_eq!(graph.eval(&2), Ok(&0));
            assert_eq!(graph.recomputations(&0), Some(1));
            graph.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_allocation_failures_preserve_definition_and_allow_retry() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.set_input("A", 3), Ok(true));
            assert_eq!(graph.define_derived("B", &["A"], scale), Ok(()));
            assert_eq!(graph.eval(&"B"), Ok(&300));
            let first = graph.revision();
            assert!(matches!(
                graph.define_derived("B", &["A"; 1024], sum),
                Err(MemoError::Alloc(_))
            ));
            assert_eq!(graph.revision(), first);
            assert_eq!(graph.eval(&"B"), Ok(&300));

            assert_eq!(graph.set_input("A", 4), Ok(true));
            let mut pressure = crate::cap::Vec::<u8>::new();
            assert_eq!(pressure.try_reserve_exact(scratch.remaining()), Ok(()));
            assert!(matches!(graph.eval(&"B"), Err(MemoError::Alloc(_))));
            pressure.drop_with(handle);
            assert_eq!(graph.eval(&"B"), Ok(&400));
            graph.drop_with(handle);
        }
    }

    #[test]
    fn memo_graph_redefinition_checks_even_empty_deps_and_preserves_cutoff() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = crate::cap::Erased::new(&scratch);
        let handle = erased.handle();
        with alloc = handle {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.set_input("A", 10), Ok(true));
            assert_eq!(graph.define_derived("B", &["A"], node_parity), Ok(()));
            assert_eq!(graph.define_derived("C", &["B"], scale), Ok(()));
            assert_eq!(graph.eval(&"C"), Ok(&0));
            let first = graph.revision();
            assert_eq!(graph.define_derived("B", &[], sum), Ok(()));
            assert_eq!(graph.eval(&"C"), Ok(&0));
            assert_eq!(graph.recomputations(&"B"), Some(2));
            assert_eq!(graph.changed_at(&"B"), Some(first));
            assert_eq!(graph.recomputations(&"C"), Some(1));
            assert_eq!(graph.define_derived("B", &["A"], sum), Ok(()));
            assert_eq!(graph.eval(&"C"), Ok(&1000));
            assert_eq!(graph.recomputations(&"C"), Some(2));
            graph.drop_with(handle);
        }
    }
}
