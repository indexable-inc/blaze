//! Caching is a library. The effect row excludes outside state and I/O, so the
//! handle sees every input and child answer used by a question.
//!
//! ```
//! use blaze_memo::{AskError, Handle, Question, Store};
//! use blaze_reflect::{CodeDigest, FnInfo, ReflectFn};
//! #[derive(Clone, Copy, Debug, Eq, PartialEq)] struct Read;
//! impl ReflectFn for Read {
//!     const INFO: FnInfo = FnInfo { name: "read", params: &[], return_ty: "Answer",
//!         is_pure: true, code_digest: CodeDigest::from_bytes([1; 32]) };
//! }
//! impl Question<u32, u32> for Read {
//!     fn compute(self, h: &mut Handle<'_, u32, u32, Self>, k: u32) -> Result<u32, AskError<u32, Self>>
//!     { Ok(h.input(k)?.unwrap_or(0)) }
//! }
//! let space = blaze_own::Inline::<1024>::new();
//! let erased = blaze_own::Erased::new(&space);
//! let mut s = Store::new(erased.handle(), 3).unwrap();
//! s.set_input(1, 7).unwrap(); assert_eq!(s.ask(Read, 1), Ok(7)); s.free();
//! ```
//!
//! The sample digest stands for the code identity supplied by ReflectFn.
//! Use MemoGraph when dependencies are runtime definitions, traversal must be
//! iterative, or answers must be borrowed.
//!
//! Fingerprints frame the writes made by core's Hash implementations. They are
//! local to this program, since Hash does not promise a stable wire format.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(allocator_ext, custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

mod tracked;
pub use tracked::{AskError, Handle, Question, Store};

use core::fmt;
use core::hash::{Hash, Hasher};

use blaze_hash::cap::{Entry, Map};
use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec, replace_linear};

use blaze_digest::{BLAKE3_LEN, Blake3};
use blaze_reflect::{CodeDigest, ReflectFn};

/// The empty effect row excludes computations with observable side effects.
pub type PureCompute<In, Out> = pure fn(&In) -> Out;
/// Arguments follow the order of the node's declared dependencies.
pub type PureNodeCompute<V> = pure fn(&[&V]) -> V;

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
        let len = blaze_int::Cast::<usize, u64>::widen(bytes.len());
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

pub const QUERY_KEY_DOMAIN: &str = "bstd::memo::query_key::v1";

/// Lookup key for a concrete implementation and an input fingerprint.
/// Equal keys do not imply equal inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QueryKey([u8; BLAKE3_LEN]);

impl QueryKey {
    pub fn derive(code: CodeDigest, input: Fingerprint) -> Self {
        let mut hash = Blake3::new_derive_key(QUERY_KEY_DOMAIN);
        hash.update(code.as_bytes()).update(input.as_bytes());
        Self(hash.finalize())
    }

    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Record function heads, bodies, constants or impl buckets. Keep expression
/// and AST node visits out of the query store.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum GrainHint {
    Item,
}

/// Direct reads of one caller, in evaluation order, including repeated hits.
/// Use the same allocator for growth and teardown.
#[blaze::linear]
pub struct ReadRecorder {
    keys: Vec<QueryKey>,
    recomputations: u64,
}

impl ReadRecorder {
    pub const fn new() -> Self {
        Self { keys: Vec::new(), recomputations: 0 }
    }

    pub fn record(&mut self, key: QueryKey, grain: GrainHint) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        match grain {
            GrainHint::Item => self.keys.try_push(key).map_err(|refused| refused.why),
        }
    }

    pub fn as_slice(&self) -> &[QueryKey] {
        self.keys.as_slice()
    }

    pub fn len(&self) -> usize {
        self.keys.len()
    }

    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// Number of query bodies run through this recorder since the last clear.
    pub const fn recomputations(&self) -> u64 {
        self.recomputations
    }

    pub fn clear(&mut self) {
        self.keys.clear();
        self.recomputations = 0;
    }
}

impl<'a> DropWith<Alloc<'a>> for ReadRecorder {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.keys.drop_with(alloc);
    }
}

/// Sans-IO access to resident results. A successful put replaces both the
/// value and its direct reads. Allocation failure preserves the old entry.
pub trait QueryStore<V> {
    fn get(&self, key: QueryKey) -> Option<&V>;

    fn put(&mut self, key: QueryKey, value: V, reads: &[QueryKey]) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>;
}

/// Keep the input alongside the result so a lookup can verify equality.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryRecord<In, Out> {
    pub input: In,
    pub output: Out,
}

struct QueryEntry<V> {
    value: V,
    reads: Vec<QueryKey>,
}

/// In-memory store for one arena lifetime. Each key reuses its read buffer
/// up to the longest list seen for that key. Use ordinary drop values for V
/// and the same allocation capability for every put and for drop_with.
#[blaze::linear]
pub struct ArenaQueryStore<V> {
    entries: Map<QueryKey, QueryEntry<V>>,
}

impl<V> ArenaQueryStore<V> {
    pub const fn new() -> Self {
        Self { entries: Map::new() }
    }

    pub fn reads_of(&self, key: QueryKey) -> Option<&[QueryKey]> {
        Some(self.entries.get(&key)?.reads.as_slice())
    }
}

impl<V> QueryStore<V> for ArenaQueryStore<V> {
    fn get(&self, key: QueryKey) -> Option<&V> {
        self.entries.get(&key).map(|entry| &entry.value)
    }

    fn put(&mut self, key: QueryKey, value: V, reads: &[QueryKey]) -> Result<(), AllocFailure>
    using alloc: Alloc<'_>
    {
        // Reserve the slot before allocating reads so insertion is infallible.
        match self.entries.try_entry(key).map_err(|refused| refused.why)? {
            Entry::Occupied(entry) => {
                let previous = entry.into_mut();
                // Growth reserves before changing the length. Shrinking retains
                // capacity even when the new list is empty.
                previous.reads.try_resize(reads.len(), key)?;
                previous.reads.as_mut_slice().copy_from_slice(reads);
                previous.value = value;
            }
            Entry::Vacant(entry) => {
                let reads = Vec::try_from_slice(reads)?;
                let _ = entry.insert(QueryEntry { value, reads });
            }
        }
        Ok(())
    }
}

impl<'a, V> DropWith<Alloc<'a>> for ArenaQueryStore<V> {
    #[blaze::consumes]
    fn drop_with(mut self, alloc: Alloc<'a>) {
        for entry in self.entries.values_mut() {
            replace_linear(&mut entry.reads, Vec::new()).drop_with(alloc);
        }
        self.entries.drop_with(alloc);
    }
}

/// Bind the descriptor and pure function together once per query type.
pub trait PureQuery<In, Out>: ReflectFn {
    const COMPUTE: PureCompute<In, Out>;

    /// Composite queries expose the child keys collected while assembling
    /// their input. Leaf queries have no dependencies.
    fn reads<'input>(_input: &'input In) -> &'input [QueryKey] {
        &[]
    }
}

/// Evaluate one item and record its key in the caller on hits and misses.
/// Input equality must cover all semantic inputs, including child values.
/// A fingerprint collision replaces the slot and records the same caller edge
/// as any other miss. Persistent stores need stable input encodings.
pub fn eval_pure_query<F, In, Out, S>(
    store: &mut S,
    caller: &mut ReadRecorder,
    input: &In,
) -> Result<Out, AllocFailure>
using alloc: Alloc<'_>
where
    F: PureQuery<In, Out>,
    In: Hash + Eq + Clone,
    Out: Clone,
    S: QueryStore<QueryRecord<In, Out>> + ?Sized,
{
    let () = const { assert!(F::INFO.is_pure, "query requires a pure function") };
    let key = QueryKey::derive(F::INFO.code_digest, fingerprint(input));
    // A completed put must always have room for its edge in the caller.
    caller.keys.try_reserve(1)?;
    let value = match store.get(key).filter(|record| record.input == *input) {
        Some(record) => record.output.clone(),
        None => {
            let value = (F::COMPUTE)(input);
            caller.recomputations = caller.recomputations.saturating_add(1);
            let record = QueryRecord { input: input.clone(), output: value.clone() };
            store.put(key, record, F::reads(input))?;
            value
        }
    };
    caller.record(key, GrainHint::Item)?;
    Ok(value)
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
        let owned = Vec::try_from_slice(deps)?;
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
                        frame.next_dep = frame.next_dep.saturating_add(1);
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
    use super::{
        ArenaQueryStore, EvalState, Memo, MemoCell, MemoError, MemoGraph, PureCompute, PureQuery,
        QueryKey, QueryRecord, QueryStore, ReadRecorder, Revision, eval_pure_query, fingerprint,
    };
    use blaze_reflect::{CodeDigest, FnInfo, FnParamInfo, ReflectFn};
    use blaze_own::DropWith;
    use core::hash::{Hash, Hasher};

    pure fn parity(value: &i64) -> i64 {
        if *value < 0 { (*value & 1).wrapping_neg() } else { *value & 1 }
    }

    struct Original;
    struct Revised;

    impl ReflectFn for Original {
        const INFO: FnInfo = FnInfo {
            name: "parity",
            params: &[FnParamInfo { name: "value", ty_name: "&i64" }],
            return_ty: "i64",
            is_pure: true,
            code_digest: CodeDigest::from_bytes([1; 32]),
        };
    }

    impl PureQuery<i64, i64> for Original {
        const COMPUTE: PureCompute<i64, i64> = parity;
    }

    impl ReflectFn for Revised {
        const INFO: FnInfo = FnInfo {
            code_digest: CodeDigest::from_bytes([2; 32]),
            ..Original::INFO
        };
    }

    pure fn revised_parity(value: &i64) -> i64 {
        *value & 1
    }

    impl PureQuery<i64, i64> for Revised {
        const COMPUTE: PureCompute<i64, i64> = revised_parity;
    }

    #[test]
    fn query_hits_skip_calls_and_code_changes_force_recomputation() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut store = ArenaQueryStore::<QueryRecord<i64, i64>>::new();
            let mut reads = ReadRecorder::new();
            let input = -3_i64;
            let old = QueryKey::derive(Original::INFO.code_digest, fingerprint(&input));
            let new = QueryKey::derive(Revised::INFO.code_digest, fingerprint(&input));
            assert_ne!(old, new);
            assert_eq!(old, QueryKey::from_bytes(*old.as_bytes()));
            assert_ne!(old, QueryKey::derive(Original::INFO.code_digest, fingerprint(&3_i64)));
            assert_eq!(eval_pure_query::<Original, _, _, _>(&mut store, &mut reads, &input), Ok(-1));
            assert_eq!(eval_pure_query::<Original, _, _, _>(&mut store, &mut reads, &input), Ok(-1));
            assert_eq!(reads.recomputations(), 1);
            // Neither parity implementation can produce this cached result.
            let sentinel = QueryRecord { input, output: 999 };
            assert_eq!(store.put(old, sentinel, &[]), Ok(()));
            assert_eq!(eval_pure_query::<Original, _, _, _>(&mut store, &mut reads, &input), Ok(999));
            assert_eq!(reads.recomputations(), 1);
            assert_eq!(eval_pure_query::<Revised, _, _, _>(&mut store, &mut reads, &input), Ok(1));
            assert_eq!(reads.recomputations(), 2);
            assert_eq!(reads.as_slice(), &[old, old, old, new]);
            assert_eq!(store.reads_of(old), Some([].as_slice()));
            assert_eq!(store.get(new), Some(&QueryRecord { input, output: 1 }));
            reads.drop_with(alloc);
            store.drop_with(alloc);
        }
    }

    #[derive(Clone, Hash, PartialEq, Eq)]
    struct ParentInput {
        child: i64,
        keys: [QueryKey; 1],
    }

    struct Parent;

    impl ReflectFn for Parent {
        const INFO: FnInfo = FnInfo {
            name: "double",
            params: &[FnParamInfo { name: "input", ty_name: "&ParentInput" }],
            code_digest: CodeDigest::from_bytes([3; 32]),
            ..Original::INFO
        };
    }

    pure fn double(input: &ParentInput) -> i64 {
        input.child.wrapping_mul(2)
    }

    impl PureQuery<ParentInput, i64> for Parent {
        const COMPUTE: PureCompute<ParentInput, i64> = double;

        fn reads<'input>(input: &'input ParentInput) -> &'input [QueryKey] {
            &input.keys
        }
    }

    #[test]
    fn query_store_owns_direct_reads_after_caller_clear() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut child_store = ArenaQueryStore::<QueryRecord<i64, i64>>::new();
            let mut store = ArenaQueryStore::<QueryRecord<ParentInput, i64>>::new();
            let mut children = ReadRecorder::new();
            let mut caller = ReadRecorder::new();
            let child = eval_pure_query::<Original, _, _, _>(
                &mut child_store, &mut children, &3_i64,
            ).expect("child query");
            let child_key = QueryKey::derive(Original::INFO.code_digest, fingerprint(&3_i64));
            let keys = children.as_slice().try_into().expect("one child");
            let input = ParentInput { child, keys };
            let parent = QueryKey::derive(Parent::INFO.code_digest, fingerprint(&input));
            assert_eq!(eval_pure_query::<Parent, _, _, _>(&mut store, &mut caller, &input), Ok(2));
            assert_eq!(children.len(), 1);
            children.clear();
            assert!(children.is_empty());
            assert_eq!(caller.as_slice(), &[parent]);
            assert_eq!(store.reads_of(parent), Some([child_key].as_slice()));
            child_store.drop_with(alloc);
            caller.drop_with(alloc);
            children.drop_with(alloc);
            store.drop_with(alloc);
        }
    }

    #[test]
    fn query_store_reuses_read_capacity_and_preserves_entries_on_failure() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut store = ArenaQueryStore::<i64>::new();
            let parent = QueryKey::from_bytes([1; 32]);
            let child = QueryKey::from_bytes([2; 32]);
            let changed = QueryKey::from_bytes([3; 32]);
            assert!(store.put(parent, 4, &[child; 256]).is_err());
            assert_eq!(store.get(parent), None);
            assert_eq!(store.reads_of(parent), None);
            assert_eq!(store.put(parent, 2, &[child]), Ok(()));
            assert!(store.put(parent, 4, &[child; 256]).is_err());
            assert_eq!(store.get(parent), Some(&2));
            assert_eq!(store.reads_of(parent), Some([child].as_slice()));
            assert_eq!(store.put(parent, 3, &[changed, child]), Ok(()));
            let used = scratch.used();
            for _ in 0..256 {
                assert_eq!(store.put(parent, 4, &[]), Ok(()));
                assert_eq!(store.get(parent), Some(&4));
                assert_eq!(store.reads_of(parent), Some([].as_slice()));
                assert_eq!(store.put(parent, 3, &[child, changed]), Ok(()));
                assert_eq!(store.get(parent), Some(&3));
                assert_eq!(store.reads_of(parent), Some([child, changed].as_slice()));
            }
            assert_eq!(scratch.used(), used);
            store.drop_with(alloc);
        }
    }

    pure fn node_parity(args: &[&i64]) -> i64 {
        parity(&add_pair(args))
    }

    pure fn scale(args: &[&i64]) -> i64 {
        add_pair(args).wrapping_mul(100)
    }

    pure fn add_pair(args: &[&i64]) -> i64 {
        let a = args.first().map_or(0_i64, |v| **v);
        let b = args.get(1).map_or(0_i64, |v| **v);
        a.wrapping_add(b)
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

    #[derive(Clone, PartialEq, Eq)]
    struct Key(i64);

    impl Hash for Key {
        fn hash<H: Hasher>(&self, state: &mut H) {
            state.write_u8(0);
        }
    }

    pure fn key_parity(key: &Key) -> i64 {
        parity(&key.0)
    }

    struct KeyParity;

    impl ReflectFn for KeyParity {
        const INFO: FnInfo = FnInfo {
            name: "key_parity",
            params: &[FnParamInfo { name: "key", ty_name: "&Key" }],
            code_digest: CodeDigest::from_bytes([4; 32]),
            ..Original::INFO
        };
    }

    impl PureQuery<Key, i64> for KeyParity {
        const COMPUTE: PureCompute<Key, i64> = key_parity;
    }

    #[test]
    fn query_constant_hash_checks_input_before_reusing_output() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut store = ArenaQueryStore::<QueryRecord<Key, i64>>::new();
            let mut reads = ReadRecorder::new();
            assert_eq!(fingerprint(&Key(1)), fingerprint(&Key(2)));
            let key = QueryKey::derive(KeyParity::INFO.code_digest, fingerprint(&Key(1)));
            for (input, expected) in [(1, 1), (2, 0), (1, 1), (1, 1)] {
                let result =
                    eval_pure_query::<KeyParity, _, _, _>(&mut store, &mut reads, &Key(input));
                assert_eq!(result, Ok(expected));
            }
            assert_eq!(reads.recomputations(), 3);
            assert_eq!(reads.as_slice(), &[key; 4]);
            reads.drop_with(alloc);
            store.drop_with(alloc);
        }
    }

    #[test]
    fn memo_constant_hash_does_not_return_stale_value() {
        let mut memo = Memo::new(key_parity);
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
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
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
            cell.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_early_cutoff_skips_downstream_recomputation() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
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
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_diamond_dag_computes_shared_node_once() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.set_input("input", 3), Ok(true));
            assert_eq!(graph.define_derived("A", &["input"], add_pair), Ok(()));
            assert_eq!(graph.define_derived("B", &["A"], node_parity), Ok(()));
            assert_eq!(graph.define_derived("C", &["A"], scale), Ok(()));
            assert_eq!(graph.define_derived("D", &["B", "C"], add_pair), Ok(()));
            assert_eq!(graph.eval(&"D"), Ok(&301));
            assert_eq!(graph.eval(&"D"), Ok(&301));
            assert_eq!(graph.recomputations(&"A"), Some(1));
            assert_eq!(graph.recomputations(&"D"), Some(1));
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_detects_direct_and_indirect_cycles_without_poisoning() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.define_derived("A", &["A"], add_pair), Ok(()));
            assert_eq!(graph.eval(&"A"), Err(MemoError::Cycle));
            assert_eq!(graph.define_derived("A", &["B"], add_pair), Ok(()));
            assert_eq!(graph.define_derived("B", &["C"], add_pair), Ok(()));
            assert_eq!(graph.define_derived("C", &["A"], add_pair), Ok(()));
            assert_eq!(graph.define_derived("D", &[], add_pair), Ok(()));
            assert_eq!(graph.eval(&"A"), Err(MemoError::Cycle));
            assert_eq!(graph.eval(&"D"), Ok(&0));
            assert_eq!(graph.set_input("C", 7), Ok(true));
            assert_eq!(graph.eval(&"A"), Ok(&7));
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_missing_dependency_returns_typed_error_without_poisoning() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.define_derived("A", &["B"], add_pair), Ok(()));
            assert_eq!(graph.define_derived("B", &["C"], add_pair), Ok(()));
            assert_eq!(graph.eval(&"C"), Err(MemoError::MissingNode));
            assert_eq!(graph.eval(&"A"), Err(MemoError::MissingNode));
            assert_eq!(graph.set_input("C", 5), Ok(true));
            assert_eq!(graph.eval(&"A"), Ok(&5));
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_unchanged_input_does_not_bump_revision() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut graph = MemoGraph::new();
            assert!(graph.is_empty());
            assert_eq!(graph.set_input("A", 10_i64), Ok(true));
            let first = graph.revision();
            assert_eq!(graph.set_input("A", 10), Ok(false));
            assert_eq!(graph.revision(), first);
            assert_eq!(graph.len(), 1);
            assert_eq!(graph.changed_at(&"A"), Some(first));
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_revision_overflow_preserves_input() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut graph = MemoGraph::new();
            graph.revision = Revision(u64::MAX - 1);
            assert_eq!(graph.set_input("A", 1_i64), Ok(true));
            assert_eq!(graph.set_input("A", 2), Err(MemoError::RevisionOverflow));
            assert_eq!(graph.revision(), Revision(u64::MAX));
            assert_eq!(graph.eval(&"A"), Ok(&1));
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_mid_traversal_oom_clears_active_nodes_and_keeps_completed_children() {
        let scratch = blaze_own::Inline::<8192>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.define_derived(0_u8, &[], add_pair), Ok(()));
            assert_eq!(graph.define_derived(1, &[0; 128], add_pair), Ok(()));
            assert_eq!(graph.define_derived(2, &[1], add_pair), Ok(()));

            // Leave room for the DFS stack but not 128 argument references.
            let mut pressure = blaze_own::cap::Vec::<u8>::new();
            assert_eq!(pressure.try_reserve_exact(scratch.remaining().saturating_sub(256)), Ok(()));
            assert!(matches!(graph.eval(&2), Err(MemoError::Alloc(_))));
            assert_eq!(graph.recomputations(&0), Some(1));
            assert_eq!(graph.recomputations(&1), Some(0));
            assert!(graph.nodes.as_slice().iter().all(|node| node.state == EvalState::Idle));
            assert_eq!(graph.eval(&0), Ok(&0));

            pressure.drop_with(alloc);
            assert_eq!(graph.eval(&2), Ok(&0));
            assert_eq!(graph.recomputations(&0), Some(1));
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_allocation_failures_preserve_definition_and_allow_retry() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.set_input("A", 3), Ok(true));
            assert_eq!(graph.define_derived("B", &["A"], scale), Ok(()));
            assert_eq!(graph.eval(&"B"), Ok(&300));
            let first = graph.revision();
            assert!(matches!(
                graph.define_derived("B", &["A"; 1024], add_pair),
                Err(MemoError::Alloc(_))
            ));
            assert_eq!(graph.revision(), first);
            assert_eq!(graph.eval(&"B"), Ok(&300));

            assert_eq!(graph.set_input("A", 4), Ok(true));
            let mut pressure = blaze_own::cap::Vec::<u8>::new();
            assert_eq!(pressure.try_reserve_exact(scratch.remaining()), Ok(()));
            assert!(matches!(graph.eval(&"B"), Err(MemoError::Alloc(_))));
            pressure.drop_with(alloc);
            assert_eq!(graph.eval(&"B"), Ok(&400));
            graph.drop_with(alloc);
        }
    }

    #[test]
    fn memo_graph_redefinition_checks_even_empty_deps_and_preserves_cutoff() {
        let scratch = blaze_own::Inline::<4096>::new();
        let erased = blaze_own::Erased::new(&scratch);
        with alloc = erased.handle() {
            let mut graph = MemoGraph::new();
            assert_eq!(graph.set_input("A", 10), Ok(true));
            assert_eq!(graph.define_derived("B", &["A"], node_parity), Ok(()));
            assert_eq!(graph.define_derived("C", &["B"], scale), Ok(()));
            assert_eq!(graph.eval(&"C"), Ok(&0));
            let first = graph.revision();
            assert_eq!(graph.define_derived("B", &[], add_pair), Ok(()));
            assert_eq!(graph.eval(&"C"), Ok(&0));
            assert_eq!(graph.recomputations(&"B"), Some(2));
            assert_eq!(graph.changed_at(&"B"), Some(first));
            assert_eq!(graph.recomputations(&"C"), Some(1));
            assert_eq!(graph.define_derived("B", &["A"], add_pair), Ok(()));
            assert_eq!(graph.eval(&"C"), Ok(&1000));
            assert_eq!(graph.recomputations(&"C"), Some(2));
            graph.drop_with(alloc);
        }
    }
}
