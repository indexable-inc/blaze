//! Queryable explicit [`StateRoot`] over [`StateSchema`], deterministic CBOR snapshotting and
//! restoration, RFC 6901 / JSONPath / `blaze-tab` live queries, and iterative snapshot diffing.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_cbor::Limits as CborLimits;
use blaze_data::pointer::{self, PathLimits};
use blaze_data::{Cursor, Int, Map, Shape, Value};
use blaze_format_core::SchemaHash;
use blaze_ids::ContentId;
use blaze_own::{Erased, String as OwnString, TextHead, Vec as OwnVec};

use crate::StateError;
use crate::schema::{SchemaDesc, StateSchema};
use crate::vfs_tx::CommittedGen;

/// BLAKE3 domain for content-addressing deterministic CBOR [`StateSnapshot`] payloads.
pub const SNAPSHOT_DOMAIN: &str = "blaze state snapshot 1";

/// Deterministic canonical CBOR snapshot of a [`StateRoot`], stamped with its [`SchemaHash`],
/// generation counter, optional 1-to-1 [`CommittedGen`] Git provenance, and content [`ContentId`].
pub struct StateSnapshot<A: Allocator> {
    pub committed: Option<CommittedGen>,
    pub schema_hash: SchemaHash,
    pub generation: u64,
    pub cbor: OwnVec<u8, A>,
    pub digest: ContentId,
    pub preserved_unknown: Map<A>,
}

impl<A: Allocator + Clone> Clone for StateSnapshot<A> {
    fn clone(&self) -> Self {
        Self {
            committed: self.committed,
            schema_hash: self.schema_hash,
            generation: self.generation,
            cbor: self.cbor.clone(),
            digest: self.digest,
            preserved_unknown: self.preserved_unknown.clone(),
        }
    }
}

impl<A: Allocator> PartialEq for StateSnapshot<A> {
    fn eq(&self, other: &Self) -> bool {
        self.committed == other.committed
            && self.schema_hash == other.schema_hash
            && self.generation == other.generation
            && self.digest == other.digest
            && self.cbor.as_slice() == other.cbor.as_slice()
            && self.preserved_unknown == other.preserved_unknown
    }
}

impl<A: Allocator> Eq for StateSnapshot<A> {}

impl<A: Allocator> fmt::Debug for StateSnapshot<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StateSnapshot")
            .field("committed", &self.committed)
            .field("schema_hash", &self.schema_hash)
            .field("generation", &self.generation)
            .field("cbor_len", &self.cbor.len())
            .field("digest", &self.digest)
            .field("preserved_unknown", &self.preserved_unknown)
            .finish()
    }
}

/// Decoded components of a canonical CBOR [`StateSnapshot`] envelope.
pub(crate) struct DecodedEnvelope<A: Allocator> {
    pub committed: Option<CommittedGen>,
    pub schema_hash: SchemaHash,
    pub generation: u64,
    pub value: Value<A>,
    pub preserved_unknown: Map<A>,
    pub digest: ContentId,
}

/// Encode a canonical CBOR snapshot envelope (`schema_hash`, `generation`, `value`, optional
/// `unknown`, optional `committed`) and compute its [`ContentId`] under [`SNAPSHOT_DOMAIN`].
pub(crate) fn encode_snapshot_envelope<A: Allocator + Copy>(
    schema_hash: SchemaHash,
    generation: u64,
    committed: Option<CommittedGen>,
    value: Value<A>,
    preserved_unknown: &Map<A>,
    max_bytes: usize,
    alloc: A,
) -> Result<StateSnapshot<A>, StateError> {
    let mut env = Map::new_in(alloc);

    let mut hash_bytes = OwnVec::try_with_capacity_in(32, alloc)?;
    hash_bytes.try_extend_from_slice(&schema_hash.0.0)?;
    let _ = env.insert(OwnString::try_from_str_in("schema_hash", alloc)?, Value::Bytes(hash_bytes));

    let _ = env.insert(
        OwnString::try_from_str_in("generation", alloc)?,
        Value::Int(Int::from_u64(generation)),
    );

    if let Some(cg) = committed {
        let mut cm = Map::new_in(alloc);
        let _ = cm.insert(
            OwnString::try_from_str_in("generation", alloc)?,
            Value::Int(Int::from_u64(cg.generation)),
        );
        let mut cb3 = OwnVec::try_with_capacity_in(32, alloc)?;
        cb3.try_extend_from_slice(&cg.commit_b3.0)?;
        let _ = cm.insert(OwnString::try_from_str_in("commit_b3", alloc)?, Value::Bytes(cb3));

        let mut coid = OwnVec::try_with_capacity_in(20, alloc)?;
        coid.try_extend_from_slice(&cg.commit_oid)?;
        let _ = cm.insert(OwnString::try_from_str_in("commit_oid", alloc)?, Value::Bytes(coid));

        let mut wt = OwnVec::try_with_capacity_in(32, alloc)?;
        wt.try_extend_from_slice(&cg.work_tree_b3.0)?;
        let _ = cm.insert(OwnString::try_from_str_in("work_tree_b3", alloc)?, Value::Bytes(wt));

        let _ = env.insert(OwnString::try_from_str_in("committed", alloc)?, Value::Map(cm));
    }

    if !preserved_unknown.is_empty() {
        let _ = env.insert(
            OwnString::try_from_str_in("unknown", alloc)?,
            Value::Map(preserved_unknown.copy_in(alloc)),
        );
    }

    let _ = env.insert(OwnString::try_from_str_in("value", alloc)?, value);

    let root_val = Value::Map(env);
    let cbor = blaze_cbor::to_vec_in(&root_val, alloc);
    if cbor.len() > max_bytes {
        return Err(StateError::SnapshotTooLarge { len: cbor.len(), limit: max_bytes });
    }
    let digest = ContentId::of(SNAPSHOT_DOMAIN, cbor.as_slice());

    Ok(StateSnapshot {
        committed,
        schema_hash,
        generation,
        cbor,
        digest,
        preserved_unknown: preserved_unknown.copy_in(alloc),
    })
}

/// Strictly decode a canonical CBOR [`StateSnapshot`] envelope, optionally verifying its
/// expected [`ContentId`] before parsing.
pub(crate) fn decode_snapshot_envelope<A: Allocator + Copy>(
    bytes: &[u8],
    expected_digest: Option<ContentId>,
    limits: CborLimits,
    alloc: A,
) -> Result<DecodedEnvelope<A>, StateError> {
    let actual_digest = ContentId::of(SNAPSHOT_DOMAIN, bytes);
    if let Some(wanted) = expected_digest
        && actual_digest != wanted
    {
        return Err(StateError::DigestMismatch { found: actual_digest, wanted });
    }

    let doc = blaze_cbor::read_in(bytes, limits, alloc)?;
    let root = Cursor::root(&doc, alloc);

    root.fields(|f| -> Result<DecodedEnvelope<A>, StateError> {
        let hash_cursor = f.cursor("schema_hash")?;
        let hash_slice = hash_cursor.bytes()?;
        let Ok(hash_arr): Result<[u8; 32], _> = hash_slice.try_into() else {
            return Err(StateError::from_shape(
                &hash_cursor.invalid("SchemaHash", &"expected 32-byte BLAKE3 schema hash"),
            ));
        };
        let schema_hash = SchemaHash(ContentId(hash_arr));

        let generation: u64 = f.take("generation")?;

        let committed = match f.cursor_opt("committed")? {
            Some(cc) if !cc.is_null() => Some(decode_committed_gen(&cc)?),
            _ => None,
        };

        let preserved_unknown = match f.cursor_opt("unknown")? {
            Some(uc) if !uc.is_null() => uc.map()?.copy_in(alloc),
            _ => Map::new_in(alloc),
        };

        let value = f.cursor("value")?.value().copy_in(alloc);

        Ok(DecodedEnvelope {
            committed,
            schema_hash,
            generation,
            value,
            preserved_unknown,
            digest: actual_digest,
        })
    })
}

fn decode_committed_gen<A: Allocator + Copy>(
    cursor: &Cursor<'_, '_, A>,
) -> Result<CommittedGen, StateError> {
    cursor.fields(|f| -> Result<CommittedGen, StateError> {
        let generation: u64 = f.take("generation")?;
        let cb3_c = f.cursor("commit_b3")?;
        let Ok(cb3): Result<[u8; 32], _> = cb3_c.bytes()?.try_into() else {
            return Err(StateError::from_shape(
                &cb3_c.invalid("ContentId", &"expected 32-byte commit_b3"),
            ));
        };
        let coid_c = f.cursor("commit_oid")?;
        let Ok(commit_oid): Result<[u8; 20], _> = coid_c.bytes()?.try_into() else {
            return Err(StateError::from_shape(
                &coid_c.invalid("Oid", &"expected 20-byte SHA-1 commit_oid"),
            ));
        };
        let wt_c = f.cursor("work_tree_b3")?;
        let Ok(wt): Result<[u8; 32], _> = wt_c.bytes()?.try_into() else {
            return Err(StateError::from_shape(
                &wt_c.invalid("ContentId", &"expected 32-byte work_tree_b3"),
            ));
        };
        Ok(CommittedGen {
            generation,
            commit_b3: ContentId(cb3),
            commit_oid,
            work_tree_b3: ContentId(wt),
        })
    })
}

/// Live query over a [`StateRoot`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StateQuery<'q> {
    /// RFC 6901 JSON Pointer (`"/players/0/hp"`), delegated to [`blaze_data::pointer::get`].
    Pointer(&'q str),
    /// Bounded JSONPath (`"$.entities[*].pos"`), delegated to [`blaze_data::pointer::query`].
    JsonPath { expr: &'q str, limits: PathLimits },
    /// Full serialized root state value.
    Root,
}

/// Explicit queryable state root wrapper holding the live state `S`, generation counter,
/// optional 1-to-1 [`CommittedGen`] Git provenance, and preserved unknown fields across
/// rollback/downgrade cycles.
pub struct StateRoot<S: StateSchema, A: Allocator + Copy> {
    state: S,
    generation: u64,
    committed: Option<CommittedGen>,
    preserved_unknown: Map<A>,
    alloc: A,
}

impl<S: StateSchema, A: Allocator + Copy> StateRoot<S, A> {
    /// Wrap live state `state` at generation `generation` in allocator `alloc`.
    pub fn new(state: S, generation: u64, alloc: A) -> Self {
        Self {
            state,
            generation,
            committed: None,
            preserved_unknown: Map::new_in(alloc),
            alloc,
        }
    }

    /// Wrap live state `state` pinned to a real Git [`CommittedGen`].
    pub fn with_committed(state: S, committed: CommittedGen, alloc: A) -> Self {
        Self {
            state,
            generation: committed.generation,
            committed: Some(committed),
            preserved_unknown: Map::new_in(alloc),
            alloc,
        }
    }

    #[inline]
    pub fn get(&self) -> &S {
        &self.state
    }

    #[inline]
    pub fn get_mut(&mut self) -> &mut S {
        &mut self.state
    }

    #[inline]
    pub fn into_inner(self) -> S {
        self.state
    }

    #[inline]
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    #[inline]
    pub const fn committed(&self) -> Option<CommittedGen> {
        self.committed
    }

    #[inline]
    pub fn set_committed(&mut self, committed: CommittedGen) {
        self.generation = committed.generation;
        self.committed = Some(committed);
    }

    /// Unknown fields preserved from prior migrations/downgrades for lossless rollback.
    #[inline]
    pub fn preserved_unknown(&self) -> &Map<A> {
        &self.preserved_unknown
    }

    /// Mutable handle to preserved unknown fields.
    #[inline]
    pub fn preserved_unknown_mut(&mut self) -> &mut Map<A> {
        &mut self.preserved_unknown
    }

    /// Build the full self-describing [`SchemaDesc`] for `S`.
    pub fn schema(&self) -> Result<SchemaDesc<A>, StateError> {
        S::schema_desc(self.alloc)
    }

    /// Execute a live structured [`StateQuery`] against this state root, reusing
    /// [`blaze_data::pointer`] with zero duplication.
    pub fn query(&self, q: StateQuery<'_>) -> Result<Value<A>, StateError> {
        let root_val = self.state.to_state_value(self.alloc)?;
        match q {
            StateQuery::Root => Ok(root_val),
            StateQuery::Pointer(ptr) => match pointer::get(&root_val, ptr)? {
                Some(found) => Ok(found.copy_in(self.alloc)),
                None => Err(StateError::NotFound { path: TextHead::of(ptr) }),
            },
            StateQuery::JsonPath { expr, limits } => {
                let matches = pointer::query(&root_val, expr, limits, self.alloc)?;
                let mut out = OwnVec::try_with_capacity_in(matches.len(), self.alloc)?;
                for item in matches.as_slice() {
                    out.try_push(item.copy_in(self.alloc))
                        .map_err(|r| StateError::Alloc(r.why))?;
                }
                Ok(Value::List(out))
            }
        }
    }

    /// Execute a live [`StateQuery`] and render the result as compact LLM-friendly `blaze-tab`
    /// text (40-60% fewer tokens than JSON).
    pub fn query_tab(&self, q: StateQuery<'_>) -> Result<OwnString<A>, StateError> {
        let value = self.query(q)?;
        render_value_tab(&value, self.alloc)
    }

    /// Capture a deterministic canonical CBOR [`StateSnapshot`] (`(schema_hash, generation,
    /// committed, unknown, value)`) plus its BLAKE3 [`ContentId`].
    pub fn snapshot_cbor(&self, limits: CborLimits) -> Result<StateSnapshot<A>, StateError> {
        self.state.check_invariants()?;
        let val = self.state.to_state_value(self.alloc)?;
        encode_snapshot_envelope(
            S::SCHEMA_HASH,
            self.generation,
            self.committed,
            val,
            &self.preserved_unknown,
            limits.most_bytes,
            self.alloc,
        )
    }

    /// Strictly restore a [`StateRoot`] from deterministic CBOR snapshot bytes, verifying
    /// [`StateSchema::SCHEMA_HASH`], strict decoding, and [`StateSchema::check_invariants`].
    pub fn restore_cbor(bytes: &[u8], limits: CborLimits, alloc: A) -> Result<Self, StateError> {
        Self::restore_cbor_inner(bytes, None, limits, alloc)
    }

    /// Strictly restore a [`StateRoot`] while verifying its BLAKE3 [`ContentId`] digest first.
    pub fn restore_cbor_verified(
        bytes: &[u8],
        expected_digest: ContentId,
        limits: CborLimits,
        alloc: A,
    ) -> Result<Self, StateError> {
        Self::restore_cbor_inner(bytes, Some(expected_digest), limits, alloc)
    }

    fn restore_cbor_inner(
        bytes: &[u8],
        expected_digest: Option<ContentId>,
        limits: CborLimits,
        alloc: A,
    ) -> Result<Self, StateError> {
        let env = decode_snapshot_envelope(bytes, expected_digest, limits, alloc)?;
        if env.schema_hash != S::SCHEMA_HASH {
            return Err(StateError::SchemaMismatch {
                found: env.schema_hash,
                wanted: S::SCHEMA_HASH,
            });
        }
        let cursor = Cursor::root(&env.value, alloc);
        let state = S::from_state_value(&cursor)?;
        state.check_invariants()?;
        Ok(Self {
            state,
            generation: env.generation,
            committed: env.committed,
            preserved_unknown: env.preserved_unknown,
            alloc,
        })
    }
}

impl<S: StateSchema + fmt::Debug, A: Allocator + Copy> fmt::Debug for StateRoot<S, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StateRoot")
            .field("state", &self.state)
            .field("generation", &self.generation)
            .field("committed", &self.committed)
            .field("preserved_unknown", &self.preserved_unknown)
            .finish()
    }
}

/// Format any [`Value`] into compact `blaze-tab` text in `alloc`.
pub(crate) fn render_value_tab<A: Allocator + Copy>(
    value: &Value<A>,
    alloc: A,
) -> Result<OwnString<A>, StateError> {
    let erased = Erased::new(alloc);
    let tab = blaze_tab::write(value, erased.handle()).map_err(|e| StateError::from_tab_write(&e))?;
    Ok(OwnString::try_from_str_in(tab.as_str(), alloc)?)
}

/// Format any [`Value`] into pretty-indented `blaze-tab` text in `alloc`.
pub(crate) fn render_value_tab_pretty<A: Allocator + Copy>(
    value: &Value<A>,
    alloc: A,
) -> Result<OwnString<A>, StateError> {
    let erased = Erased::new(alloc);
    let tab = blaze_tab::write_pretty(value, erased.handle())
        .map_err(|e| StateError::from_tab_write(&e))?;
    Ok(OwnString::try_from_str_in(tab.as_str(), alloc)?)
}

/// Kind of structural difference between two live state [`Value`]s.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValueDiffKind {
    Added,
    Removed,
    Changed,
}

impl ValueDiffKind {
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            ValueDiffKind::Added => "added",
            ValueDiffKind::Removed => "removed",
            ValueDiffKind::Changed => "changed",
        }
    }
}

/// One difference entry emitted by [`diff_state_values`].
pub struct ValueDiffEntry<A: Allocator> {
    pub path: OwnString<A>,
    pub kind: ValueDiffKind,
    pub before: Option<Value<A>>,
    pub after: Option<Value<A>>,
}

impl<A: Allocator + Clone> Clone for ValueDiffEntry<A> {
    fn clone(&self) -> Self {
        Self {
            path: self.path.clone(),
            kind: self.kind,
            before: self.before.clone(),
            after: self.after.clone(),
        }
    }
}

impl<A: Allocator> PartialEq for ValueDiffEntry<A> {
    fn eq(&self, other: &Self) -> bool {
        self.path.as_str() == other.path.as_str()
            && self.kind == other.kind
            && self.before == other.before
            && self.after == other.after
    }
}

impl<A: Allocator> Eq for ValueDiffEntry<A> {}

impl<A: Allocator> fmt::Debug for ValueDiffEntry<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValueDiffEntry")
            .field("path", &self.path)
            .field("kind", &self.kind)
            .field("before", &self.before)
            .field("after", &self.after)
            .finish()
    }
}

struct DiffWork<'a, A: Allocator> {
    path: OwnString<A>,
    before: &'a Value<A>,
    after: &'a Value<A>,
}

fn push_diff_entry<A: Allocator + Copy>(
    out: &mut OwnVec<ValueDiffEntry<A>, A>,
    max_entries: usize,
    entry: ValueDiffEntry<A>,
) -> Result<(), StateError> {
    if out.len() >= max_entries {
        return Err(StateError::DiffLimitExceeded { limit: max_entries });
    }
    out.try_push(entry).map_err(|r| StateError::Alloc(r.why))
}

fn join_pointer_key<A: Allocator + Copy>(
    parent: &str,
    key: &str,
    alloc: A,
) -> Result<OwnString<A>, StateError> {
    let mut out = OwnString::try_from_str_in(parent, alloc)?;
    out.try_push('/')?;
    pointer::escape_token_into(key, &mut out).map_err(|_| {
        StateError::from_shape(&blaze_data::ShapeError {
            path: OwnString::new_in(alloc),
            shape: Shape::Invalid { ty: "pointer" },
            note: OwnString::new_in(alloc),
        })
    })?;
    Ok(out)
}

fn join_pointer_index<A: Allocator + Copy>(
    parent: &str,
    idx: usize,
    alloc: A,
) -> Result<OwnString<A>, StateError> {
    let mut out = OwnString::try_from_str_in(parent, alloc)?;
    out.try_push('/')?;
    blaze_own::format_into!(&mut out, "{idx}");
    Ok(out)
}

/// Iteratively compute the structural diff between two state snapshot [`Value`]s, bounded by
/// `max_entries` (zero recursion, deterministic sorted-key order).
pub fn diff_state_values<A: Allocator + Copy>(
    before: &Value<A>,
    after: &Value<A>,
    max_entries: usize,
    alloc: A,
) -> Result<OwnVec<ValueDiffEntry<A>, A>, StateError> {
    let mut out: OwnVec<ValueDiffEntry<A>, A> = OwnVec::new_in(alloc);
    let mut stack: OwnVec<DiffWork<'_, A>, A> = OwnVec::new_in(alloc);
    stack
        .try_push(DiffWork { path: OwnString::new_in(alloc), before, after })
        .map_err(|r| StateError::Alloc(r.why))?;

    while let Some(work) = stack.pop() {
        if work.before == work.after {
            continue;
        }
        match (work.before, work.after) {
            (Value::Map(mb), Value::Map(ma)) => {
                // Collect child tasks in reverse sorted order so LIFO pops in sorted order.
                let mut child_tasks: OwnVec<DiffWork<'_, A>, A> = OwnVec::new_in(alloc);
                for (k, vb) in mb.sorted() {
                    let child_path = join_pointer_key(work.path.as_str(), k, alloc)?;
                    match ma.get(k) {
                        Some(va) => {
                            if vb != va {
                                child_tasks
                                    .try_push(DiffWork {
                                        path: child_path,
                                        before: vb,
                                        after: va,
                                    })
                                    .map_err(|r| StateError::Alloc(r.why))?;
                            }
                        }
                        None => {
                            push_diff_entry(
                                &mut out,
                                max_entries,
                                ValueDiffEntry {
                                    path: child_path,
                                    kind: ValueDiffKind::Removed,
                                    before: Some(vb.copy_in(alloc)),
                                    after: None,
                                },
                            )?;
                        }
                    }
                }
                for (k, va) in ma.sorted() {
                    if !mb.contains_key(k) {
                        let child_path = join_pointer_key(work.path.as_str(), k, alloc)?;
                        push_diff_entry(
                            &mut out,
                            max_entries,
                            ValueDiffEntry {
                                path: child_path,
                                kind: ValueDiffKind::Added,
                                before: None,
                                after: Some(va.copy_in(alloc)),
                            },
                        )?;
                    }
                }
                while let Some(task) = child_tasks.pop() {
                    stack.try_push(task).map_err(|r| StateError::Alloc(r.why))?;
                }
            }
            (Value::List(lb), Value::List(la)) => {
                let common = lb.len().min(la.len());
                let mut child_tasks: OwnVec<DiffWork<'_, A>, A> = OwnVec::new_in(alloc);
                for idx in 0..common {
                    if let (Some(vb), Some(va)) = (lb.get(idx), la.get(idx))
                        && vb != va
                    {
                        let child_path = join_pointer_index(work.path.as_str(), idx, alloc)?;
                        child_tasks
                            .try_push(DiffWork { path: child_path, before: vb, after: va })
                            .map_err(|r| StateError::Alloc(r.why))?;
                    }
                }
                for idx in common..lb.len() {
                    if let Some(vb) = lb.get(idx) {
                        let child_path = join_pointer_index(work.path.as_str(), idx, alloc)?;
                        push_diff_entry(
                            &mut out,
                            max_entries,
                            ValueDiffEntry {
                                path: child_path,
                                kind: ValueDiffKind::Removed,
                                before: Some(vb.copy_in(alloc)),
                                after: None,
                            },
                        )?;
                    }
                }
                for idx in common..la.len() {
                    if let Some(va) = la.get(idx) {
                        let child_path = join_pointer_index(work.path.as_str(), idx, alloc)?;
                        push_diff_entry(
                            &mut out,
                            max_entries,
                            ValueDiffEntry {
                                path: child_path,
                                kind: ValueDiffKind::Added,
                                before: None,
                                after: Some(va.copy_in(alloc)),
                            },
                        )?;
                    }
                }
                while let Some(task) = child_tasks.pop() {
                    stack.try_push(task).map_err(|r| StateError::Alloc(r.why))?;
                }
            }
            (Value::Null, _)
            | (Value::Bool(_), _)
            | (Value::Int(_), _)
            | (Value::Float(_), _)
            | (Value::Text(_), _)
            | (Value::Bytes(_), _)
            | (Value::List(_), _)
            | (Value::Map(_), _) => {
                push_diff_entry(
                    &mut out,
                    max_entries,
                    ValueDiffEntry {
                        path: work.path,
                        kind: ValueDiffKind::Changed,
                        before: Some(work.before.copy_in(alloc)),
                        after: Some(work.after.copy_in(alloc)),
                    },
                )?;
            }
        }
    }

    Ok(out)
}

/// Render [`diff_state_values`] entries as a compact `blaze-tab` table (`[[after before kind path]; ...]`).
pub fn diff_state_values_tab<A: Allocator + Copy>(
    entries: &[ValueDiffEntry<A>],
    alloc: A,
) -> Result<OwnString<A>, StateError> {
    let mut rows = OwnVec::try_with_capacity_in(entries.len(), alloc)?;
    for entry in entries {
        let mut row = Map::new_in(alloc);
        let _ = row.insert(
            OwnString::try_from_str_in("path", alloc)?,
            Value::Text(OwnString::try_from_str_in(entry.path.as_str(), alloc)?),
        );
        let _ = row.insert(
            OwnString::try_from_str_in("kind", alloc)?,
            Value::Text(OwnString::try_from_str_in(entry.kind.name(), alloc)?),
        );
        if let Some(b) = &entry.before {
            let _ = row.insert(OwnString::try_from_str_in("before", alloc)?, b.copy_in(alloc));
        }
        if let Some(a) = &entry.after {
            let _ = row.insert(OwnString::try_from_str_in("after", alloc)?, a.copy_in(alloc));
        }
        rows.try_push(Value::Map(row)).map_err(|r| StateError::Alloc(r.why))?;
    }
    let val = Value::List(rows);
    render_value_tab(&val, alloc)
}
