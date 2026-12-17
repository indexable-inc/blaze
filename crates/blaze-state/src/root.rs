//! Queryable explicit [`StateRoot`] over [`StateSchema`], deterministic CBOR snapshotting and
//! restoration, RFC 6901 / JSONPath / `blaze-tab` live queries, and iterative snapshot diffing.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_cbor::Limits as CborLimits;
use blaze_data::pointer::{self, PathLimits};
use blaze_data::{Cursor, Int, Map, Order, Shape, Step, Value, Visit, Walk};
use blaze_format_core::SchemaHash;
use blaze_ids::ContentId;
use blaze_own::{
    Alloc, DropWith, Erased, LinearGuard, String as OwnString, TextHead, Vec as OwnVec, cap,
    replace_linear,
};

use crate::{StateError, push_scratch, scratch};
use crate::schema::{SchemaDesc, StateSchema};
use crate::vfs_tx::CommittedGen;

/// BLAKE3 domain for content-addressing deterministic CBOR [`StateSnapshot`] payloads.
pub const SNAPSHOT_DOMAIN: &str = "blaze state snapshot 1";

#[cfg(test)]
mod snapshot_tests {
    use super::*;
    use blaze_own::testing::heap;

    use crate::tests::Sample;

    #[test]
    fn diff_path_escapes_keys_and_formats_indices() {
        let alloc = heap().alloc();
        let path = with alloc = alloc {
            diff_pointer::<Alloc<'_>>(&[], Step::Key("a/~é"), Step::Index(42))
        }.expect("diff pointer");
        assert_eq!(path.as_str(), "/a~1~0é/42");
        path.drop_with(alloc);
    }

    #[test]
    fn default_uses_the_field_wire_type() {
        let h = heap();
        let alloc = h.alloc();
        let schema = Sample::schema_desc(alloc).expect("schema");
        let field = schema.fields().first().expect("sample field");
        let default = field.default.as_ref().expect("default");
        assert!(matches!(default, Value::Float(x) if *x == f64::from(0.1_f32)));
    }

    #[test]
    fn archive_matches_wire_nan_and_preserves_negative_zero() {
        let h = heap();
        let alloc = h.alloc();
        let mut root = StateRoot::new(Sample { ratio: 0.0 }, 1, alloc);
        let mut list = OwnVec::new_in(alloc);
        let nan = f64::from_bits(0xfff0_0000_0000_0001);
        list.push(Value::Float(nan));
        list.push(Value::Float(-0.0));
        let _ = root.preserved_unknown_mut().insert(
            OwnString::from_str_in("old", alloc), Value::List(list),
        );
        let snap = root.snapshot_cbor(CborLimits::SHIPPED).expect("snapshot");
        let restored = StateRoot::<Sample, _>::restore_cbor_verified(
            snap.cbor(), snap.digest, CborLimits::SHIPPED, alloc,
        ).expect("restore");
        assert_eq!(&snap.preserved_unknown, restored.preserved_unknown());
        assert_ne!(&snap.preserved_unknown, root.preserved_unknown());
    }

    #[test]
    fn snapshot_limits_include_archive_and_envelope() {
        let h = heap();
        let alloc = h.alloc();
        let mut root = StateRoot::new(Sample { ratio: 0.5 }, 24, alloc);
        let mut list = OwnVec::new_in(alloc);
        list.push(Value::Text(OwnString::from_str_in("a\0é", alloc)));
        let _ = root.preserved_unknown_mut().insert(
            OwnString::from_str_in("archived", alloc), Value::List(list),
        );
        let snap = root.snapshot_cbor(CborLimits::SHIPPED).expect("snapshot");
        let len = snap.cbor().len();
        let exact = CborLimits { most_bytes: len, most_depth: 3 };
        assert_eq!(root.snapshot_cbor(exact).expect("exact size"), snap);
        let restored = StateRoot::<Sample, _>::restore_cbor(snap.cbor(), exact, alloc)
            .expect("exact limits");
        assert_eq!(root.preserved_unknown(), restored.preserved_unknown());

        let short = CborLimits { most_bytes: len - 1, ..exact };
        let oversized = StateError::SnapshotTooLarge { len, limit: short.most_bytes };
        assert_eq!(root.snapshot_cbor(short).err(), Some(oversized));
        assert_eq!(
            StateRoot::<Sample, _>::restore_cbor(snap.cbor(), short, alloc).err(),
            Some(oversized),
        );
        let shallow = CborLimits { most_depth: 2, ..exact };
        assert_eq!(
            root.snapshot_cbor(shallow).err(),
            Some(StateError::WalkLimitExceeded { limit: 2 }),
        );
        assert!(matches!(
            StateRoot::<Sample, _>::restore_cbor(snap.cbor(), shallow, alloc),
            Err(StateError::Cbor(e)) if e.why == blaze_cbor::why::TOO_DEEP
        ));
    }

    #[test]
    fn restore_enforces_wire_limits_and_utf8() {
        let h = heap();
        let alloc = h.alloc();
        let raised = CborLimits { most_bytes: usize::MAX, most_depth: usize::MAX };
        assert_eq!(snapshot_limits(raised), CborLimits::SHIPPED);
        assert!(matches!(
            StateRoot::<Sample, _>::restore_cbor(&[0x61, 0xff], raised, alloc),
            Err(StateError::Cbor(e)) if e.why == blaze_cbor::why::NOT_UTF8
        ));
        assert!(matches!(
            StateRoot::<Sample, _>::restore_cbor(&[0x58, 0x20], raised, alloc),
            Err(StateError::Cbor(e)) if e.why == blaze_cbor::why::BYTES_PAST_INPUT
        ));
    }

    // Deliberately permissive reader exercising the restore boundary.
    struct Reader(Sample);

    impl StateSchema for Reader {
        const SCHEMA_HASH: SchemaHash = Sample::SCHEMA_HASH;

        fn schema_desc<A: Allocator + Copy>(alloc: A) -> Result<SchemaDesc<A>, StateError> {
            Sample::schema_desc(alloc)
        }

        fn to_state_value<A: Allocator + Copy>(&self, alloc: A) -> Result<Value<A>, StateError> {
            self.0.to_state_value(alloc)
        }

        fn from_state_value<A: Allocator + Copy>(
            cursor: &Cursor<'_, '_, A>,
        ) -> Result<Self, StateError> {
            let (ratio, _) = cursor.fields_allowing_extra(|f| -> Result<f32, StateError> {
                <f32 as crate::StateValueCodec>::decode_state_value(&f.cursor("ratio")?)
            })?;
            Ok(Self(Sample { ratio }))
        }
    }

    #[test]
    fn restore_forces_strict_fields_even_for_permissive_readers() {
        let h = heap();
        let alloc = h.alloc();
        let mut value = Sample { ratio: 0.5 }.to_state_value(alloc).expect("encode");
        let _ = value.as_map_mut().expect("map").insert(
            OwnString::from_str_in("extra", alloc), Value::Null,
        );
        let snap = encode_snapshot_envelope(
            Sample::SCHEMA_HASH, 1, None, value, &Map::new_in(alloc), CborLimits::SHIPPED, alloc,
        ).expect("snapshot");
        assert!(matches!(
            StateRoot::<Reader, _>::restore_cbor(snap.cbor(), CborLimits::SHIPPED, alloc),
            Err(StateError::Shape { .. })
        ));
    }
}

/// Deterministic canonical CBOR snapshot of a [`StateRoot`], stamped with its [`SchemaHash`],
/// generation counter, optional 1-to-1 [`CommittedGen`] Git provenance, and content [`ContentId`].
pub struct StateSnapshot<A: Allocator> {
    pub committed: Option<CommittedGen>,
    pub schema_hash: SchemaHash,
    pub generation: u64,
    pub(crate) cbor: cap::Vec<u8>,
    pub(crate) alloc: A,
    pub digest: ContentId,
    pub preserved_unknown: Map<A>,
}

impl<A: Allocator> StateSnapshot<A> {
    /// Canonical envelope bytes covered by the snapshot digest.
    pub fn cbor(&self) -> &[u8] {
        self.cbor.as_slice()
    }
}

impl<A: Allocator> Drop for StateSnapshot<A> {
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        replace_linear(&mut self.cbor, cap::Vec::new()).drop_with(erased.handle());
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
}

fn validate_snapshot_commit(generation: u64, committed: &CommittedGen) -> Result<(), StateError> {
    if committed.generation != generation {
        return Err(StateError::invalid_provenance("snapshot generation differs from commit"));
    }
    if !committed.has_real_commit() {
        return Err(StateError::invalid_provenance("snapshot has zero commit or tree provenance"));
    }
    Ok(())
}

// Restored values can outlive the decoder and enter schema and migration walks.
// Keep the same ceiling on both sides of the checkpoint boundary.
fn snapshot_limits(limits: CborLimits) -> CborLimits {
    CborLimits {
        most_bytes: limits.most_bytes.min(CborLimits::SHIPPED.most_bytes),
        most_depth: limits.most_depth.min(CborLimits::SHIPPED.most_depth),
    }
}

// Size borrowed entries before copying the archive, sorting keys or allocating
// the output. Map order affects the digest but never the size. Let the codec
// choose the canonical width of each integer and float.
fn snapshot_size<A: Allocator + Copy>(
    env: &Map<A>,
    archive: &Map<A>,
    limits: CborLimits,
    alloc: A,
) -> Result<usize, StateError> {
    let head = |n: usize| -> Result<usize, StateError> {
        let width = u64::try_from(n).map_err(|_| StateError::SnapshotTooLarge {
            len: n, limit: limits.most_bytes,
        })?;
        Ok(blaze_cbor::head_len(width))
    };
    let archived = usize::from(!archive.is_empty());
    let mut size = head(env.len().saturating_add(archived))?;
    let mut values = 1 + archived;
    if archived != 0 {
        size += head("unknown".len())? + "unknown".len() + head(archive.len())?;
    }
    let mut scalar = OwnVec::try_with_capacity_in(9, alloc)?;
    for (map, depth) in [(env, 1usize), (archive, 2usize)] {
        if !map.is_empty() && depth > limits.most_depth {
            return Err(StateError::WalkLimitExceeded { limit: limits.most_depth });
        }
        for (key, value) in map.iter() {
            size = size.saturating_add(head(key.len())?).saturating_add(key.len());
            let mut walk = Walk::new_in(value, Order::Insertion, alloc);
            while let Some(visit) = walk.next() {
                if walk.depth().saturating_add(depth) > limits.most_depth {
                    return Err(StateError::WalkLimitExceeded { limit: limits.most_depth });
                }
                let bytes = match visit {
                    Visit::Item(_) | Visit::EndMap(_) | Visit::EndList(_) => continue,
                    Visit::Key(_, key) => {
                        size = size.saturating_add(head(key.len())?).saturating_add(key.len());
                        continue;
                    }
                    Visit::StartMap(m) | Visit::Leaf(Value::Map(m)) => head(m.len())?,
                    Visit::StartList(list) => head(list.len())?,
                    Visit::Leaf(Value::List(list)) => head(list.len())?,
                    Visit::Leaf(Value::Null | Value::Bool(_)) => 1,
                    Visit::Leaf(Value::Text(t)) => {
                        let len = t.as_str().len();
                        head(len)?.saturating_add(len)
                    }
                    Visit::Leaf(Value::Bytes(b)) => head(b.len())?.saturating_add(b.len()),
                    Visit::Leaf(Value::Int(n)) => {
                        scalar.clear();
                        blaze_cbor::int(&mut scalar, *n);
                        scalar.len()
                    }
                    Visit::Leaf(Value::Float(x)) => {
                        scalar.clear();
                        blaze_cbor::float(&mut scalar, *x);
                        scalar.len()
                    }
                };
                values += 1;
                if values > CborLimits::MOST_VALUES {
                    return Err(StateError::WalkLimitExceeded { limit: CborLimits::MOST_VALUES });
                }
                size = size.saturating_add(bytes);
            }
        }
    }
    if size > limits.most_bytes {
        return Err(StateError::SnapshotTooLarge { len: size, limit: limits.most_bytes });
    }
    Ok(size)
}

/// Encode a canonical CBOR snapshot envelope (`schema_hash`, `generation`, `value`, optional
/// `unknown`, optional `committed`) and compute its [`ContentId`] under [`SNAPSHOT_DOMAIN`].
pub(crate) fn encode_snapshot_envelope<A: Allocator + Copy>(
    schema_hash: SchemaHash,
    generation: u64,
    committed: Option<CommittedGen>,
    value: Value<A>,
    preserved_unknown: &Map<A>,
    limits: CborLimits,
    alloc: A,
) -> Result<StateSnapshot<A>, StateError> {
    let limits = snapshot_limits(limits);
    let mut env = Map::new_in(alloc);

    let mut hash_bytes = OwnVec::try_with_capacity_in(32, alloc)?;
    hash_bytes.try_extend_from_slice(&schema_hash.0.0)?;
    let _ = env.insert(OwnString::try_from_str_in("schema_hash", alloc)?, Value::Bytes(hash_bytes));

    let _ = env.insert(
        OwnString::try_from_str_in("generation", alloc)?,
        Value::Int(Int::from_u64(generation)),
    );

    if let Some(cg) = committed {
        validate_snapshot_commit(generation, &cg)?;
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

    let _ = env.insert(OwnString::try_from_str_in("value", alloc)?, value);
    let size = snapshot_size(&env, preserved_unknown, limits, alloc)?;
    if !preserved_unknown.is_empty() {
        let _ = env.insert(
            OwnString::try_from_str_in("unknown", alloc)?,
            Value::Map(preserved_unknown.copy_in(alloc)),
        );
    }

    let mut root_val = Value::Map(env);
    let mut cbor = OwnVec::try_with_capacity_in(size, alloc)?;
    blaze_cbor::write_into(&root_val, &mut cbor, alloc);
    if cbor.len() != size {
        return Err(StateError::invariant("snapshot size differs from canonical CBOR"));
    }
    // The envelope itself adds nesting. A checkpoint must reopen under the same limits.
    blaze_cbor::check(cbor.as_slice(), limits, alloc)?;
    let digest = ContentId::of(SNAPSHOT_DOMAIN, cbor.as_slice());

    // Reuse the envelope's archive copy. Value equality compares float bits,
    // but canonical CBOR reads every NaN back as the same quiet NaN.
    let preserved_unknown = if preserved_unknown.is_empty() {
        Map::new_in(alloc)
    } else {
        let mut archive = root_val.as_map_mut()
            .and_then(|map| map.remove("unknown"))
            .and_then(Value::into_map)
            .ok_or_else(|| StateError::invariant("missing snapshot archive"))?;
        let erased = Erased::new(alloc);
        let storage = erased.handle();
        let mut pending = scratch(storage);
        for (_, value) in archive.values_mut() {
            push_scratch(storage, &mut pending, value)?;
        }
        while let Some(value) = pending.pop() {
            match value {
                Value::Float(x) => {
                    if x.is_nan() {
                        *x = f64::NAN;
                    }
                }
                Value::Map(map) => {
                    for (_, child) in map.values_mut() {
                        push_scratch(storage, &mut pending, child)?;
                    }
                }
                Value::List(list) => {
                    for child in list.as_mut_slice().iter_mut() {
                        push_scratch(storage, &mut pending, child)?;
                    }
                }
                Value::Null | Value::Bool(_) | Value::Int(_) | Value::Text(_) | Value::Bytes(_) => {}
            }
        }
        drop(pending);
        archive
    };

    // The external CBOR writer only accepts an allocator-owning Vec. Transfer
    // validated bytes once, after the last fallible envelope operation.
    let erased = Erased::new(alloc);
    let bytes = with alloc = erased.handle() { cap::Vec::try_from_slice(cbor.as_slice()) }?;
    Ok(StateSnapshot {
        committed,
        schema_hash,
        generation,
        cbor: bytes,
        alloc,
        digest,
        preserved_unknown,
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
    let limits = snapshot_limits(limits);
    if bytes.len() > limits.most_bytes {
        return Err(StateError::SnapshotTooLarge { len: bytes.len(), limit: limits.most_bytes });
    }
    if let Some(wanted) = expected_digest {
        let actual_digest = ContentId::of(SNAPSHOT_DOMAIN, bytes);
        if actual_digest != wanted {
            return Err(StateError::DigestMismatch { found: actual_digest, wanted });
        }
    }

    let doc = blaze_cbor::read_in(bytes, limits, alloc)?;
    let root = Cursor::root(&doc, alloc);
    let (schema_hash, generation, committed) = root.fields(|f| -> Result<_, StateError> {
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
            Some(cc) => {
                let stamp = decode_committed_gen(&cc)?;
                validate_snapshot_commit(generation, &stamp)?;
                Some(stamp)
            }
            None => None,
        };

        if let Some(uc) = f.cursor_opt("unknown")? {
            if uc.map()?.is_empty() {
                return Err(StateError::from_shape(
                    &uc.invalid("unknown", &"omit the field when empty"),
                ));
            }
        }
        let _ = f.cursor("value")?;
        Ok((schema_hash, generation, committed))
    })?;

    // Move the payloads only after strict field validation. The envelope has at most
    // five entries, so extracting both fields never shifts a payload-sized map.
    let mut envelope = doc.into_map()
        .ok_or_else(|| StateError::invariant("missing snapshot envelope"))?;
    let value = envelope.remove("value")
        .ok_or_else(|| StateError::invariant("missing snapshot value"))?;
    let preserved_unknown = match envelope.remove("unknown") {
        Some(archive) => archive.into_map()
            .ok_or_else(|| StateError::invariant("invalid snapshot archive"))?,
        None => Map::new_in(alloc),
    };
    Ok(DecodedEnvelope { committed, schema_hash, generation, value, preserved_unknown })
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
                let mut out = OwnVec::try_with_capacity_in(matches.len().min(256), self.alloc)?;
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
    pub fn query_tab(&self, q: StateQuery<'_>) -> Result<cap::String, StateError> using alloc: Alloc<'_> {
        let value = self.query(q)?;
        render_value_tab(&value, blaze_tab::WriteOptions::COMPACT)
    }

    /// Capture a deterministic canonical CBOR [`StateSnapshot`] (`(schema_hash, generation,
    /// committed, unknown, value)`) plus its BLAKE3 [`ContentId`]. Snapshot and restore
    /// accept tighter limits than [`CborLimits::SHIPPED`] but never exceed those ceilings.
    pub fn snapshot_cbor(&self, limits: CborLimits) -> Result<StateSnapshot<A>, StateError> {
        self.state.check_invariants()?;
        let val = self.state.to_state_value(self.alloc)?;
        encode_snapshot_envelope(
            S::SCHEMA_HASH,
            self.generation,
            self.committed,
            val,
            &self.preserved_unknown,
            limits,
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
        let cursor = Cursor::root(&env.value, alloc).strict();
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

/// Write directly to the caller's buffer and release partial output on error.
pub(crate) fn render_value_tab<A: Allocator>(
    value: &Value<A>,
    options: blaze_tab::WriteOptions,
) -> Result<cap::String, StateError> using alloc: Alloc<'_> {
    let storage = alloc;
    let mut out = LinearGuard::new(cap::String::new(), move |s| s.drop_with(storage));
    blaze_tab::write_into(value, &mut out, options).map_err(|e| StateError::from_tab_write(&e))?;
    Ok(LinearGuard::dismiss(out))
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
#[blaze::linear]
pub struct ValueDiffEntry<A: Allocator> {
    pub path: cap::String,
    pub kind: ValueDiffKind,
    pub before: Option<Value<A>>,
    pub after: Option<Value<A>>,
}

impl<'a, A: Allocator> DropWith<Alloc<'a>> for ValueDiffEntry<A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.path.drop_with(alloc);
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

// One frame per ancestor. The incoming steps double as the reusable path buffer.
struct DiffFrame<'a, A: Allocator> {
    step: Step<'a>,
    before: &'a Value<A>,
    after: &'a Value<A>,
    next: usize,
    next_after: usize,
}

// Keys arrive in ascending order. Each entry is passed at most once per scan.
fn sorted_match<'a, A: Allocator>(
    map: &'a Map<A>,
    index: &mut usize,
    key: &str,
) -> Option<&'a Value<A>> {
    while let Some((candidate, value)) = map.sorted_at(*index) {
        if candidate > key {
            return None;
        }
        *index += 1;
        if candidate == key {
            return Some(value);
        }
    }
    None
}

fn diff_pointer<'a, A: Allocator + Copy>(
    parents: &[DiffFrame<'a, A>],
    current: Step<'a>,
    suffix: Step<'a>,
) -> Result<cap::String, StateError> using alloc: Alloc<'_> {
    struct Sink<'s, 'cx> {
        path: &'s mut cap::String,
        storage: Alloc<'cx>,
        error: Option<blaze_own::AllocFailure>,
    }

    impl fmt::Write for Sink<'_, '_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            with alloc = self.storage { self.path.try_push_str(text) }.map_err(|why| {
                self.error = Some(why);
                fmt::Error
            })
        }
    }

    let storage = alloc;
    let mut path = LinearGuard::new(cap::String::new(), move |s| s.drop_with(storage));
    for step in parents.iter().map(|parent| parent.step).chain([current, suffix]) {
        let mut sink = Sink { path: &mut path, storage, error: None };
        let written = match step {
            Step::Root => continue,
            Step::Key(key) => {
                sink.path.try_push('/')?;
                pointer::escape_token_into(key, &mut sink)
            }
            Step::Index(index) => fmt::write(&mut sink, format_args!("/{index}")),
        };
        if written.is_err() {
            if let Some(why) = sink.error {
                return Err(StateError::Alloc(why));
            }
            return Err(StateError::Shape {
                path: TextHead::of(sink.path.as_str()),
                shape: Shape::Invalid { ty: "pointer" },
                note: TextHead::of("failed to format pointer"),
            });
        }
    }
    Ok(LinearGuard::dismiss(path))
}

/// Iteratively compute the structural diff between two state snapshot [`Value`]s, bounded by
/// `max_entries` (zero recursion, deterministic sorted-key order).
/// Release the returned vector and its paths with `drop_with_alloc_elems(alloc)`.
pub fn diff_state_values<A: Allocator + Copy>(
    before: &Value<A>,
    after: &Value<A>,
    max_entries: usize,
    data_alloc: A,
) -> Result<cap::Vec<ValueDiffEntry<A>>, StateError> using alloc: Alloc<'_> {
    let storage = alloc;
    let mut out = LinearGuard::new(cap::Vec::<ValueDiffEntry<A>>::new(), move |v| {
        v.drop_with_alloc_elems(storage)
    });
    let mut stack = scratch(storage);
    let mut frame = DiffFrame { step: Step::Root, before, after, next: 0, next_after: 0 };

    loop {
        let mut emit = |suffix: Step<'_>, kind, old: Option<&Value<A>>, new: Option<&Value<A>>| {
            if out.len() >= max_entries {
                return Err(StateError::DiffLimitExceeded { limit: max_entries });
            }
            let entry = ValueDiffEntry {
                kind,
                before: old.map(|value| value.copy_in(data_alloc)),
                after: new.map(|value| value.copy_in(data_alloc)),
                path: with alloc = storage { diff_pointer(stack.as_slice(), frame.step, suffix) }?,
            };
            with alloc = storage { out.try_push(entry) }.map_err(|refused| {
                refused.value.drop_with(storage);
                StateError::Alloc(refused.why)
            })
        };

        // Emit removals and additions once, then descend into common children in order.
        let child = match (frame.before, frame.after) {
            (Value::Map(mb), Value::Map(ma)) => {
                if frame.next == 0 {
                    // Merge the sorted views in each direction to retain removal-first
                    // output order without doing a fresh key lookup for every entry.
                    for (source, other, kind) in [
                        (mb, ma, ValueDiffKind::Removed),
                        (ma, mb, ValueDiffKind::Added),
                    ] {
                        let mut index = 0;
                        for (key, value) in source.sorted() {
                            if sorted_match(other, &mut index, key).is_none() {
                                let old = (kind == ValueDiffKind::Removed).then_some(value);
                                let new = (kind == ValueDiffKind::Added).then_some(value);
                                emit(Step::Key(key), kind, old, new)?;
                            }
                        }
                    }
                }
                let mut child = None;
                while let Some((key, old)) = mb.sorted_at(frame.next) {
                    frame.next += 1;
                    if let Some(new) = sorted_match(ma, &mut frame.next_after, key) {
                        child = Some((Step::Key(key), old, new));
                        break;
                    }
                }
                child
            }
            (Value::List(lb), Value::List(la)) => {
                let common = lb.len().min(la.len());
                if frame.next == 0 {
                    for (index, value) in lb.iter().enumerate().skip(common) {
                        emit(Step::Index(index), ValueDiffKind::Removed, Some(value), None)?;
                    }
                    for (index, value) in la.iter().enumerate().skip(common) {
                        emit(Step::Index(index), ValueDiffKind::Added, None, Some(value))?;
                    }
                }
                let index = frame.next;
                lb.get(index).zip(la.get(index)).map(|(old, new)| {
                    frame.next += 1;
                    (Step::Index(index), old, new)
                })
            }
            (Value::Null, _)
            | (Value::Bool(_), _)
            | (Value::Int(_), _)
            | (Value::Float(_), _)
            | (Value::Text(_), _)
            | (Value::Bytes(_), _)
            | (Value::List(_), _)
            | (Value::Map(_), _) => {
                if frame.before != frame.after {
                    emit(
                        Step::Root,
                        ValueDiffKind::Changed,
                        Some(frame.before),
                        Some(frame.after),
                    )?;
                }
                None
            }
        };
        if let Some((step, before, after)) = child {
            push_scratch(storage, &mut stack, frame)?;
            frame = DiffFrame { step, before, after, next: 0, next_after: 0 };
        } else if let Some(parent) = stack.pop() {
            frame = parent;
        } else {
            return Ok(LinearGuard::dismiss(out));
        }
    }
}

/// Render [`diff_state_values`] entries as a compact `blaze-tab` table (`[[after before kind path]; ...]`).
pub fn diff_state_values_tab<A: Allocator + Copy>(
    entries: &[ValueDiffEntry<A>],
    data_alloc: A,
) -> Result<cap::String, StateError> using alloc: Alloc<'_> {
    let mut rows = OwnVec::try_with_capacity_in(entries.len().min(256), data_alloc)?;
    for entry in entries {
        let mut row = Map::new_in(data_alloc);
        let _ = row.insert(
            OwnString::try_from_str_in("path", data_alloc)?,
            Value::Text(OwnString::try_from_str_in(entry.path.as_str(), data_alloc)?),
        );
        let _ = row.insert(
            OwnString::try_from_str_in("kind", data_alloc)?,
            Value::Text(OwnString::try_from_str_in(entry.kind.name(), data_alloc)?),
        );
        if let Some(b) = &entry.before {
            let _ = row.insert(OwnString::try_from_str_in("before", data_alloc)?, b.copy_in(data_alloc));
        }
        if let Some(a) = &entry.after {
            let _ = row.insert(OwnString::try_from_str_in("after", data_alloc)?, a.copy_in(data_alloc));
        }
        rows.try_push(Value::Map(row)).map_err(|r| StateError::Alloc(r.why))?;
    }
    let val = Value::List(rows);
    render_value_tab(&val, blaze_tab::WriteOptions::COMPACT)
}
