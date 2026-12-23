//! Signed global dependencies for sysroot pack/fetch (feature `fetch`).
//! BLAZE_SHARD_UNITS is a comma-separated list of `std:<unit>:<names>` or
//! `crate:<unit>:<names>` with full lowercase hex content IDs from the local
//! build plan. Fetch reads BLAZE_SHARD_ORIGIN (HTTPS) and a comma-separated
//! BLAZE_SHARD_PUBLIC_KEYS pin set. Pack reads BLAZE_SHARD_SIGNING_KEY_FILE
//! (relative path, 64 hex seed digits), BLAZE_SHARD_EXPIRES (Unix seconds),
//! BLAZE_SHARD_OUT. Pin the HTTPS sysroot with --digest or --sha256.
//! Offline fetch uses BLAZE_OFFLINE=1 with a trusted --file.
//! Upload shard/v1/extents before shard/v1/manifests.
//! Publish shard/v1/inline alongside them for automatic engine lookups. Each
//! object is the same signed single-row manifest followed by its full extent.

#![forbid(unsafe_code)]

// global::import_toolchain only accepts toolchain record slots. This path needs
// both registry and toolchain extent slots in the same BZGD01 generation.
mod directory {
    use std::collections::BTreeMap;

    use blaze_cas::Key;
    use blaze_cas::plain::{Lent, LentError, Namespace, ROOT_INDEXES_MOST, ROOT_LIFE_NS};
    use blaze_core::Driver;
    use blaze_ids::ContentId;
    use blaze_keyed::kind::ReservedTag;
    use blaze_own::pod::cast_slice;

    use super::{Error, local};
    use crate::engine_check::global::GLOBAL_SHARDS_DIR_ROOT;
    use crate::store::StoreAlloc;

    const HEADER: &[u8; 8] = b"BZGD01\x01\x00";
    const STRIDE: usize = 98;
    const DATA: &str = "global-shards.dir.v1.data";
    const APIS: &str = "global-shards.dir.v1.api";

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(super) struct Row {
        pub identity: ContentId,
        pub slot: Key,
        pub generation: ContentId,
        pub extent: bool,
        pub toolchain: bool,
    }

    pub(super) type Directory = BTreeMap<ContentId, Row>;

    fn address(bytes: &[u8]) -> Key {
        Key(ContentId::of("blaze global shard directory 1", bytes))
    }

    fn decode(bytes: &[u8]) -> Result<Directory, Error> {
        let (Some(header), Some(data)) = (bytes.get(..12), bytes.get(12..)) else {
            return Err(Error::Local("short global shard directory".into()));
        };
        let rows = cast_slice::<u8, [u8; STRIDE]>(data)
            .map_err(|_| Error::Local("invalid BZGD01 header or directory length".into()))?;
        let count = u32::from_le_bytes(header[8..].try_into().map_err(local)?);
        if !header.starts_with(HEADER) || rows.is_empty() || rows.len() > ROOT_INDEXES_MOST
            || u32::try_from(rows.len()) != Ok(count)
        {
            return Err(Error::Local("invalid BZGD01 header or directory length".into()));
        }
        let mut out = Directory::new();
        for raw in rows {
            let identity = ContentId(raw[..32].try_into().map_err(local)?);
            let slot = Key(ContentId(raw[33..65].try_into().map_err(local)?));
            let generation = ContentId(raw[65..97].try_into().map_err(local)?);
            if raw[32] > 1 || raw[97] > 1 || (raw[32] == 0 && slot.0 != generation)
                || out.last_key_value().map_or(false, |(prev, _)| *prev >= identity)
            {
                return Err(Error::Local("invalid or unordered BZGD01 entry".into()));
            }
            out.insert(identity, Row { identity, slot, generation, extent: raw[32] == 1, toolchain: raw[97] == 1 });
        }
        Ok(out)
    }

    fn encode(rows: &Directory) -> Result<Vec<u8>, Error> {
        if rows.is_empty() || rows.len() > ROOT_INDEXES_MOST {
            return Err(Error::Local("global shard count outside CAS root limits".into()));
        }
        let len = rows.len().checked_mul(STRIDE).and_then(|n| n.checked_add(12))
            .ok_or_else(|| Error::Local("global directory length overflow".into()))?;
        let mut bytes = Vec::with_capacity(len);
        bytes.extend_from_slice(HEADER);
        bytes.extend_from_slice(&u32::try_from(rows.len()).map_err(local)?.to_le_bytes());
        for (id, row) in rows {
            if *id != row.identity || (!row.extent && row.slot.0 != row.generation) {
                return Err(Error::Local("inconsistent global shard identity or generation".into()));
            }
            bytes.extend_from_slice(&id.0);
            bytes.push(u8::from(row.extent));
            bytes.extend_from_slice(&row.slot.0.0);
            bytes.extend_from_slice(&row.generation.0);
            bytes.push(u8::from(row.toolchain));
        }
        Ok(bytes)
    }

    #[derive(Clone, Copy)]
    struct StoreReported;

    impl bstd::error::Why for StoreReported {
        fn id(self) -> &'static str {
            "store-reported: the remote shard error includes the local store action and its full cause"
        }
    }

    fn store_error(action: impl core::fmt::Display, why: LentError) -> Error {
        let detail = format!("{action}: {why}");
        bstd::error::ignored(why, StoreReported);
        Error::Local(detail)
    }

    fn root<'a, D: Driver>(lent: &'a Lent<D, StoreAlloc>, name: &str) -> Result<Option<&'a [u8]>, Error> {
        let Some(key) = lent.root_named(name) else { return Ok(None) };
        // Planning and export must not queue root-hit edits on a rejected batch.
        let record = lent.get(&key).map_err(|why| store_error(format_args!("reading {name}"), why))?
            .ok_or_else(|| Error::Local(format!("missing root record for {name}")))?;
        if record.tag != ReservedTag::Root.tag() || ContentId::of("blaze plain store root 1", record.bytes) != key.0 {
            return Err(Error::Local(format!("wrong root tag or digest for {name}")));
        }
        Ok(Some(record.bytes))
    }

    pub(super) fn read<D: Driver>(lent: &Lent<D, StoreAlloc>) -> Result<Directory, Error> {
        let Some(ptr) = root(lent, GLOBAL_SHARDS_DIR_ROOT)? else { return Ok(Directory::new()) };
        let key = Key(ContentId(ptr.try_into().map_err(|why| Error::Local(format!("invalid global directory pointer: {why}")))?));
        let record = lent.get(&key).map_err(|why| store_error("reading global directory", why))?
            .ok_or_else(|| Error::Local("missing global directory".into()))?;
        if record.tag != ReservedTag::Drive.tag() || address(record.bytes) != key {
            return Err(Error::Local("wrong global directory tag or digest".into()));
        }
        decode(record.bytes)
    }

    // Each extent was sealed and synced by Driven before the caller constructed
    // this Lent. Only the final commit can expose the directory and its GC pins.
    pub(super) fn stage<D: Driver>(
        lent: &Lent<D, StoreAlloc>, rows: &Directory, apis: &[Key],
    ) -> Result<(), Error> {
        let bytes = encode(rows)?;
        let key = address(&bytes);
        let slots: Vec<Key> = rows.values().map(|row| row.slot).collect();
        let mut pins = apis.to_vec();
        if let Some(old) = root(lent, APIS)? {
            let keys = cast_slice::<u8, [u8; 32]>(old)
                .map_err(|_| Error::Local("invalid global API extent pins".into()))?;
            if keys.len() > ROOT_INDEXES_MOST || keys.windows(2).any(|pair| pair[0] >= pair[1]) {
                return Err(Error::Local("invalid global API extent pins".into()));
            }
            pins.extend(keys.iter().map(|id| Key(ContentId(*id))));
        }
        pins.sort_unstable();
        pins.dedup();
        if pins.len() > ROOT_INDEXES_MOST {
            return Err(Error::Local("global API pins exceed CAS root limit".into()));
        }
        lent.refresh_parts(&key, Namespace::LOCAL, ReservedTag::Drive.tag(), &[&bytes])
            .map_err(|why| store_error("writing global directory", why))?;
        if !pins.is_empty() {
            lent.root_for(APIS, &pins, ROOT_LIFE_NS)
                .map_err(|why| store_error("pinning API extents", why))?;
        }
        lent.root_for(DATA, &slots, ROOT_LIFE_NS)
            .map_err(|why| store_error("pinning global shards", why))?;
        lent.root_for(GLOBAL_SHARDS_DIR_ROOT, &[key], ROOT_LIFE_NS)
            .map_err(|why| store_error("pinning global directory", why))?;
        Ok(())
    }

    #[test]
    fn preserves_record_and_extent_slots_and_rejects_noncanonical_rows() {
        let record = Row {
            identity: ContentId([1; 32]), slot: Key(ContentId([2; 32])),
            generation: ContentId([2; 32]), extent: false, toolchain: true,
        };
        let extent = Row {
            identity: ContentId([3; 32]), slot: Key(ContentId([4; 32])),
            generation: ContentId([5; 32]), extent: true, toolchain: false,
        };
        let rows = Directory::from([(extent.identity, extent), (record.identity, record)]);
        let bytes = encode(&rows).expect("mixed slots");
        assert_eq!(decode(&bytes).expect("canonical directory"), rows);
        for (offset, value) in [(6, 2), (8, 1), (12 + 32, 2), (12 + 33, 3), (12 + 97, 2)] {
            let mut bad = bytes.clone();
            bad[offset] = value;
            assert!(decode(&bad).is_err());
        }
        let mut duplicate = bytes;
        duplicate.copy_within(12..12 + 32, 12 + STRIDE);
        assert!(decode(&duplicate).is_err());
    }
}

use std::alloc::Global;
use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::{Arc, Mutex, OnceLock};

use blaze_build::compiled_world::{ApiShardView, CrateShardSplit};
use blaze_cas::Key;
use blaze_cas::plain::{Driven, ExtentFamily, ExtentSpec, Lent, Namespace};
use blaze_core::Driver;
use blaze_drive::{Key as DriveKey, Tool};
use blaze_fetch::shard_cas::{self as wire, Digest, RemoteShardError as Error, RemoteShardSecurityError as Security};
use blaze_ids::extent::{ExtentRef, ManifestHeader, STORE_EXTENT_ALIGNMENT};
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::ReservedTag;
use blaze_own::Bump;
use bstd::crypto::pqc::ed25519_sign::Ed25519SigningKey;
use bstd::mem::Frame;

use super::{StoreAlloc, global};

const INVALID: Error = Error::Security(Security::InvalidExtent);

fn local(e: impl core::fmt::Debug) -> Error {
    Error::Local(format!("global shard store: {e:?}"))
}

pub(super) fn signer_from_file(
    cx: &bstd::cx::Cx, fs: &bstd::fs::Fs, path: &str,
) -> Result<Ed25519SigningKey, Error> {
    use bstd::crypto::pqc::ct::zeroize_bytes;

    let relative = bstd::path::Path::new(path).map_err(local)?;
    let file = fs.root().open_read(cx, &relative).map_err(local)?;
    let mut text = [0; 66];
    let mut seed = [0; 32];
    let result = (|| {
        let mut used = 0;
        while used < text.len() {
            let n = file.read_into(&mut text[used..], u64::try_from(used).map_err(local)?)
                .wait(cx).map_err(local)?;
            if n == 0 { break }
            used += n;
        }
        let digits = text[..used].strip_suffix(b"\n").unwrap_or(&text[..used]);
        // Decode errors can include the offending secret byte. Report only its position.
        if digits.len() != 64 {
            return Err(Error::Local("expected 64 signing key digits and an optional newline".into()));
        }
        blaze_hex::decode_into(digits, &mut seed).map_err(|why| match why {
            blaze_hex::DecodeError::NotADigit { at, .. } => Error::Local(format!("bad signing key digit at {at}")),
            blaze_hex::DecodeError::Length { .. } | blaze_hex::DecodeError::OddLength { .. }
            | blaze_hex::DecodeError::OutputTooSmall(_) => Error::Local(format!("invalid shard signing key: {why}")),
        })?;
        Ok(Ed25519SigningKey::from_seed(&seed))
    })();
    zeroize_bytes(&mut seed);
    zeroize_bytes(&mut text);
    result
}

#[derive(Clone, Copy)]
struct Unit {
    key: ContentId,
    names: DriveKey,
    toolchain: bool,
}

pub(super) struct Selection {
    triple: String,
    target: ContentId,
    tool: Tool,
    units: BTreeMap<ContentId, Unit>,
}

impl Selection {
    /// Trusted build inputs, independent of the remote manifest. The unit key
    /// already includes cfg and features (GlobalShardSeed::closed is private).
    pub(super) fn new(triple: &str, tool: Tool, units: &str) -> Result<Self, Error> {
        let target = ContentId::of("blaze target triple 1", triple.as_bytes());
        let mut selected = BTreeMap::new();
        let mut seen_names = std::collections::BTreeSet::new();
        let parse = |s| super::parse_hex_32("BLAZE_SHARD_UNITS", s).map(ContentId).map_err(local);
        for (index, row) in units.split(',').enumerate() {
            if index >= wire::MAX_ENTRIES {
                return Err(Error::Local("too many shard units".into()));
            }
            let mut fields = row.split(':');
            let (kind, key, names) = match (fields.next(), fields.next(), fields.next(), fields.next()) {
                (Some(kind @ ("std" | "crate")), Some(key), Some(names), None) => (kind, parse(key)?, parse(names)?),
                invalid => return Err(Error::Local(format!("expected std|crate:unit:names, got {invalid:?}"))),
            };
            let identity = global::GlobalShardSeed::from_inputs(key, DriveKey(names), target, tool)
                .into_key().store_id();
            let unit = Unit { key, names: DriveKey(names), toolchain: kind == "std" };
            if !seen_names.insert(names) || selected.insert(identity, unit).is_some() {
                return Err(Error::Security(Security::WrongKey));
            }
        }
        Ok(Self { triple: triple.into(), target, tool, units: selected })
    }
}

fn structural(e: impl core::fmt::Debug) -> Error {
    Error::Security(Security::Response(format!("invalid BZEX01 shard: {e:?}")))
}

fn summary_key(names: DriveKey) -> Key {
    Key(ContentId::of("blaze-cli Names API summary 1", &names.0.0))
}

// Rebuild both canonical Names images from the authenticated public row and
// the locally requested generation. Never import an arbitrary private image.
fn checked_api(unit: Unit, api: &[u8], frame: &Frame) -> Result<CrateShardSplit<Global>, Error> {
    let view = ApiShardView::from_bytes(api).map_err(structural)?;
    if view.header().item_count != 1 || !view.imports().is_empty() {
        return Err(INVALID);
    }
    let scratch = frame.child(
        blaze_mem::ChildOpts { name: "signed Names API alignment", share: blaze_mem::Share::Rest },
        bstd::mem::Tag::Nameres,
    ).map_err(local)?;
    let payload = view.item(0).ok_or(INVALID)?.payload;
    if payload.len().saturating_add(32) > scratch.bound() {
        return Err(Error::Local("Names API exceeds available verification scratch space".into()));
    }
    // The private generation is synthesized locally. Check the public BZCS
    // independently before binding it to this unit's Names generation.
    let bump = Bump::of(&*scratch);
    let exports = blaze_scope::resolve::aligned_ref(payload, bump);
    if blaze_scope::scope_record::Verified::check_header(exports).map_err(structural)?.key().0 != unit.key {
        return Err(Error::Security(Security::WrongKey));
    }
    let split = global::split_names_api(exports, unit.names, bump).map_err(structural)?;
    if split.api.as_bytes() != api {
        return Err(INVALID);
    }
    Ok(split)
}

fn summary_bytes(names: DriveKey, split: &CrateShardSplit<Global>) -> [u8; 112] {
    let mut out = [0; 112];
    out[..16].copy_from_slice(b"BZNAS001\x01\0\0\0\x01\0\0\0");
    out[16..48].copy_from_slice(&split.summary.api_digest.0);
    out[48..80].copy_from_slice(&split.summary.priv_digest.0);
    let digest = Hasher::new("blaze-cli Names API summary bytes 1").id(&names.0).update(&out[..80]).finish();
    out[80..].copy_from_slice(&digest.0);
    out
}

fn record<D: Driver>(lent: &Lent<D, StoreAlloc>, key: Key) -> Result<Option<&[u8]>, Error> {
    let Some(found) = lent.get(&key).map_err(local)? else { return Ok(None) };
    if found.tag != ReservedTag::Drive.tag() {
        return Err(Error::Local(format!("wrong tag for shard record {key:?}")));
    }
    Ok(Some(found.bytes))
}

fn heads<'a, D: Driver>(
    lent: &'a Lent<D, StoreAlloc>, row: &directory::Row, unit: Unit, tool: Tool,
) -> Result<&'a [u8], Error> {
    if row.toolchain != unit.toolchain {
        return Err(Error::Security(Security::WrongKey));
    }
    let bytes = if row.extent {
        let found = lent.get_extent(row.slot).map_err(local)?.ok_or(INVALID)?;
        if !global::is_shard_extent(found.spec) || found.spec.family != ExtentFamily::PrivShard
            || found.spec.logical != row.identity || found.spec.key().map_err(local)? != row.slot
            || found.file_offset % STORE_EXTENT_ALIGNMENT != 0 || !found.verify_bytes()
        {
            return Err(INVALID);
        }
        found.bytes
    } else {
        record(lent, row.slot)?.ok_or(INVALID)?
    };
    if global::verify_heads(row.identity, unit.names, tool, bytes).map_err(structural)? != row.generation {
        return Err(INVALID);
    }
    Ok(bytes)
}

fn local_api<'a, D: Driver>(
    lent: &'a Lent<D, StoreAlloc>, unit: Unit, frame: &Frame,
) -> Result<Option<(ContentId, &'a [u8])>, Error> {
    let Some(summary) = record(lent, summary_key(unit.names))? else { return Ok(None) };
    let digest = ContentId(summary.get(16..48).ok_or(INVALID)?.try_into().map_err(structural)?);
    let bytes = record(lent, Key(digest))?.ok_or(INVALID)?;
    let split = checked_api(unit, bytes, frame)?;
    if summary != summary_bytes(unit.names, &split)
        || record(lent, Key(split.summary.priv_digest))? != Some(split.priv_impl.as_bytes())
    {
        return Err(INVALID);
    }
    Ok(Some((digest, bytes)))
}

// Each object is one sealed store extent followed by its optional Names API
// extent. Each canonical ExtentSpec prefix and payload starts on a 16 KiB
// boundary. All gaps and the terminal pad must be exactly zero.
const BLOCK: usize = 16 * 1024;
const _: () = assert!(STORE_EXTENT_ALIGNMENT == 16 * 1024);

fn aligned_extent_end(end: usize) -> Option<usize> {
    end.checked_add(BLOCK - 1).map(|n| n & !(BLOCK - 1))
}

fn append_extent(
    out: &mut Vec<u8>, family: ExtentFamily, logical: ContentId, bytes: &[u8], budget: usize,
) -> Result<(), Error> {
    if bytes.is_empty() || out.len() % BLOCK != 0 {
        return Err(INVALID);
    }
    let start = out.len().checked_add(BLOCK).ok_or(INVALID)?;
    let end = start.checked_add(bytes.len()).and_then(aligned_extent_end)
        .filter(|&n| n <= wire::MAX_EXTENT_BYTES && n <= budget)
        .ok_or(Error::Security(Security::InvalidLength))?;
    let spec = ExtentSpec {
        family, logical, schema: ContentId::of("blaze closed shard extent schema 1", &[family.tag()]),
        extent: ExtentRef::new(family.kind(), STORE_EXTENT_ALIGNMENT, bytes),
    };
    out.extend_from_slice(&spec.encode().map_err(local)?);
    out.resize(start, 0);
    out.extend_from_slice(bytes);
    out.resize(end, 0);
    Ok(())
}

pub(super) fn export_signed_shard_bundle<D: Driver>(
    lent: &Lent<D, StoreAlloc>, selection: &Selection, signer: &Ed25519SigningKey, expires: u64, frame: &Frame,
) -> Result<BTreeMap<String, Vec<u8>>, Error> {
    let directory = directory::read(lent)?;
    let mut artifacts = BTreeMap::new();
    let mut toolchain = Vec::new();
    let mut budget = wire::MAX_BATCH_BYTES;
    for (&identity, &unit) in &selection.units {
        let row = directory.get(&identity).ok_or_else(|| Error::Local(format!("missing global shard {identity:?}")))?;
        let sealed = heads(lent, row, unit, selection.tool)?;
        if unit.toolchain {
            toolchain.push((identity, row.generation, sealed));
        }
        let mut object = Vec::new();
        append_extent(&mut object, ExtentFamily::PrivShard, identity, sealed, budget)?;
        // Zero denotes absence of the optional Names sidecar, as in global::names_api.
        let mut api_shard_digest = [0; 32];
        if let Some((digest, bytes)) = local_api(lent, unit, frame)? {
            append_extent(&mut object, ExtentFamily::ApiShard, digest, bytes, budget)?;
            api_shard_digest = digest.0;
        }
        budget = budget.checked_sub(object.len()).ok_or(Error::Security(Security::InvalidLength))?;
        let extent_digest = blaze_blake3::hash(&object);
        let manifest = wire::Manifest {
            target_triple_hash: selection.target.0,
            semantic_producer_id: selection.tool.0.0,
            expires_at_unix_secs: expires,
            signing_key_id: wire::key_id(signer.public_key()),
            entries: vec![wire::Entry {
                shard_key: identity.0, api_shard_digest, sealed_shard_digest: row.generation.0,
                extent_digest, byte_len: u64::try_from(object.len()).map_err(local)?, align_16k: true,
            }],
        };
        let body = wire::encode_manifest(&manifest)?;
        let signature = signer.sign_parts(&[wire::DOMAIN, &body]);
        let signed = wire::encode_signed_bundle(&manifest, &signature)?;
        let mut inline = Vec::with_capacity(signed.len() + object.len());
        inline.extend_from_slice(&signed);
        inline.extend_from_slice(&object);
        artifacts.insert(wire::inline_path(identity.0), inline);
        artifacts.insert(wire::extent_path(extent_digest), object);
        artifacts.insert(wire::manifest_path(identity.0), signed);
    }
    if !toolchain.is_empty() {
        let (name, envelope) = super::StdPaths::signed_artifact(
            &selection.triple, selection.tool.0, &toolchain, signer, expires,
        ).map_err(local)?;
        artifacts.insert(name, envelope);
    }
    Ok(artifacts)
}

struct Part {
    spec: ExtentSpec,
    range: Range<usize>,
}

fn part(bytes: &[u8], cursor: &mut usize, family: ExtentFamily, logical: ContentId) -> Result<Part, Error> {
    let start = *cursor;
    let payload = start.checked_add(BLOCK).ok_or(INVALID)?;
    let page = bytes.get(start..payload).ok_or(INVALID)?;
    let header = ManifestHeader::parse(page).map_err(structural)?;
    // wire::verify_extent checked both zero pads and every payload digest
    // before returning this immutable object. Decode the CAS contract here.
    let prefix = page.get(..header.prefix_len).ok_or(INVALID)?;
    let spec = ExtentSpec::decode(prefix).map_err(structural)?;
    if !global::is_shard_extent(spec) || spec.family != family || spec.logical != logical
        || spec.extent.len == 0
    {
        return Err(INVALID);
    }
    let range = spec.extent.checked_range(
        u64::try_from(payload).map_err(structural)?, u64::try_from(bytes.len()).map_err(structural)?,
    ).ok_or(INVALID)?;
    *cursor = aligned_extent_end(range.end).ok_or(INVALID)?;
    if *cursor > bytes.len() {
        return Err(INVALID);
    }
    Ok(Part { spec, range })
}

// Wire authentication precedes both consumers. The engine checks the sealed
// heads while mounting, and explicit sysroot fetch checks them before staging.
struct Verified {
    object: Arc<[u8]>,
    unit: Unit,
    generation: ContentId,
    sealed: Part,
    api: Option<(Part, CrateShardSplit<Global>)>,
}

fn checked_parts(entry: wire::Entry, object: Arc<[u8]>, unit: Unit, frame: &Frame) -> Result<Verified, Error> {
    let mut cursor = 0;
    let sealed = part(&object, &mut cursor, ExtentFamily::PrivShard, ContentId(entry.shard_key))?;
    let api = if entry.api_shard_digest == [0; 32] {
        None
    } else {
        let digest = ContentId(entry.api_shard_digest);
        let image = part(&object, &mut cursor, ExtentFamily::ApiShard, digest)?;
        let split = checked_api(unit, object.get(image.range.clone()).ok_or(INVALID)?, frame)?;
        if split.summary.api_digest != digest {
            return Err(Error::Security(Security::DigestMismatch));
        }
        Some((image, split))
    };
    if cursor != object.len() {
        return Err(INVALID);
    }
    Ok(Verified { object, unit, generation: ContentId(entry.sealed_shard_digest), sealed, api })
}

pub(super) struct Prepared {
    expires: u64,
    shards: Vec<Verified>,
}

pub(super) fn missing<D: Driver>(
    lent: &Lent<D, StoreAlloc>, selection: &Selection, frame: &Frame,
) -> Result<Vec<Digest>, Error> {
    let directory = directory::read(lent)?;
    let mut missing = Vec::new();
    for (&identity, &unit) in &selection.units {
        if let Some(row) = directory.get(&identity) {
            heads(lent, row, unit, selection.tool)?;
            let _validated = local_api(lent, unit, frame)?;
        } else {
            missing.push(identity.0);
        }
    }
    Ok(missing)
}

pub(super) struct Download {
    expires: u64,
    received: Vec<(wire::Entry, Arc<[u8]>)>,
}

type InlineShard = (DriveKey, ContentId, ExtentSpec, Arc<[u8]>, Range<usize>, u64);
type Flight = Arc<OnceLock<Result<BTreeMap<Digest, InlineShard>, Error>>>;

// Claim the entire missing frontier under one lock. Each caller finishes its
// own HTTP wave before waiting for any older wave, so overlapping requests
// cannot form a wait cycle. Completed batches are never a process-wide cache.
static ACTIVE: Mutex<BTreeMap<(ContentId, Digest), Flight>> = Mutex::new(BTreeMap::new());

struct Claims {
    policy: ContentId,
    owned: Vec<Digest>,
    result: Flight,
}

impl Claims {
    fn reserve(policy: ContentId, keys: impl Iterator<Item = Digest>) -> Result<(Self, BTreeMap<Digest, Flight>), Error> {
        let mut claims = Self { policy, owned: Vec::new(), result: Arc::new(OnceLock::new()) };
        let mut active = ACTIVE.lock().map_err(|_| Error::Local("poisoned shard flight registry".into()))?;
        let mut waiting = BTreeMap::new();
        for key in keys {
            let flight = active.entry((policy, key)).or_insert_with(|| {
                claims.owned.push(key);
                Arc::clone(&claims.result)
            });
            waiting.insert(key, Arc::clone(flight));
        }
        Ok((claims, waiting))
    }
}

impl Drop for Claims {
    fn drop(&mut self) {
        if self.owned.is_empty() {
            return;
        }
        // Wake followers even when the HTTP driver unwinds.
        let _outcome = self.result.get_or_init(|| Err(Error::Local("shard prefetch interrupted".into())));
        // A poisoned registry refuses all new claims. Remove our own keys even then.
        let mut active = match ACTIVE.lock() {
            Ok(active) => active,
            Err(poisoned) => poisoned.into_inner(),
        };
        for &key in &self.owned {
            active.remove(&(self.policy, key));
        }
    }
}

fn unix_seconds() -> Result<u64, Error> {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
        .map(|elapsed| elapsed.as_secs()).map_err(local)
}

/// The engine supplies only missing closed dependency keys. The wire layer
/// authenticates the envelope and extents. Mounted::open checks the signed
/// generation and every frozen head before the engine can publish any of them.
pub(crate) fn automatic(
    target: ContentId, tool: Tool, heap: &'static blaze_own::Heap,
    missing: &[(ContentId, DriveKey, ContentId)],
) -> Result<Vec<InlineShard>, Error> {
    if missing.is_empty() {
        return Ok(Vec::new());
    }
    let base = match std::env::var("BLAZE_SHARD_ORIGIN") {
        Ok(origin) => origin,
        Err(std::env::VarError::NotPresent) => return Ok(Vec::new()),
        Err(std::env::VarError::NotUnicode(_)) => return Err(Error::Local("invalid BLAZE_SHARD_ORIGIN".into())),
    };
    let keys = std::env::var("BLAZE_SHARD_PUBLIC_KEYS")
        .map_err(|why| Error::Local(format!("BLAZE_SHARD_PUBLIC_KEYS: {why}")))?;
    let mut pins = keys.split(',').map(|key| super::parse_hex_32("BLAZE_SHARD_PUBLIC_KEYS", key).map_err(local))
        .collect::<Result<Vec<_>, _>>()?;
    pins.sort_unstable();
    pins.dedup();
    let mut policy = Hasher::new("blaze inline shard trust policy 1");
    policy.part(base.trim_end_matches('/').as_bytes()).id(&target).id(&tool.0);
    for pin in &pins {
        policy.update(pin);
    }
    let mut units = BTreeMap::new();
    for &(identity, names, key) in missing {
        if identity != global::GlobalShardSeed::from_inputs(key, names, target, tool).into_key().store_id() {
            return Err(Error::Security(Security::WrongKey));
        }
        units.insert(identity.0, Unit { key, names, toolchain: false });
    }
    let (claims, waiting) = Claims::reserve(policy.finish(), units.keys().copied())?;
    if !claims.owned.is_empty() {
        let _outcome = claims.result.get_or_init(|| {
            let mut client = super::ShardHttp::new(&base, heap, wire::DEFAULT_IN_FLIGHT)?;
            let (expires, received) = wire::fetch_inline_batch(
                &claims.owned, &pins, unix_seconds()?, target.0, tool.0.0,
                |wave| client.get_inline(wave),
            )?;
            let mut shards = BTreeMap::new();
            let frame = Frame::with_reserve(wire::MAX_EXTENT_BYTES, bstd::mem::Tag::Nameres).map_err(local)?;
            for (entry, object) in received {
                let unit = *units.get(&entry.shard_key).ok_or(Error::Security(Security::WrongKey))?;
                let shard = checked_parts(entry, object, unit, &frame)?;
                shards.insert(entry.shard_key, (
                    unit.names, shard.generation, shard.sealed.spec, shard.object, shard.sealed.range, expires,
                ));
            }
            Ok(shards)
        });
    }
    collect_hits(waiting, unix_seconds)
}

fn collect_hits(
    waiting: BTreeMap<Digest, Flight>, now: impl FnOnce() -> Result<u64, Error>,
) -> Result<Vec<InlineShard>, Error> {
    let mut hits = Vec::new();
    let mut earliest = u64::MAX;
    let mut miss = None;
    for (key, flight) in waiting {
        // A transport miss in one wave cannot mask an authentication
        // refusal in another wave shared with an overlapping caller.
        let shards = match flight.wait() {
            Ok(batch) => batch,
            Err(why @ Error::Miss(_)) => {
                miss = Some(why.clone());
                continue;
            }
            Err(why) => return Err(why.clone()),
        };
        if let Some(shard @ (_, _, _, _, _, expires)) = shards.get(&key) {
            earliest = earliest.min(*expires);
            hits.push(shard.clone());
        }
    }
    if !hits.is_empty() && now()? >= earliest {
        return Err(Error::Security(Security::Expired));
    }
    if let Some(why) = miss {
        return Err(why);
    }
    Ok(hits)
}

pub(super) fn download(
    missing: &[Digest], selection: &Selection, pins: &[Digest], now: u64,
    get: impl FnMut(&[wire::Request]) -> Result<Vec<Vec<u8>>, Error>,
) -> Result<Download, Error> {
    let (expires, received) = wire::fetch_batch(
        missing, pins, now, selection.target.0, selection.tool.0.0, wire::DEFAULT_IN_FLIGHT, get,
    )?;
    Ok(Download { expires, received })
}

#[cfg(test)]
pub(super) fn prewarm<D: Driver>(
    lent: &Lent<D, StoreAlloc>, selection: &Selection, pins: &[Digest], now: u64, frame: &Frame,
    get: impl FnMut(&[wire::Request]) -> Result<Vec<Vec<u8>>, Error>,
) -> Result<Prepared, Error> {
    let batch = download(&missing(lent, selection, frame)?, selection, pins, now, get)?;
    verify(lent, selection, frame, batch)
}

pub(super) fn verify<D: Driver>(
    lent: &Lent<D, StoreAlloc>, selection: &Selection, frame: &Frame, batch: Download,
) -> Result<Prepared, Error> {
    let Download { expires, received } = batch;
    let mut shards = Vec::with_capacity(received.len());
    for (entry, object) in received {
        let identity = ContentId(entry.shard_key);
        let unit = *selection.units.get(&identity).ok_or(Error::Security(Security::WrongKey))?;
        let shard = checked_parts(entry, object, unit, frame)?;
        let generation = global::verify_heads(
            identity, unit.names, selection.tool, shard.object.get(shard.sealed.range.clone()).ok_or(INVALID)?,
        ).map_err(structural)?;
        if generation != shard.generation {
            return Err(Error::Security(Security::DigestMismatch));
        }
        if let Some((_, split)) = &shard.api {
            if record(lent, summary_key(unit.names))?.map_or(false, |old| old != summary_bytes(unit.names, split))
                || record(lent, Key(split.summary.api_digest))?.map_or(false, |old| old != split.api.as_bytes())
                || record(lent, Key(split.summary.priv_digest))?.map_or(false, |old| old != split.priv_impl.as_bytes())
            {
                return Err(Error::Security(Security::DigestMismatch));
            }
        } else {
            let _existing = local_api(lent, unit, frame)?;
        }
        shards.push(shard);
    }
    Ok(Prepared { expires, shards })
}

fn admit<D: Driver>(store: &mut Driven<D, StoreAlloc>, part: &Part, object: &[u8]) -> Result<Key, Error> {
    let key = part.spec.key().map_err(local)?;
    if let Some(old) = store.get_extent(key).map_err(local)? {
        if old.spec != part.spec || old.file_offset % STORE_EXTENT_ALIGNMENT != 0 || !old.verify_bytes() {
            return Err(INVALID);
        }
        return Ok(key);
    }
    let bytes = object.get(part.range.clone()).ok_or(INVALID)?;
    let admitted = store.admit_extent(Namespace::LOCAL, part.spec, bytes).map_err(local)?;
    if admitted.key() != key || admitted.payload_at() % STORE_EXTENT_ALIGNMENT != 0 {
        return Err(INVALID);
    }
    Ok(key)
}

impl Prepared {
    pub(super) fn expires(&self) -> u64 {
        self.expires
    }

    fn check_expiry(&self, now: u64) -> Result<(), Error> {
        if now >= self.expires {
            return Err(Error::Security(Security::Expired));
        }
        Ok(())
    }

    // Take ownership so a failed staging operation cannot be committed later
    // by a different caller. Unreferenced immutable extents are GC candidates.
    pub(super) fn stage<D: Driver>(
        self, source: Lent<D, StoreAlloc>, now: impl Fn() -> u64,
    ) -> Result<Lent<D, StoreAlloc>, Error> {
        if self.shards.is_empty() {
            return Ok(source);
        }
        // into_store drops the Lent arena. The first-open bookkeeping roots
        // live in Driven and survive its payload-only flips until commit.
        if source.uncommitted_bytes() != 0 || source.staged_segments_len() != 0 {
            return Err(Error::Local("shard admission requires a clean store transaction".into()));
        }
        let alloc = *source.alloc();
        let visibility = source.visibility();
        let mut store = source.into_store();
        store.set_commit_durability(blaze_cas::plain::CommitDurability::Full);
        let mut pins = Vec::new();
        let mut updates = Vec::with_capacity(self.shards.len());
        for shard in &self.shards {
            let identity = shard.sealed.spec.logical;
            self.check_expiry(now())?;
            let slot = admit(&mut store, &shard.sealed, &shard.object)?;
            if let Some((api, _)) = &shard.api {
                self.check_expiry(now())?;
                pins.push(admit(&mut store, api, &shard.object)?);
            }
            updates.push(directory::Row {
                identity, slot, generation: shard.generation, extent: true, toolchain: shard.unit.toolchain,
            });
        }
        // Each admission may advance the store generation. Merge against
        // the latest directory visible after the final extent commit.
        let lent = Lent::with_visibility(store, alloc, visibility);
        let mut directory = directory::read(&lent)?;
        for row in updates {
            if directory.insert(row.identity, row).is_some() {
                return Err(Error::Local("global shard changed during prefetch".into()));
            }
        }
        for shard in &self.shards {
            if let Some((_, split)) = &shard.api {
                self.check_expiry(now())?;
                let summary = summary_bytes(shard.unit.names, split);
                for (key, bytes) in [
                    (Key(split.summary.api_digest), split.api.as_bytes()),
                    (Key(split.summary.priv_digest), split.priv_impl.as_bytes()),
                    (summary_key(shard.unit.names), summary.as_slice()),
                ] {
                    lent.refresh_parts(&key, Namespace::LOCAL, ReservedTag::Drive.tag(), &[bytes]).map_err(local)?;
                    pins.push(key);
                }
            }
        }
        self.check_expiry(now())?;
        drop(self);
        directory::stage(&lent, &directory, &pins)?;
        Ok(lent)
    }

    #[cfg(test)]
    pub(super) fn install<D: Driver>(
        self, lent: Lent<D, StoreAlloc>, now: impl Fn() -> u64,
    ) -> Result<Lent<D, StoreAlloc>, Error> {
        let expires = self.expires;
        let staged = self.stage(lent, &now)?;
        if now() >= expires {
            return Err(Error::Security(Security::Expired));
        }
        staged.commit().map_err(local)?;
        Ok(staged)
    }
}

#[cfg(test)]
#[test]
fn overlapping_prefetches_share_only_in_flight_keys_under_the_same_policy() {
    let policy = ContentId([79; 32]);
    let (one, a) = Claims::reserve(policy, [[1; 32], [1; 32], [2; 32]].into_iter()).expect("reserve shard flights");
    let (two, b) = Claims::reserve(policy, [[2; 32], [3; 32]].into_iter()).expect("reserve shard flights");
    let (other, c) = Claims::reserve(ContentId([80; 32]), [[2; 32]].into_iter()).expect("reserve shard flights");
    assert_eq!(one.owned, vec![[1; 32], [2; 32]]);
    assert_eq!(two.owned, vec![[3; 32]]);
    assert_eq!(other.owned, vec![[2; 32]]);
    assert!(Arc::ptr_eq(&a[&[2; 32]], &b[&[2; 32]]));
    assert!(!Arc::ptr_eq(&a[&[2; 32]], &c[&[2; 32]]));
    one.result.set(Err(Error::Security(Security::WrongKey))).expect("leader publishes once");
    drop(one);
    assert!(matches!(b[&[2; 32]].wait(), Err(Error::Security(Security::WrongKey))));
    drop(two);
    assert!(matches!(b[&[3; 32]].wait(), Err(Error::Local(_))));
    let (retry, _) = Claims::reserve(policy, [[2; 32], [3; 32]].into_iter()).expect("reserve shard flights");
    assert_eq!(retry.owned, vec![[2; 32], [3; 32]]);
    let (overlap, flights) = Claims::reserve(policy, [[2; 32], [4; 32]].into_iter()).expect("reserve shard flights");
    retry.result.set(Err(Error::Miss(wire::RemoteShardMiss::Timeout))).expect("publish timeout");
    overlap.result.set(Err(Error::Security(Security::DigestMismatch))).expect("publish refusal");
    assert!(matches!(collect_hits(flights, || Ok(1)), Err(Error::Security(Security::DigestMismatch))));
}

#[cfg(test)]
#[test]
fn registry_api_and_sysroot_publish_together_or_neither() {
    use blaze_cas::plain::Settings;
    use blaze_hex::Hex;
    use blaze_keyed::kind::{Kind as _, SpanTable};
    use blaze_scope::resolve::{CrateInput, SourceTexts};
    use blaze_unit_graph::{Implicit, Prelude, StdIs};
    use bstd::io::{Io, Limits, SimWorld};
    use crate::store::{Facts, Home, HomeRoot};
    use super::{CommitSummary, RecordRef, ShardPolicy, StoreBundleExpect, StoreBundleMeta};

    struct File;
    impl<'a> SourceTexts<'a> for File {
        fn read(&self, _: usize, path: &str) -> Option<&'a str> {
            (path == "/lib.rs").then_some("#![no_core]\npub struct Item;")
        }
    }

    let io = Io::simulated(SimWorld::new(310, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("context");
    let clock = io.need_clock().expect("clock");
    let frame = cx.frame();
    let fs = io.need_fs().expect("fs");
    let alloc = blaze_own::testing::heap().alloc();
    let open = |path, nonce| Home::of(&cx, &fs, Some(HomeRoot::UserHome(path))).expect("home")
        .open_store(&Settings::default(), Facts { boot: Some(1), nonce }, alloc).expect("store");
    let src = open("/registry-source", 1);
    let (generation, _) = global::seed_toolchain(&src);
    src.commit().expect("seed");
    let unit = ContentId::of("global shard test crate", b"std");
    let names = DriveKey(ContentId::of("global shard test names", b"std"));
    let target = "aarch64-apple-darwin";
    let selected = format!("crate:{}:{}", Hex(&unit.0), Hex(&names.0.0));
    let selection = Selection::new(target, Tool(ContentId([43; 32])), &selected).expect("registry unit");
    assert!(matches!(Selection::new(target, selection.tool, &format!("{selected},{selected}")),
        Err(Error::Security(Security::WrongKey))));
    let identity = *selection.units.keys().next().expect("unit key");
    let mut rows = directory::read(&src).expect("directory");
    let row = rows.get_mut(&identity).expect("fixture key");
    assert_eq!(row.generation, generation);
    row.toolchain = false;
    let input = CrateInput {
        key: blaze_id::CrateItemKey(unit), name: "demo", root: "/lib.rs", shown_from: "/",
        edition: blaze_surface::Edition::E2021,
        implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
        features: &[], deps: &[], cfg: &[], script: None,
    };
    let bump = Bump::of(frame);
    let scope = blaze_scope::crate_scope::resolve_crate(
        &input, &[], blaze_scope::graph::Sysroot::default(), &File, 0,
        &blaze_scope::task::Serial, blaze_scope::prepares::Prepares::new_in(bump), bump,
    ).expect("resolve public API");
    let split = global::split_names_api(&scope.record, names, bump).expect("split");
    let summary = summary_bytes(names, &split);
    let mut pins = Vec::new();
    for (key, bytes) in [
        (Key(split.summary.api_digest), split.api.as_bytes()),
        (Key(split.summary.priv_digest), split.priv_impl.as_bytes()),
        (summary_key(names), summary.as_slice()),
    ] {
        src.put(&key, Namespace::LOCAL, ReservedTag::Drive.tag(), bytes).expect("put sidecar");
        pins.push(key);
    }
    directory::stage(&src, &rows, &pins).expect("stage source");
    src.commit().expect("publish source");
    let signer = Ed25519SigningKey::from_seed(&[71; 32]);
    let objects = export_signed_shard_bundle(&src, &selection, &signer, u64::MAX, frame).expect("export");
    let (_, mut inline) = wire::fetch_inline_batch(
        &[identity.0, identity.0], &[*signer.public_key()], 1, selection.target.0, selection.tool.0.0,
        |wave| {
            let [request] = wave else { panic!("expected one inline GET") };
            assert_eq!(request.path, wire::inline_path(identity.0));
            Ok(vec![Ok(objects[&request.path].clone())])
        },
    ).expect("authenticated inline registry shard");
    assert_eq!(inline.len(), 1);
    let (entry, object) = inline.pop().expect("registry hit");
    let shard = checked_parts(entry, object, selection.units[&identity], frame).expect("inline parts");
    assert_eq!(shard.generation, generation);
    assert_eq!(shard.sealed.spec.logical, identity);
    assert_eq!(shard.api.expect("inline API").1.summary.api_digest, split.summary.api_digest);

    // Exercise the second extent after a valid first extent. Re-sign the
    // damaged objects so a transport digest failure cannot mask a bad API.
    {
        let empty = open("/registry-rejected", 9);
        let manifest_path = wire::manifest_path(identity.0);
        let signed = &objects[&manifest_path];
        let manifest = wire::decode_signed_bundle(signed).expect("registry manifest").manifest;
        let object = &objects[&wire::extent_path(manifest.entries[0].extent_digest)];
        let reject = |bundle: &[u8], extent: &[u8]| {
            let outcome = prewarm(&empty, &selection, &[*signer.public_key()], 1, frame, |wave| {
                let [request] = wave else { panic!("expected one registry request") };
                Ok(vec![if request.path == manifest_path {
                    bundle.to_vec()
                } else {
                    assert_eq!(request.path, wire::extent_path(blaze_blake3::hash(extent)));
                    extent.to_vec()
                }])
            });
            assert!(empty.roots().is_empty());
            assert!(!empty.has_pending_roots());
            assert_eq!(empty.counts().puts, 0);
            assert_eq!(empty.counts().commits, 0);
            match outcome {
                Err(Error::Security(reason)) => reason,
                Err(other) => panic!("unexpected registry failure: {other:?}"),
                Ok(_) => panic!("accepted corrupt registry shard"),
            }
        };
        let mut bad_signature = signed.to_vec();
        *bad_signature.last_mut().expect("signature") ^= 1;
        assert!(matches!(reject(&bad_signature, object), Security::Signature(_)));
        let resign = |bytes: &[u8], digest: Digest| {
            let mut altered = manifest.clone();
            altered.entries[0].api_shard_digest = digest;
            altered.entries[0].extent_digest = blaze_blake3::hash(bytes);
            let body = wire::encode_manifest(&altered).expect("registry body");
            let signature = signer.sign_parts(&[wire::DOMAIN, &body]);
            wire::encode_signed_bundle(&altered, &signature).expect("signed registry body")
        };
        let mut api_start = 0;
        part(object, &mut api_start, ExtentFamily::PrivShard, identity).expect("sealed head");
        let mut damaged = object.to_vec();
        damaged[api_start] ^= 1;
        let api_digest = split.summary.api_digest.0;
        assert!(matches!(reject(&resign(&damaged, api_digest), &damaged), Security::Manifest(_)));
        let mut wrong = api_digest;
        wrong[0] ^= 1;
        assert_eq!(reject(&resign(object, wrong), object), Security::InvalidExtent);

        // The signature, generation and API digest all agree, but the BZCS
        // was produced for a different unit. Rebuilding a private row from
        // the requested Names key must not turn it into a valid sidecar.
        let other = CrateInput { key: blaze_id::CrateItemKey(ContentId([83; 32])), ..input };
        let foreign = blaze_scope::crate_scope::resolve_crate(
            &other, &[], blaze_scope::graph::Sysroot::default(), &File, 0,
            &blaze_scope::task::Serial, blaze_scope::prepares::Prepares::new_in(bump), bump,
        ).expect("resolve other unit");
        let foreign_split = global::split_names_api(&foreign.record, names, bump).expect("foreign split");
        let foreign_digest = foreign_split.summary.api_digest;
        let mut crossed = object[..api_start].to_vec();
        append_extent(&mut crossed, ExtentFamily::ApiShard, foreign_digest, foreign_split.api.as_bytes(),
            wire::MAX_EXTENT_BYTES).expect("foreign API extent");
        assert_eq!(reject(&resign(&crossed, foreign_digest.0), &crossed), Security::WrongKey);
    }

    let tc = super::ToolchainId([22; 32]);
    let pin = tc.hex();
    let meta = StoreBundleMeta { namespace: Namespace::PUBLIC, toolchain: pin.as_str(), target, cfg: "release" };
    let payload = b"test sysroot record";
    let key = ContentId::of("registry companion", payload);
    let mut segment = Vec::new_in(alloc);
    super::seal_segment(Namespace::PUBLIC, &[(RecordRef { key, tag: SpanTable::TAG }, &payload[..])],
        &mut segment).expect("seal sysroot");
    let mut bundle = blaze_own::Vec::new_in(alloc);
    super::pack_store_bundle(meta, &[segment.as_slice()], &mut bundle, alloc).expect("pack sysroot");
    let dest = "/registry-dest";
    for attempt in 0..2 {
        let dst = open(dest, 2 + attempt);
        assert!(dst.roots().is_empty());
        dst.root("first-open", &[]).expect("stage command bookkeeping");
        let batch = prewarm(&dst, &selection, &[*signer.public_key()], 1, frame, |wave| {
            Ok(wave.iter().map(|request| objects[&request.path].clone()).collect())
        }).expect("verify registry batch");
        let api_key = batch.shards[0].api.as_ref().expect("API image").0.spec.key().expect("extent key");
        let staged = batch.stage(dst, || 1).expect("stage");
        assert!(staged.roots().is_empty());
        let (header, wire_bytes, sha, batches) = super::stream_decode_parallel(
            StoreBundleExpect { digest: None, meta: Some(meta) }, None, 1, blaze_own::testing::heap().shared(),
            |decoder, hash, on_raw| {
                hash.update(bundle.as_slice());
                decoder.feed_raw_segments(bundle.as_slice(), &mut *on_raw).map_err(super::SysrootError::Bundle)?;
                Ok(())
            },
        ).expect("stream companion sysroot");
        let stage = CommitSummary {
            header, wire_bytes, bytes_saved_via_range: 0, segments_fetched: 1, segments_cached: 0,
            verified_bundle_receipt: Some(sha), cached_segments: Vec::new(), batches,
        };
        let expires = if attempt == 0 { 0 } else { u64::MAX };
        let result = super::commit_verified_sysroot(&staged, tc, None, None, &stage,
            ShardPolicy::Signed { clock: &clock, expires: Some(expires) });
        if attempt == 0 {
            match bstd::test::expect_err(result) {
                super::SysrootError::RemoteShard(Error::Security(Security::Expired)) => {}
                other => panic!("expected expired signature, got {other:?}"),
            }
            assert!(staged.roots().is_empty());
            continue;
        }
        result.expect("single commit");
        drop(staged);
        let reopened = open(dest, 8);
        assert!(reopened.has_root("first-open"));
        assert!(reopened.has_root(super::RootName::toolchain(tc).as_str()));
        assert!(!directory::read(&reopened).expect("registry directory")[&identity].toolchain);
        assert_eq!(reopened.get_extent(api_key).expect("read API").expect("API").bytes, split.api.as_bytes());
        assert_eq!(local_api(&reopened, selection.units[&identity], frame).expect("sidecars").expect("present").0,
            split.summary.api_digest);
    }
}
