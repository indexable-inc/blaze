//! The published set on the store's side (docs/plan/design/published.md; blaze-remote
//! published.rs and published/set.rs hold the layout, the set's name and the reader's check):
//!
//! - THE WALK ([`walk_toolchain`], [`walk_workspace_base`], [`walk_test_receipts`]):
//!   - [`walk_toolchain`]: the root `tool.<id>` (store/roots.rs) through its indexes to each
//!     record it keeps, with the record's own tag and namespace, for blaze-remote `lay_out_bound`
//!     (whose predicate keeps the public ones). A key a root names that the store does not hold, or
//!     a record of the wrong tag where an index belongs, stops the walk by name: nothing is skipped.
//!   - [`walk_workspace_base`]: a signed `BER7` answer root (`ws.<workspace_id>.<triple>.<tools>`)
//!     through its radix directory sub-records (`BEF1`/`BEPL`/`BES1`), leaf shards (`BEX1`),
//!     `BEXT` task chunks, `BEP7` pages, and `CrateScope`/`Signature`/`ImplBucket`/`BodyCheck`
//!     records (plus beside `Expansion` records) for R2 / LAN P2P publishing.
//!   - [`walk_test_receipts`]: a suite's `(BZTS, BZTH, BZPS, [canonical 16-byte BZTR v2 passes])`
//!     bundle (`ws-tests.<workspace_id>.<suite_id>.<suite_cert>`) — strictly filtering out local
//!     `Slot::Failure` and `NotKept` records so failures never leave the machine.
//! - THE FLOOR ([`seen`], [`floor`], [`keep_floor`]): the highest generation of a set this home
//!   has taken, and when (the wall clock) its head was last asked, one record under the root
//!   `pubf.<set id>` (store/roots.rs `RootName::published_floor`), kept as long as the toolchain's
//!   records. A reader's [`SetCheck`](blaze_remote::published::set::SetCheck) refuses a head below
//!   the generation: an older set served again is a rollback, refused by name. The time is the
//!   freshness window's (store/take.rs `FRESH_NS`).
//! - THE FOLDER WRITE ([`folder`], in a trusted builder's blaze: blaze-cli's `publish` feature,
//!   which turns on blaze-remote's `sign`; D136): the set laid out at the generation after its
//!   folder's head, every object named by a digest written first, then `prefix`, then `head`,
//!   each by a rename.

use core::fmt;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace, Tag, beside_key};
use blaze_core::Driver;
use blaze_drive::{Key as DriveKey, Kind as DriveKind, Name as DriveName};
use blaze_engine::pages::{self as engine_pages, PagesError, Sealed as PageSealed, VerifiedPage};
use blaze_engine::task_table::TaskTable;
use blaze_hash::cap::Set;
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::{Kind as _, ReservedTag, TagReach, TestIndex, TestPostings, TestRun, reach_of};
use blaze_own::cap::String;
use blaze_own::{Alloc, SharedAlloc, Vec as OwnVec};
use blaze_remote::published::set::{SetName, SetNameError};
use blaze_run::head::Head as TestHead;
use blaze_run::plan::Last as TestLast;
use blaze_run::postings::Postings as TestPostingsRec;
use blaze_run::result::{self as test_result, PASS_LEN, Slot as TestSlot, Verdict as TestVerdict};
use blaze_toolchain::ToolchainId;

use crate::guarded::{Guarded, Scratch, dedup_sorted, guard};

use super::plain_place::{PlaceError, PlainPlace, StoreAlloc};
use super::roots::{RootName, TOOLCHAIN_LIFE_NS};

/// Why store/published.rs drops an error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum Ignore {
    UnderDecode,
    /// A later store error inside a workspace-base decode callback after the first was kept.
    AfterFirstWalkStoreError,
    /// An AIR probe also sees records of other kinds during the walk.
    AirClassificationProbe,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::UnderDecode => "under-decode: the workspace-base decoder failure takes precedence over a store read failure",
            Ignore::AfterFirstWalkStoreError => {
                "after-first-walk-store-error: the workspace-base walk already holds the first store refusal"
            }
            Ignore::AirClassificationProbe => {
                "air-classification-probe: records that fail the AIR wire check are classified by the remaining record formats"
            }
        }
    }
}

// A floor record is filed under [`ReservedTag::Floor`] (blaze-keyed's registry).
const FLOOR_DOMAIN: &str = "blaze-cli published floor 1";
const FLOOR_MAGIC: [u8; 4] = *b"BLPF";
/// A floor record: the magic, the set's id, the generation, the wall time its head was last
/// asked (ns since the Unix epoch; both little-endian).
const FLOOR_LEN: usize = 4 + 32 + 8 + 8;

/// Hash domain binding `ws.<workspace_id>.<triple>.<tools>` to a 64-hex remote set key.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote WorkspaceBase set naming wired in Phase 3"))]
pub const WORKSPACE_BASE_SET_DOMAIN: &str = "blaze-cli workspace base set 1";
/// Hash domain binding `ws-tests.<workspace_id>.<suite_id>.<suite_cert>` to a 64-hex remote set key.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote SuiteReceipt set naming wired in Phase 3"))]
pub const TEST_RECEIPT_SET_DOMAIN: &str = "blaze-cli test receipt set 1";
/// Target folder component for `SuiteReceipt` published sets (`public/<set_key>/ws-tests`).
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote SuiteReceipt target wired in Phase 3"))]
pub const TEST_RECEIPT_TARGET: &str = "ws-tests";

use crate::test_cache::{STATE_MAGIC as SUITE_STATE_MAGIC, STATE_VERSION as SUITE_STATE_VERSION};
const SUITE_STATE_HEADER_LEN: usize = 4 + 4 + 32 * 5 + 4 * 7;

/// Stack-allocated 64-byte lowercase hexadecimal spelling of a [`ContentId`] (zero heap alloc).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Hex64([u8; 64]);

#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote set hex formatting helper wired in Phase 3"))]
impl Hex64 {
    pub fn from_id(id: &ContentId) -> Hex64 {
        Hex64::from_bytes(&id.0)
    }

    pub fn from_bytes(bytes: &[u8; 32]) -> Hex64 {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = [0u8; 64];
        for (i, &byte) in bytes.iter().enumerate() {
            out[2 * i] = HEX[usize::from(byte >> 4)];
            out[2 * i + 1] = HEX[usize::from(byte & 0x0f)];
        }
        Hex64(out)
    }

    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.0).unwrap_or("")
    }
}

/// Formats the canonical remote set name `ws.<workspace_id>.<triple>.<tools>` for a workspace
/// base (`BER7` + `BEP7` + `BEXT` + semantic task records), validating `triple` against
/// `blaze-remote`'s `[0-9a-z._-]` path-safety rules first.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote WorkspaceBase naming wired in Phase 3"))]
pub fn workspace_base_name<'a>(
    workspace_id: ContentId,
    triple: &str,
    tools: ContentId,
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, String>, PublishedError> {
    SetName::new("ws", triple).map_err(PublishedError::Set)?;
    let ws_hex = Hex64::from_id(&workspace_id);
    let tools_hex = Hex64::from_id(&tools);
    with alloc = alloc {
        let mut name = guard(String::with_capacity(3 + 64 + 1 + triple.len() + 1 + 64), alloc);
        name.0.push_str("ws.");
        name.0.push_str(ws_hex.as_str());
        name.0.push('.');
        name.0.push_str(triple);
        name.0.push('.');
        name.0.push_str(tools_hex.as_str());
        Ok(name)
    }
}

/// Computes the deterministic 32-byte remote set key for `ws.<workspace_id>.<triple>.<tools>`
/// (`SetName::new(Hex64::from_id(&key).as_str(), triple)`).
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote WorkspaceBase set key wired in Phase 3"))]
pub fn workspace_base_set_key(workspace_id: ContentId, triple: &str, tools: ContentId) -> Result<ContentId, PublishedError> {
    SetName::new("ws", triple).map_err(PublishedError::Set)?;
    let ws_hex = Hex64::from_id(&workspace_id);
    let tools_hex = Hex64::from_id(&tools);
    let mut h = Hasher::new(WORKSPACE_BASE_SET_DOMAIN);
    h.update(b"ws.");
    h.update(ws_hex.as_str().as_bytes());
    h.update(b".");
    h.update(triple.as_bytes());
    h.update(b".");
    h.update(tools_hex.as_str().as_bytes());
    Ok(h.finish())
}

/// Computes the signed `blaze-remote` [`SetName::id`] bound into Ed25519 `SetCheck` for a
/// workspace base published set.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote WorkspaceBase set id wired in Phase 3"))]
pub fn workspace_base_set_id(workspace_id: ContentId, triple: &str, tools: ContentId) -> Result<ContentId, PublishedError> {
    let key = workspace_base_set_key(workspace_id, triple, tools)?;
    let hex = Hex64::from_id(&key);
    let set = SetName::new(hex.as_str(), triple).map_err(PublishedError::Set)?;
    Ok(set.id())
}

/// Formats the canonical remote set name `ws-tests.<workspace_id>.<suite_id>.<suite_cert>` for a
/// published `SuiteReceipt` bundle `(BZTS, BZTH, BZPS, [canonical 16-byte BZTR v2 passes])`.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote SuiteReceipt naming wired in Phase 3"))]
pub fn test_receipt_name<'a>(
    workspace_id: ContentId,
    suite_id: ContentId,
    suite_cert: [u8; 32],
    alloc: Alloc<'a>,
) -> Guarded<'a, String> {
    let ws_hex = Hex64::from_id(&workspace_id);
    let suite_hex = Hex64::from_id(&suite_id);
    let cert_hex = Hex64::from_bytes(&suite_cert);
    with alloc = alloc {
        let mut name = guard(String::with_capacity(9 + 64 + 1 + 64 + 1 + 64), alloc);
        name.0.push_str("ws-tests.");
        name.0.push_str(ws_hex.as_str());
        name.0.push('.');
        name.0.push_str(suite_hex.as_str());
        name.0.push('.');
        name.0.push_str(cert_hex.as_str());
        name
    }
}

/// Computes the deterministic 32-byte remote set key for
/// `ws-tests.<workspace_id>.<suite_id>.<suite_cert>`
/// (`SetName::new(Hex64::from_id(&key).as_str(), TEST_RECEIPT_TARGET)`).
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote SuiteReceipt set key wired in Phase 3"))]
pub fn test_receipt_set_key(workspace_id: ContentId, suite_id: ContentId, suite_cert: [u8; 32]) -> ContentId {
    let ws_hex = Hex64::from_id(&workspace_id);
    let suite_hex = Hex64::from_id(&suite_id);
    let cert_hex = Hex64::from_bytes(&suite_cert);
    let mut h = Hasher::new(TEST_RECEIPT_SET_DOMAIN);
    h.update(b"ws-tests.");
    h.update(ws_hex.as_str().as_bytes());
    h.update(b".");
    h.update(suite_hex.as_str().as_bytes());
    h.update(b".");
    h.update(cert_hex.as_str().as_bytes());
    h.finish()
}

/// Computes the signed `blaze-remote` [`SetName::id`] bound into Ed25519 `SetCheck` for a
/// `SuiteReceipt` published set.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote SuiteReceipt set id wired in Phase 3"))]
pub fn test_receipt_set_id(workspace_id: ContentId, suite_id: ContentId, suite_cert: [u8; 32]) -> Result<ContentId, PublishedError> {
    let key = test_receipt_set_key(workspace_id, suite_id, suite_cert);
    let hex = Hex64::from_id(&key);
    let set = SetName::new(hex.as_str(), TEST_RECEIPT_TARGET).map_err(PublishedError::Set)?;
    Ok(set.id())
}

/// What this home holds of a published set: the highest generation it has taken (0: none), and
/// when its head was last asked, by the command's wall clock (0: never).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Seen {
    pub generation: u64,
    pub asked_wall_ns: u64,
}

/// Why the published set's walk, floor or write stopped: each names the root or the object.
#[derive(Debug)]
#[cfg_attr(not(any(test, feature = "publish")), allow(dead_code, reason = "the folder write's refusals: made by `blaze store publish` in a trusted builder's blaze (the `publish` feature)"))]
pub enum PublishedError {
    /// The store refused a read or the root under `root`.
    Store { root: RootName, why: LentError },
    /// The store refused the floor record's put.
    Place(PlaceError),
    /// The root names `key`, which the store does not hold.
    Gone { root: RootName, key: CasKey },
    /// Where an index (or an indexed root) belongs, `key` is a record of another tag.
    NotIndexed { root: RootName, key: CasKey },
    /// The floor record under `root` is not one: its length, or its set.
    Floor { root: RootName, len: usize },
    /// A set's part or an object's name did not make a path (cannot be: both are checked names).
    Path(bstd::path::PathError),
    /// A folder origin's file call: what was being read or written, and bstd's error (which
    /// names the file and never holds its bytes).
    Folder { what: &'static str, error: bstd::fs::FsError },
    /// The folder's own head was refused (another set's, another key's, or damaged).
    Head(blaze_remote::read::Refused),
    /// Only a folder origin is written; an HTTP origin is written by CI and the remote workers.
    HttpOrigin,
    /// The signer's key file does not hold 64 hex digits (its bytes are never shown).
    SignerKey,
    /// `blaze store publish` in a blaze built without the `publish` feature: only a trusted
    /// builder's (CI's) signs a set (D136).
    NotPublisher,
    /// The set's name (this blaze's toolchain and target) is not one a set may have.
    Set(SetNameError),
    /// A direct store read failed while walking a workspace base or test receipt.
    RecordStore { what: &'static str, key: CasKey, why: LentError },
    /// A record referenced by a workspace base or test receipt is absent from the store.
    MissingRecord { what: &'static str, key: CasKey },
    /// Decoding a `BER7`/`BEP7`/`BEXT` workspace base record failed.
    WorkspaceBase { what: &'static str, why: PagesError },
    /// A `BZTS`/`BZTH`/`BZPS`/`BZTR` test receipt record was malformed or mismatched.
    TestReceipt { what: &'static str, key: CasKey },
    #[cfg(any(test, feature = "publish"))]
    Lay(blaze_remote::published::LayOutError),
    #[cfg(any(test, feature = "publish"))]
    Pack(blaze_remote::read::publish::PublishError),
}

impl fmt::Display for PublishedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PublishedError::Store { root, why } => write!(f, "the published set's root `{}`: {why}", root.as_str()),
            PublishedError::Place(error) => write!(f, "the published set's floor: {error}"),
            PublishedError::Gone { root, key } => write!(f, "the root `{}` names {:?}, which the store does not hold: nothing is published from a root with a hole", root.as_str(), key.0),
            PublishedError::NotIndexed { root, key } => write!(f, "the root `{}` names {:?} where an index belongs (blaze-keyed `ReservedTag::Index`, `ReservedTag::IndexedRoot`)", root.as_str(), key.0),
            PublishedError::Floor { root, len } => write!(f, "the floor root `{}` names a record of {len} bytes that is not this set's floor ({FLOOR_LEN} bytes, `BLPF`)", root.as_str()),
            PublishedError::Path(error) => write!(f, "a published set's path: {error}"),
            PublishedError::Folder { what, error } => write!(f, "the folder origin, {what}: {error}"),
            PublishedError::Head(why) => write!(f, "the folder origin's head is refused, so nothing is laid over it: {why}"),
            PublishedError::HttpOrigin => f.write_str("an http:// or https:// origin is not written from here: only CI and the remote workers publish to a shared origin; name a folder"),
            PublishedError::SignerKey => f.write_str("the signer's key file does not hold an Ed25519 seed as 64 hex digits (its contents are not shown)"),
            PublishedError::NotPublisher => f.write_str("this blaze was built without publishing: only a trusted builder's is (blaze-cli's `publish` feature, D136)"),
            PublishedError::Set(error) => write!(f, "the published set's name: {error}"),
            PublishedError::RecordStore { what, key, why } => write!(f, "reading {what} ({}): {why}", key.0),
            PublishedError::MissingRecord { what, key } => write!(f, "{what} ({}) is missing from the store: nothing is published with a hole", key.0),
            PublishedError::WorkspaceBase { what, why } => write!(f, "walking workspace base {what}: {why}"),
            PublishedError::TestReceipt { what, key } => write!(f, "walking test receipt {what} ({}): invalid or mismatched record", key.0),
            #[cfg(any(test, feature = "publish"))]
            PublishedError::Lay(error) => write!(f, "the published set's layout: {error}"),
            #[cfg(any(test, feature = "publish"))]
            PublishedError::Pack(error) => write!(f, "the published set's BZPK pack index: {error}"),
        }
    }
}

impl core::error::Error for PublishedError {}

impl From<PublishedError> for crate::CliError {
    fn from(error: PublishedError) -> crate::CliError {
        crate::CliError::Store(super::StoreFailure::Published(error))
    }
}

/// One record a walk found: its key, its own tag and namespace, its bytes in place.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(any(test, feature = "publish")), allow(dead_code, reason = "walked by `blaze store publish`, in a trusted builder's blaze (the `publish` feature)"))]
pub struct Walked<'l> {
    pub key: ContentId,
    pub tag: Tag,
    pub namespace: Namespace,
    pub bytes: &'l [u8],
}

fn key_of(bytes: &[u8]) -> CasKey {
    let mut arr = [0u8; 32];
    if let Some(src) = bytes.get(..32) {
        arr.copy_from_slice(src);
    }
    CasKey(ContentId(arr))
}

/// Summary counts returned by [`walk_workspace_base`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct WorkspaceBaseWalk {
    /// Non-empty `BEP7` pages walked (lower-half content + upper-half `READERS`).
    pub pages: u32,
    /// Radix records, Names/Heads index and distinct BZEX01 shards walked.
    pub tree_records: u32,
    /// `BEXT` `TaskTable` chunk records walked.
    pub task_chunks: u32,
    /// `CrateScope` / `Signature` / `ImplBucket` / `BodyCheck` records walked.
    pub task_records: u32,
    /// Beside `ReservedTag::Index` and `ReservedTag::Expansion` records walked for `CrateScope`s.
    pub expansion_records: u32,
}

/// Whether `kind` is one of the semantic task record families published in a `WorkspaceBase` set.
#[inline]
const fn is_workspace_base_task_kind(kind: DriveKind) -> bool {
    matches!(
        kind,
        DriveKind::CrateScope | DriveKind::Signature | DriveKind::ImplBucket | DriveKind::BodyCheck
    )
}

/// Walks a `BER7` answer root and its complete publishable `WorkspaceBase` closure from `lent`
/// into `out` in deterministic key order (rule 25):
/// - the `BER7` root and any radix directory sub-records (`BEF1`/`BEPL`/`BES1`) and leaf shards (`BEX1`);
/// - every `BEXT` `TaskTable` chunk;
/// - every live `BEP7` page (content + `READERS`);
/// - the answer's Names/Heads index and BZEX01 frames, including shared Signature sources;
/// - every `CrateScope`, `Signature`, `ImplBucket`, and `BodyCheck` task record referenced by
///   content pages (plus any `Expansion` records filed beside `CrateScope` records).
///
/// Every `BER7`/`BEX1`/`BEXT`/`BEP7` record is verified once via [`PageSealed::hashed`] (rule 74),
/// and any missing or corrupt record stops the walk by name (rule 3).
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 WorkspaceBase publish walk wired in Phase 3"))]
pub fn walk_workspace_base<'l, D: Driver>(
    lent: &'l Lent<D, StoreAlloc>,
    root_key: DriveKey,
    shared: SharedAlloc<'_>,
    out: &mut OwnVec<Walked<'l>, StoreAlloc>,
) -> Result<WorkspaceBaseWalk, PublishedError> {
    let alloc = *lent.alloc();
    let fetch_checked = |what: &'static str, key: DriveKey| -> Result<(PageSealed<'l>, Tag, Namespace), PublishedError> {
        let cas = CasKey(key.0);
        let Some(rec) = lent.get(&cas).map_err(|why| PublishedError::RecordStore { what, key: cas, why })? else {
            return Err(PublishedError::MissingRecord { what, key: cas });
        };
        let sealed = PageSealed::hashed(key, rec.bytes)
            .map_err(|torn| PublishedError::WorkspaceBase { what, why: torn.at(engine_pages::ROOT_PAGE) })?;
        Ok((sealed, rec.tag, rec.namespace))
    };

    let mut summary = WorkspaceBaseWalk::default();
    let mut collected = with alloc = alloc { Scratch::new() };

    let (sealed_root, root_tag, root_ns) = fetch_checked("workspace base BER7 root", root_key)?;
    with alloc = alloc {
        collected.push(Walked { key: root_key.0, tag: root_tag, namespace: root_ns, bytes: sealed_root.bytes() });
    }

    // Decode the BER7 root while recording every radix directory sub-record (`BEF1`/`BEPL`/`BES1`).
    let mut dir_err: Option<PublishedError> = None;
    let mut dir_records = with alloc = alloc { Scratch::new() };
    let root = engine_pages::decode_root_with(
        sealed_root,
        |sub_key| {
            let cas = CasKey(sub_key.0);
            match lent.get(&cas) {
                Ok(Some(rec)) => match PageSealed::hashed(sub_key, rec.bytes) {
                    Ok(sealed) => {
                        with alloc = alloc {
                            dir_records.push(Walked {
                                key: sub_key.0,
                                tag: rec.tag,
                                namespace: rec.namespace,
                                bytes: rec.bytes,
                            });
                        }
                        Some(Ok(sealed))
                    }
                    Err(torn) => Some(Err(torn)),
                },
                Ok(None) => None,
                Err(why) => {
                    if dir_err.is_none() {
                        dir_err.get_or_insert(PublishedError::RecordStore {
                            what: "workspace base BER7 directory sub-record",
                            key: cas,
                            why,
                        });
                    } else {
                        bstd::error::ignored(why, Ignore::AfterFirstWalkStoreError);
                    }
                    None
                }
            }
        },
        shared,
    );
    let root = match root {
        Ok(root) => root,
        Err(why) => {
            if let Some(err) = dir_err {
                bstd::error::ignored(err, Ignore::UnderDecode);
            }
            return Err(PublishedError::WorkspaceBase { what: "BER7 root", why });
        }
    };
    if let Some(err) = dir_err {
        return Err(err);
    }
    for rec in dir_records.iter() {
        with alloc = alloc {
            collected.push(*rec);
        }
        summary.tree_records = summary.tree_records.saturating_add(1);
    }

    // Walk every BEXT TaskTable chunk.
    for &chunk_key in root.task_chunks.iter() {
        let (sealed, tag, namespace) = fetch_checked("workspace base BEXT task chunk", chunk_key)?;
        with alloc = alloc {
            collected.push(Walked { key: chunk_key.0, tag, namespace, bytes: sealed.bytes() });
        }
        summary.task_chunks = summary.task_chunks.saturating_add(1);
    }
    let tasks: Option<TaskTable<'_>> = if root.is_compact() && !root.task_chunks.is_empty() {
        let mut chunk_err: Option<PublishedError> = None;
        let decoded = TaskTable::decode_all(
            root.task_chunks.as_slice(),
            |chunk_key: DriveKey| {
                let cas = CasKey(chunk_key.0);
                match lent.get(&cas) {
                    Ok(Some(rec)) => Some(PageSealed::hashed(chunk_key, rec.bytes)),
                    Ok(None) => None,
                    Err(why) => {
                        if chunk_err.is_none() {
                            chunk_err.get_or_insert(PublishedError::RecordStore {
                                what: "workspace base BEXT task chunk",
                                key: cas,
                                why,
                            });
                        } else {
                            bstd::error::ignored(why, Ignore::AfterFirstWalkStoreError);
                        }
                        None
                    }
                }
            },
            shared,
        );
        let decoded = match decoded {
            Ok(decoded) => decoded,
            Err(why) => {
                if let Some(err) = chunk_err {
                    bstd::error::ignored(err, Ignore::UnderDecode);
                }
                return Err(PublishedError::WorkspaceBase { what: "BEXT TaskTable", why });
            }
        };
        if let Some(err) = chunk_err {
            return Err(err);
        }
        Some(decoded)
    } else {
        None
    };

    // Collect every non-zero BEP7 page key (both flat and 2-level radix modes).
    let mut page_keys = with alloc = alloc { Scratch::new() };
    if !root.is_radix() {
        for (idx, &key) in root.pages.iter().enumerate() {
            if key != DriveKey::default()
                && let Ok(page_idx) = u32::try_from(idx)
            {
                with alloc = alloc {
                    page_keys.push((page_idx, key));
                }
            }
        }
    } else {
        for (shard_idx, &shard_key) in root.page_shards.iter().enumerate() {
            if shard_key == DriveKey::default() {
                continue;
            }
            let (sealed_shard, tag, namespace) = fetch_checked("workspace base BEX1 radix shard", shard_key)?;
            with alloc = alloc {
                collected.push(Walked { key: shard_key.0, tag, namespace, bytes: sealed_shard.bytes() });
            }
            summary.tree_records = summary.tree_records.saturating_add(1);
            let shard_u32 = u32::try_from(shard_idx).unwrap_or(u32::MAX);
            let decoded_shard = engine_pages::decode_radix_shard(sealed_shard, shard_u32, root.bits, shared)
                .map_err(|why| PublishedError::WorkspaceBase { what: "BEX1 radix shard", why })?;
            let base = shard_idx.saturating_mul(engine_pages::RADIX_LEAF_PAGES);
            for (slot, &key) in decoded_shard.keys.iter().enumerate() {
                if key != DriveKey::default()
                    && let Ok(page_idx) = u32::try_from(base.saturating_add(slot))
                {
                    with alloc = alloc {
                        page_keys.push((page_idx, key));
                    }
                }
            }
        }
    }

    // Walk every BEP7 page and extract publishable CrateScope/Signature/ImplBucket/BodyCheck keys.
    let half = engine_pages::half_pages(root.bits);
    let mut task_keys = with alloc = alloc { Scratch::new() };
    for &(page_idx, page_key) in page_keys.iter() {
        let (sealed_page, tag, namespace) = fetch_checked("workspace base BEP7 page", page_key)?;
        with alloc = alloc {
            collected.push(Walked { key: page_key.0, tag, namespace, bytes: sealed_page.bytes() });
        }
        summary.pages = summary.pages.saturating_add(1);
        if page_idx >= half {
            continue;
        }
        let page = VerifiedPage::open(sealed_page, page_idx, root.bits)
            .map_err(|why| PublishedError::WorkspaceBase { what: "BEP7 page", why })?;
        if page.is_compact() {
            if let Some(table) = tasks.as_ref() {
                for tid in page.row_task_ids() {
                    let Some(name): Option<DriveName> = table.raw_name_of(tid) else { continue };
                    if !is_workspace_base_task_kind(name.kind) {
                        continue;
                    }
                    if let Some(rec_key) = page.record_with_tasks(name, table)
                        && rec_key != DriveKey::default()
                    {
                        with alloc = alloc {
                            task_keys.push((name.kind, CasKey(rec_key.0)));
                        }
                    }
                }
            }
        } else {
            for (name, rec_key) in page.records() {
                if is_workspace_base_task_kind(name.kind) && rec_key != DriveKey::default() {
                    with alloc = alloc {
                        task_keys.push((name.kind, CasKey(rec_key.0)));
                    }
                }
            }
        }
    }

    task_keys.sort_unstable_by(|a, b| (a.1, a.0 as u8).cmp(&(b.1, b.0 as u8)));
    let mut kept = 0;
    for read in 0..task_keys.len() {
        let entry = task_keys[read];
        if kept == 0 || task_keys[kept - 1].1 != entry.1 {
            task_keys[kept] = entry;
            kept += 1;
        }
    }
    task_keys.truncate(kept);

    // The answer index also covers partitions with no Signature rows.
    let mut frames = with alloc = alloc { Scratch::new() };
    let index = beside_key(CasKey(root_key.0));
    let invalid = |key: CasKey, what: &'static str| PublishedError::WorkspaceBase {
        what: "Names/Heads",
        why: PagesError::Reach { owner: root_key, index: DriveKey(key.0), what },
    };
    if let Some(rec) = lent.get(&index)
        .map_err(|why| PublishedError::RecordStore { what: "Names/Heads index", key: index, why })?
    {
        if !ReservedTag::Index.is(rec.tag) || rec.bytes.is_empty() || !rec.bytes.len().is_multiple_of(32) {
            return Err(invalid(index, "malformed shard index"));
        }
        with alloc = alloc {
            collected.push(Walked { key: index.0, tag: rec.tag, namespace: rec.namespace, bytes: rec.bytes });
            for bytes in rec.bytes.chunks_exact(32) {
                frames.push(key_of(bytes));
            }
        }
        summary.tree_records = summary.tree_records.saturating_add(1);
    }
    let mut beside_expansion_keys = with alloc = alloc { Scratch::new() };
    for &(kind, key) in task_keys.iter() {
        let Some(rec) = lent
            .get(&key)
            .map_err(|why| PublishedError::RecordStore { what: "workspace base task record", key, why })?
        else {
            return Err(PublishedError::MissingRecord { what: "workspace base task record", key });
        };
        with alloc = alloc {
            collected.push(Walked { key: key.0, tag: rec.tag, namespace: rec.namespace, bytes: rec.bytes });
        }
        summary.task_records = summary.task_records.saturating_add(1);
        // A group names its backing frame even in answers predating the index.
        // Ordinary Signature sources are input digests, not CAS references.
        if kind == DriveKind::Signature && crate::engine_check::signature_group_key(rec.bytes).0 == key.0 {
            let Ok(blaze_drive::record::Stored::Whole(group)) = blaze_drive::record::open(rec.bytes) else {
                return Err(invalid(key, "malformed Signature group"));
            };
            if group.name != DriveName::new(DriveKind::Signature, group.source) {
                return Err(invalid(key, "Signature group names another shard"));
            }
            with alloc = alloc {
                frames.push(CasKey(group.source));
            }
        }
        if kind == DriveKind::CrateScope {
            let bkey = beside_key(key);
            if let Some(b_rec) = lent
                .get(&bkey)
                .map_err(|why| PublishedError::RecordStore { what: "CrateScope beside index", key: bkey, why })?
                && ReservedTag::Index.is(b_rec.tag)
            {
                with alloc = alloc {
                    collected.push(Walked { key: bkey.0, tag: b_rec.tag, namespace: b_rec.namespace, bytes: b_rec.bytes });
                }
                summary.expansion_records = summary.expansion_records.saturating_add(1);
                for exp_key in b_rec.bytes.chunks_exact(32).map(key_of) {
                    with alloc = alloc {
                        beside_expansion_keys.push(exp_key);
                    }
                }
            }
        }
    }

    frames.sort_unstable();
    dedup_sorted(&mut frames);
    for &key in frames.iter() {
        let what = "workspace base BZEX01 Names/Heads shard";
        let Some(rec) = lent.get(&key)
            .map_err(|why| PublishedError::RecordStore { what, key, why })?
        else {
            return Err(PublishedError::MissingRecord { what, key });
        };
        if crate::engine_check::world_frame_key(rec.bytes).0 != key.0
            || blaze_build::compiled_world::ItemShardView::from_bytes(rec.bytes).is_err()
        {
            return Err(invalid(key, "invalid or mismatched BZEX01 shard"));
        }
        with alloc = alloc {
            collected.push(Walked { key: key.0, tag: rec.tag, namespace: rec.namespace, bytes: rec.bytes });
        }
        summary.tree_records = summary.tree_records.saturating_add(1);
    }

    beside_expansion_keys.sort_unstable();
    dedup_sorted(&mut beside_expansion_keys);
    for &exp_key in beside_expansion_keys.iter() {
        let Some(rec) = lent
            .get(&exp_key)
            .map_err(|why| PublishedError::RecordStore { what: "CrateScope expansion record", key: exp_key, why })?
        else {
            return Err(PublishedError::MissingRecord { what: "CrateScope expansion record", key: exp_key });
        };
        with alloc = alloc {
            collected.push(Walked { key: exp_key.0, tag: rec.tag, namespace: rec.namespace, bytes: rec.bytes });
        }
        summary.expansion_records = summary.expansion_records.saturating_add(1);
    }

    // Deduplicate deterministically by key so `out` has canonical order (rule 25).
    collected.sort_unstable_by_key(|w| w.key);
    dedup_walked(&mut collected);
    out.reserve(collected.len());
    for item in collected.iter() {
        out.push(*item);
    }
    Ok(summary)
}

/// Summary returned by [`walk_test_receipts`] / [`walk_test_receipts_from_state`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TestReceiptWalk {
    /// `BZTS` v4 suite state key.
    pub suite_state: CasKey,
    /// `BZTH` suite head key.
    pub head: CasKey,
    /// `BZPS` reverse postings key.
    pub postings: CasKey,
    /// Number of canonical 16-byte `BZTR` v2 kept `Slot::Pass` records bundled.
    pub passes: u32,
    /// Number of head rows skipped because they were not publishable kept passes (e.g.
    /// `Last::Failed`, `Last::NotKept`, `Last::Unsettled`, or non-canonical/missing pass).
    pub skipped_non_pass: u32,
}

/// Validates a `BZSR` v4 `SuiteReceipt` header, checks `expected_suite_cert`, and extracts `(head_key, postings_key)`.
pub(crate) fn parse_bzts_v4_header(bytes: &[u8], expected_suite_cert: &[u8; 32]) -> Option<(CasKey, CasKey)> {
    if bytes.len() < SUITE_STATE_HEADER_LEN || bytes.get(0..4) != Some(&SUITE_STATE_MAGIC) {
        return None;
    }
    let mut ver_arr = [0u8; 4];
    ver_arr.copy_from_slice(bytes.get(4..8)?);
    if u32::from_le_bytes(ver_arr) != SUITE_STATE_VERSION {
        return None;
    }
    if bytes.get(40..72) != Some(&expected_suite_cert[..]) {
        return None;
    }
    let mut head = [0u8; 32];
    head.copy_from_slice(bytes.get(104..136)?);
    let mut postings = [0u8; 32];
    postings.copy_from_slice(bytes.get(136..168)?);
    Some((CasKey(ContentId(head)), CasKey(ContentId(postings))))
}

/// Walks a suite's `SuiteReceipt` bundle `(BZTS, BZTH, BZPS, [kept BZTR passes without output])`
/// starting from the checkout's suite head pointer `test.head.<checkout_hash>.<suite_id>`.
///
/// Failure records, unkept passes and passing-test captures stay local.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 SuiteReceipt publish walk wired in Phase 3"))]
pub fn walk_test_receipts<'l, D: Driver>(
    lent: &'l Lent<D, StoreAlloc>,
    checkout_hash: ContentId,
    suite_id: ContentId,
    expected_suite_cert: [u8; 32],
    out: &mut OwnVec<Walked<'l>, StoreAlloc>,
) -> Result<TestReceiptWalk, PublishedError> {
    let ptr_key = crate::test_cache::suite_head_ptr_key(crate::test_cache::CheckoutHash(checkout_hash), suite_id);
    let Some(state_key) = lent
        .pointed(TestIndex::TAG, &ptr_key)
        .map_err(|why| PublishedError::RecordStore { what: "test suite head pointer", key: ptr_key, why })?
    else {
        return Err(PublishedError::MissingRecord { what: "test suite head pointer", key: ptr_key });
    };
    walk_test_receipts_from_state(lent, state_key, expected_suite_cert, out)
}

/// Walks a suite's `SuiteReceipt` bundle directly from its `BZTS` v4 `state_key`, bundling
/// `(BZTS, BZTH, BZPS, [kept BZTR passes without output])`.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 SuiteReceipt direct state walk wired in Phase 3"))]
pub fn walk_test_receipts_from_state<'l, D: Driver>(
    lent: &'l Lent<D, StoreAlloc>,
    state_key: CasKey,
    expected_suite_cert: [u8; 32],
    out: &mut OwnVec<Walked<'l>, StoreAlloc>,
) -> Result<TestReceiptWalk, PublishedError> {
    let alloc = *lent.alloc();
    let Some(state_rec) = lent
        .get(&state_key)
        .map_err(|why| PublishedError::RecordStore { what: "BZTS suite state", key: state_key, why })?
    else {
        return Err(PublishedError::MissingRecord { what: "BZTS suite state", key: state_key });
    };
    if state_rec.tag != TestIndex::TAG {
        return Err(PublishedError::TestReceipt { what: "BZTS suite state tag", key: state_key });
    }
    let Some((head_key, postings_key)) = parse_bzts_v4_header(state_rec.bytes, &expected_suite_cert) else {
        return Err(PublishedError::TestReceipt { what: "BZTS v4 header or suite_cert", key: state_key });
    };
    if crate::test_cache::state_has_env_var_reads(state_rec.bytes) != Some(false) {
        return Err(PublishedError::TestReceipt {
            what: "BZTS contains local secret-keyed EnvVar reads (refused for remote publish)",
            key: state_key,
        });
    }

    let Some(head_rec) = lent
        .get(&head_key)
        .map_err(|why| PublishedError::RecordStore { what: "BZTH suite head", key: head_key, why })?
    else {
        return Err(PublishedError::MissingRecord { what: "BZTH suite head", key: head_key });
    };
    if head_rec.tag != TestIndex::TAG {
        return Err(PublishedError::TestReceipt { what: "BZTH suite head tag", key: head_key });
    }
    let head = TestHead::open(head_rec.bytes)
        .map_err(|_| PublishedError::TestReceipt { what: "BZTH suite head payload", key: head_key })?;

    let Some(postings_rec) = lent
        .get(&postings_key)
        .map_err(|why| PublishedError::RecordStore { what: "BZPS suite postings", key: postings_key, why })?
    else {
        return Err(PublishedError::MissingRecord { what: "BZPS suite postings", key: postings_key });
    };
    if postings_rec.tag != TestPostings::TAG {
        return Err(PublishedError::TestReceipt { what: "BZPS suite postings tag", key: postings_key });
    }
    let _ = TestPostingsRec::open(postings_rec.bytes)
        .map_err(|_| PublishedError::TestReceipt { what: "BZPS suite postings payload", key: postings_key })?;

    let mut pass_keys = with alloc = alloc { Scratch::new() };
    let mut skipped_non_pass = 0u32;
    for row in head.rows() {
        match row.kept.last {
            TestLast::Passed { address } => {
                // Only ever query `Slot::Pass` — NEVER `Slot::Failure`.
                with alloc = alloc {
                    pass_keys.push(crate::test_cache::result_slot_key(address, TestSlot::Pass));
                }
            }
            TestLast::Unsettled { .. } | TestLast::Failed | TestLast::NotKept(_) => {
                skipped_non_pass = skipped_non_pass.saturating_add(1);
            }
        }
    }
    pass_keys.sort_unstable();
    dedup_sorted(&mut pass_keys);

    let mut collected = with alloc = alloc { Scratch::with_capacity(3usize.saturating_add(pass_keys.len())) };
    with alloc = alloc {
        collected.push(Walked { key: state_key.0, tag: state_rec.tag, namespace: state_rec.namespace, bytes: state_rec.bytes });
    }
    with alloc = alloc {
        collected.push(Walked { key: head_key.0, tag: head_rec.tag, namespace: head_rec.namespace, bytes: head_rec.bytes });
    }
    with alloc = alloc {
        collected.push(Walked { key: postings_key.0, tag: postings_rec.tag, namespace: postings_rec.namespace, bytes: postings_rec.bytes });
    }

    let mut passes = 0u32;
    for &pass_key in pass_keys.iter() {
        let Some(rec) = lent
            .get(&pass_key)
            .map_err(|why| PublishedError::RecordStore { what: "BZTR pass record", key: pass_key, why })?
        else {
            skipped_non_pass = skipped_non_pass.saturating_add(1);
            continue;
        };
        // The fixed-size form has no captured stdout or stderr.
        if rec.tag != TestRun::TAG || rec.bytes.len() != PASS_LEN {
            skipped_non_pass = skipped_non_pass.saturating_add(1);
            continue;
        }
        match test_result::open(rec.bytes) {
            Ok(TestVerdict::Pass(passed)) if passed.kept.is_ok() => {
                with alloc = alloc {
                    collected.push(Walked { key: pass_key.0, tag: rec.tag, namespace: rec.namespace, bytes: rec.bytes });
                }
                passes = passes.saturating_add(1);
            }
            _ => {
                skipped_non_pass = skipped_non_pass.saturating_add(1);
            }
        }
    }

    collected.sort_unstable_by_key(|w| w.key);
    dedup_walked(&mut collected);
    out.reserve(collected.len());
    for item in collected.iter() {
        out.push(*item);
    }

    Ok(TestReceiptWalk {
        suite_state: state_key,
        head: head_key,
        postings: postings_key,
        passes,
        skipped_non_pass,
    })
}

fn dedup_walked(records: &mut blaze_own::cap::Vec<Walked<'_>>) {
    let mut kept = 0;
    for read in 0..records.len() {
        let record = records[read];
        if kept == 0 || records[kept - 1].key != record.key {
            records[kept] = record;
            kept += 1;
        }
    }
    records.truncate(kept);
}

/// Classification of a `Namespace::PUBLIC` record walked under `tool.<toolchain>` (`std` + `bstd`
/// transitive closure published to R2 / folder origins).
#[cfg(any(test, feature = "publish"))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ToolchainRecordKind {
    /// Checked/typechecked body record (`CHECKED_RECORD_MAGIC` or `BZR1`-enveloped `Typed`).
    Typed,
    /// Structurally validated AIR record (`BZAIR01`).
    BodyIr,
    /// Pre-LTO verified LIR payload (`BLZLIR02`).
    Lir,
    /// Sealed opt `CodeRecord` (`ReservedTag::Code` readable via `blaze_tier::record::read`).
    OptCode,
    /// Code entry / index record (`bzcent01` or `BLZOLT01`).
    CodeEntry,
    /// Proc-macro / macro expansion record (`ReservedTag::Expansion`).
    Expansion,
    /// Other `ReservedTag::Drive` or auxiliary toolchain record (`CrateScope`, `Signature`, etc.).
    DriveOther,
}

/// Counts of `Namespace::PUBLIC` toolchain records (`std` + `bstd` transitive closure) by kind.
#[cfg(any(test, feature = "publish"))]
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(crate) struct ToolchainRecordCounts {
    pub typed: usize,
    pub body_ir: usize,
    pub lir: usize,
    pub opt_code: usize,
    pub code_entries: usize,
    pub expansions: usize,
    pub drive_other: usize,
}

#[cfg(any(test, feature = "publish"))]
impl ToolchainRecordCounts {
    /// Returns `true` when any prebuilt `std` + `bstd` artifact (`Typed`, `BZAIR01`, `BLZLIR02`,
    /// opt `CodeRecord`, or `CodeEntry`) is present in the published set.
    pub(crate) fn has_std_bstd_artifacts(self) -> bool {
        self.typed > 0 || self.body_ir > 0 || self.lir > 0 || self.opt_code > 0 || self.code_entries > 0
    }
}

/// Classifies a walked toolchain record so `blaze store publish`
/// can account for `std` + `bstd` `Typed`, `BZAIR01`, `BLZLIR02`, and opt `CodeRecord` coverage.
#[cfg(any(test, feature = "publish"))]
pub(crate) fn classify_toolchain_record(tag: Tag, bytes: &[u8]) -> ToolchainRecordKind {
    if ReservedTag::Expansion.is(tag) {
        return ToolchainRecordKind::Expansion;
    }
    if ReservedTag::Code.is(tag) {
        if bytes.starts_with(blaze_ladder::run::make_one::export_lto::BUILT_LIR_CACHE_MAGIC) {
            return ToolchainRecordKind::Lir;
        }
        if bytes.starts_with(&blaze_ladder::code_records::ENTRY_MAGIC)
            || bytes.starts_with(blaze_ladder::run::make_one::export_lto::LTO_SCC_CACHE_MAGIC)
            || bytes.starts_with(blaze_ladder::run::make_one::export_lto::LTO_THIN_SUMMARY_MAGIC)
        {
            return ToolchainRecordKind::CodeEntry;
        }
        if blaze_tier::record::read(bytes).is_ok() {
            return ToolchainRecordKind::OptCode;
        }
        return ToolchainRecordKind::CodeEntry;
    }
    match blaze_typeck::typed_body::open_air_record(bytes) {
        Ok(_) => return ToolchainRecordKind::BodyIr,
        Err(error) => bstd::error::ignored(error, Ignore::AirClassificationProbe),
    }
    if bytes.starts_with(&blaze_typeck::checked_record::CHECKED_RECORD_MAGIC)
        || bytes.starts_with(&crate::store::record_codec::MAGIC)
    {
        return ToolchainRecordKind::Typed;
    }
    ToolchainRecordKind::DriveOther
}

/// Summarizes all `Namespace::PUBLIC` records in `walked` by [`ToolchainRecordKind`].
#[cfg(any(test, feature = "publish"))]
pub(crate) fn summarize_toolchain_records(walked: &[Walked<'_>]) -> ToolchainRecordCounts {
    let mut counts = ToolchainRecordCounts::default();
    for item in walked {
        if item.namespace != Namespace::PUBLIC {
            continue;
        }
        match classify_toolchain_record(item.tag, item.bytes) {
            ToolchainRecordKind::Typed => counts.typed += 1,
            ToolchainRecordKind::BodyIr => counts.body_ir += 1,
            ToolchainRecordKind::Lir => counts.lir += 1,
            ToolchainRecordKind::OptCode => counts.opt_code += 1,
            ToolchainRecordKind::CodeEntry => counts.code_entries += 1,
            ToolchainRecordKind::Expansion => counts.expansions += 1,
            ToolchainRecordKind::DriveOther => counts.drive_other += 1,
        }
    }
    counts
}

/// Every record the root `tool.<toolchain>` keeps, added to `out` in the root's order (the
/// layout sorts): through each index it names to each key the index holds. Deduplicates repeated
/// keys across indexes and resolves any `PointerTag` entries pointing at `ReservedTag::Code`
/// targets cleanly. No root: nothing.
#[cfg(any(test, feature = "publish"))]
pub(crate) fn walk_toolchain<'l, D: Driver>(lent: &'l Lent<D, StoreAlloc>, toolchain: ToolchainId, out: &mut std::vec::Vec<Walked<'l>, StoreAlloc>) -> Result<(), PublishedError> {
    let root = RootName::toolchain(toolchain);
    let store = |why| PublishedError::Store { root, why };
    let Some(at) = lent.root_named(root.as_str()) else { return Ok(()) };
    let Some(indexes) = lent.get(&at).map_err(store)? else { return Err(PublishedError::Gone { root, key: at }) };
    if reach_of(indexes.tag) != TagReach::Indexes {
        return Err(PublishedError::NotIndexed { root, key: at });
    }
    let alloc = *lent.alloc();
    let mut seen = guard(Set::new(), alloc);
    for index in indexes.bytes.chunks_exact(32).map(key_of) {
        let Some(keys) = lent.get(&index).map_err(store)? else { return Err(PublishedError::Gone { root, key: index }) };
        if reach_of(keys.tag) != TagReach::IndexKeys {
            return Err(PublishedError::NotIndexed { root, key: index });
        }
        for key in keys.bytes.chunks_exact(32).map(key_of) {
            let first = with alloc = alloc { seen.0.insert(key.0.0) };
            if !first {
                continue;
            }
            match lent.get(&key) {
                Ok(Some(record)) => {
                    out.push(Walked { key: key.0, tag: record.tag, namespace: record.namespace, bytes: record.bytes });
                }
                Ok(None) => return Err(PublishedError::Gone { root, key }),
                Err(LentError::PointerTag { .. }) => {
                    // Pointer keys live in Namespace::LOCAL; if one points at a Code record, follow
                    // it so any PUBLIC target record is still walked without aborting the publish.
                    match lent.pointed(ReservedTag::Code.tag(), &key) {
                        Ok(Some(target)) => {
                            let first = with alloc = alloc { seen.0.insert(target.0.0) };
                            if !first {
                                continue;
                            }
                            let Some(record) = lent.get(&target).map_err(store)? else {
                                return Err(PublishedError::Gone { root, key: target });
                            };
                            out.push(Walked { key: target.0, tag: record.tag, namespace: record.namespace, bytes: record.bytes });
                        }
                        Ok(None) | Err(LentError::TargetGone { .. }) => {}
                        Err(why) => return Err(store(why)),
                    }
                }
                Err(why) => return Err(store(why)),
            }
        }
    }
    Ok(())
}

/// The origin named for a publish: a folder; an `http://` or `https://` one refused by name for
/// every blaze (a shared origin is written by CI and the remote workers alone).
pub(crate) fn folder_only(origin: &str) -> Result<&str, PublishedError> {
    if origin.starts_with("http://") || origin.starts_with("https://") {
        return Err(PublishedError::HttpOrigin);
    }
    Ok(origin)
}

/// The highest generation of `set` this home has taken; 0 when it has taken none.
pub(crate) fn floor<D: Driver>(lent: &Lent<D, StoreAlloc>, set: &ContentId) -> Result<u64, PublishedError> {
    Ok(seen(lent, set)?.generation)
}

/// What this home holds of `set`: its floor and when its head was last asked; zeros when it
/// has taken none.
pub(crate) fn seen<D: Driver>(lent: &Lent<D, StoreAlloc>, set: &ContentId) -> Result<Seen, PublishedError> {
    let root = RootName::published_floor(set);
    let store = |why| PublishedError::Store { root, why };
    let Some(at) = lent.root_named(root.as_str()) else { return Ok(Seen { generation: 0, asked_wall_ns: 0 }) };
    // A root's record is the keys it names: one, the floor record's.
    let Some(named) = lent.get(&at).map_err(store)? else { return Err(PublishedError::Gone { root, key: at }) };
    if named.bytes.len() != 32 {
        return Err(PublishedError::Floor { root, len: named.bytes.len() });
    }
    let key = key_of(named.bytes);
    let Some(record) = lent.get(&key).map_err(store)? else { return Err(PublishedError::Gone { root, key }) };
    let bytes = record.bytes;
    if !ReservedTag::Floor.is(record.tag) ||bytes.len() != FLOOR_LEN || bytes[..4] != FLOOR_MAGIC || bytes[4..36] != set.0 {
        return Err(PublishedError::Floor { root, len: bytes.len() });
    }
    let word = |at: usize| {
        let mut word = [0u8; 8];
        word.copy_from_slice(&bytes[at..at + 8]);
        u64::from_le_bytes(word)
    };
    Ok(Seen { generation: word(36), asked_wall_ns: word(44) })
}

/// Keeps `generation` as the floor of `set` from the next commit on, its head asked at
/// `asked_wall_ns` (the command's wall clock): a `LOCAL` record (this home's fact, never
/// published) under the root `pubf.<set>`.
pub(crate) fn keep_floor<D: Driver>(place: &mut PlainPlace<'_, D>, set: &ContentId, generation: u64, asked_wall_ns: u64) -> Result<(), PublishedError> {
    let mut bytes = [0u8; FLOOR_LEN];
    bytes[..4].copy_from_slice(&FLOOR_MAGIC);
    bytes[4..36].copy_from_slice(&set.0);
    bytes[36..44].copy_from_slice(&generation.to_le_bytes());
    bytes[44..].copy_from_slice(&asked_wall_ns.to_le_bytes());
    let key = ContentId::of(FLOOR_DOMAIN, &bytes);
    place.put_record(blaze_drive::Key(key), false, ReservedTag::Floor.tag(), &bytes).map_err(PublishedError::Place)?;
    let root = RootName::published_floor(set);
    place.lent().root_for(root.as_str(), &[CasKey(key)], TOOLCHAIN_LIFE_NS).map_err(|why| PublishedError::Store { root, why })?;
    Ok(())
}

/// The write of a set to a folder origin: in a trusted builder's blaze (blaze-cli's `publish`
/// feature turns on blaze-remote's `sign`, D136), and under test.
#[cfg(any(test, feature = "publish"))]
pub(crate) mod folder {
    use blaze_own::{Alloc, Vec};
    use blaze_remote::PublicKey;
    use blaze_remote::published::set::{SetCheck, SetName, is_object_name, write_rank};
    use blaze_remote::published::{Candidate, Class, Layout, lay_out_bound};
    use blaze_remote::read::form::HEAD_LEN;
    use blaze_remote::read::{Head, Namespace, Object, Sealed};
    use blaze_remote::trust::{Ledger, Signer};
    use bstd::cx::Cx;
    use bstd::fs::{Content, Dir, FsKind, ReadWrite};
    use bstd::path::Path;

    use super::{PublishedError, Walked};

    /// Payload bytes a segment holds at most, and index entries a page.
    pub(crate) const SEGMENT_BYTES: u64 = 32 << 20;
    pub(crate) const PAGE_ENTRIES: u32 = 256;

    /// The order objects are written in: the head last, or (the planted bug) first.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub(crate) enum Order {
        HeadLast,
        #[cfg_attr(not(test), allow(dead_code, reason = "the planted order: the publish DST's control"))]
        HeadFirst,
    }

    /// A set laid out for its folder: at `generation`; `unchanged` when the folder's head is
    /// already these bytes (nothing is written).
    pub(crate) struct Plan<'a> {
        pub objects: Vec<Sealed<'a>, Alloc<'a>>,
        pub generation: u64,
        pub unchanged: bool,
        pub published: u32,
        pub left_out: u32,
    }

    /// The signer whose seed is the file at `path` (64 hex digits): read through the granted
    /// folder, at most 66 bytes, never printed, recorded or put in an error.
    pub(crate) fn signer_from_file(cx: &Cx, dir: &Dir<ReadWrite>, path: &Path) -> Result<Signer, PublishedError> {
        let failed = |error| PublishedError::Folder { what: "the signer's key file", error };
        let file = dir.open_read(cx, path).map_err(failed)?;
        let mut text = [0u8; 66];
        let n = file.read_into(&mut text, 0).wait(cx).map_err(failed)?;
        let Some(seed) = core::str::from_utf8(&text[..n]).ok().and_then(PublicKey::from_hex) else {
            return Err(PublishedError::SignerKey);
        };
        Ok(Signer::from_seed(&seed.0))
    }

    fn made(cx: &Cx, dir: &Dir<ReadWrite>, part: &str) -> Result<Dir<ReadWrite>, PublishedError> {
        let path = Path::new(part).map_err(PublishedError::Path)?;
        match dir.make_dir_synced(cx, &path) {
            Ok(made) => Ok(made),
            Err(error) if error.kind == FsKind::Exists => Ok(dir.subdir(&path)),
            Err(error) => Err(PublishedError::Folder { what: "a set's folder", error }),
        }
    }

    /// The set's folder beneath `origin`, made where it is not: `public/<toolchain>/<target>`.
    pub(crate) fn set_dir(cx: &Cx, origin: &Dir<ReadWrite>, set: &SetName<'_>) -> Result<Dir<ReadWrite>, PublishedError> {
        let [public, toolchain, target] = set.dir();
        let public = made(cx, origin, public)?;
        let toolchain = made(cx, &public, toolchain)?;
        made(cx, &toolchain, target)
    }

    /// The folder's head, checked as a reader checks it (bound to `set`, signed by `signer`):
    /// `None` when there is none. At most one byte past a head is read.
    fn current_head(cx: &Cx, dir: &Dir<ReadWrite>, set: &SetName<'_>, signer: &Signer, ledger: &Ledger<'_>) -> Result<Option<([u8; HEAD_LEN], Head)>, PublishedError> {
        let failed = |error| PublishedError::Folder { what: "the set's head", error };
        let path = Path::new("head").map_err(PublishedError::Path)?;
        let file = match dir.open_read(cx, &path) {
            Ok(file) => file,
            Err(error) if error.kind == FsKind::NotFound => return Ok(None),
            Err(error) => return Err(failed(error)),
        };
        let mut bytes = [0u8; HEAD_LEN + 1];
        let n = file.read_into(&mut bytes, 0).wait(cx).map_err(failed)?;
        let keys = [signer.public()];
        let head = Head::decode(&bytes[..n], Namespace::PUBLIC, &SetCheck { set: set.id(), keys: &keys, seen: 0, ledger }).map_err(PublishedError::Head)?;
        let mut held = [0u8; HEAD_LEN];
        held.copy_from_slice(&bytes[..HEAD_LEN]);
        Ok(Some((held, head)))
    }

    /// `records` laid out for the folder `dir` of `set`: at its head's generation when that lays
    /// out the same head (unchanged), else at the next one (1 for an empty folder).
    pub(crate) fn plan<'a>(cx: &Cx, dir: &Dir<ReadWrite>, set: &SetName<'_>, records: &[Walked<'_>], signer: &Signer, alloc: Alloc<'a>) -> Result<Plan<'a>, PublishedError> {
        plan_sized(cx, dir, set, records, signer, SEGMENT_BYTES, alloc)
    }

    /// [`plan`] with segments cut at `segment_bytes` of payloads (a test cuts many).
    pub(crate) fn plan_sized<'a>(cx: &Cx, dir: &Dir<ReadWrite>, set: &SetName<'_>, records: &[Walked<'_>], signer: &Signer, segment_bytes: u64, alloc: Alloc<'a>) -> Result<Plan<'a>, PublishedError> {
        let id = set.id();
        let candidates = with alloc = alloc {
            let mut candidates = super::Scratch::with_capacity(records.len());
            for record in records {
                candidates.push(Candidate { key: record.key, tag: record.tag, namespace: record.namespace, class: Class::Toolchain, bytes: record.bytes });
            }
            candidates
        };
        let lay = |generation| {
            let layout = Layout { segment_bytes, page_entries: PAGE_ENTRIES, generation };
            lay_out_bound(&candidates, layout, Some(&id), signer, alloc).map_err(PublishedError::Lay)
        };
        // The publisher's one check of its folder's head, counted in a ledger of its own.
        let ledger = Ledger::new(alloc);
        let current = current_head(cx, dir, set, signer, &ledger)?;
        let generation = current.as_ref().map_or(1, |(_, head)| head.generation);
        let laid = lay(generation)?;
        let same = current.as_ref().is_some_and(|(bytes, _)| laid.objects.iter().any(|sealed| sealed.object == Object::Head && sealed.bytes.as_slice() == bytes.as_slice()));
        if same || current.is_none() {
            return Ok(Plan { objects: laid.objects, generation, unchanged: same, published: laid.published, left_out: laid.left_out });
        }
        let generation = generation + 1;
        let laid = lay(generation)?;
        Ok(Plan { objects: laid.objects, generation, unchanged: false, published: laid.published, left_out: laid.left_out })
    }

    /// Seals a `BZPK` v1 pack index (`Object::PackIndex(pack_digest)`) summarizing every
    /// `Object::Segment` (and optional `Object::WireSegment` companion) in `plan.objects`.
    pub(crate) fn seal_pack_index<'a>(
        closure_id: blaze_ids::ContentId,
        plan: &Plan<'_>,
        alloc: Alloc<'a>,
    ) -> Result<Sealed<'a>, PublishedError> {
        blaze_remote::read::publish::seal_pack_index(Namespace::PUBLIC, closure_id, plan.objects.as_slice(), alloc)
            .map_err(PublishedError::Pack)
    }

    /// [`plan_sized`] plus a sealed `BZPK` v1 `Object::PackIndex(pack_digest)` appended to
    /// `plan.objects` (rank 0: written before the rank-2 `head` by [`write`]).
    #[expect(clippy::too_many_arguments, reason = "pack-emitting twin of plan_sized")]
    pub(crate) fn plan_with_pack<'a>(
        cx: &Cx,
        dir: &Dir<ReadWrite>,
        set: &SetName<'_>,
        records: &[Walked<'_>],
        signer: &Signer,
        segment_bytes: u64,
        closure_id: blaze_ids::ContentId,
        alloc: Alloc<'a>,
    ) -> Result<(Plan<'a>, blaze_ids::ContentId), PublishedError> {
        let mut plan = plan_sized(cx, dir, set, records, signer, segment_bytes, alloc)?;
        let pack_obj = seal_pack_index(closure_id, &plan, alloc)?;
        let pack_digest = match pack_obj.object {
            Object::PackIndex(id) => id,
            _ => unreachable!("seal_pack_index always returns Object::PackIndex"),
        };
        plan.objects.push(pack_obj);
        Ok((plan, pack_digest))
    }

    /// The plan's objects written into `dir` in `order`, each whole by a rename with its bytes
    /// flushed and the folder's names synced, at most `most` of them (a test stops it there, as
    /// a crash would): how many were written.
    ///
    /// Full `Order::HeadLast` publishes batch all rank-0/1 objects into one linear `Dir::txn()`
    /// (`commit_barrier`, syncing the directory once) before publishing the rank-2 head synced,
    /// preserving the `HeadLast` crash invariant while cutting `O(N)` directory syncs to 2.
    pub(crate) fn write(cx: &Cx, dir: &Dir<ReadWrite>, plan: &Plan<'_>, order: Order, most: usize) -> Result<usize, PublishedError> {
        const WHAT: [&str; 3] = ["an object named by its digest", "the prefix", "the head"];
        if order == Order::HeadLast && most >= plan.objects.len() {
            let mut txn = dir.txn();
            let mut written = 0;
            for rank in [0u8, 1u8] {
                for sealed in plan.objects.iter().filter(|sealed| write_rank(&sealed.object) == rank) {
                    let name = sealed.object.name();
                    assert!(is_object_name(name.as_str()), "an object's name is made from a digest's hex alone");
                    let path = match Path::new(name.as_str()) {
                        Ok(p) => p,
                        Err(e) => {
                            let _ = txn.abort(cx);
                            return Err(PublishedError::Path(e));
                        }
                    };
                    if let Err(error) = txn.publish(cx, &path, Content::bytes(&sealed.bytes)) {
                        let _ = txn.abort(cx);
                        return Err(PublishedError::Folder { what: WHAT[usize::from(rank)], error });
                    }
                    written += 1;
                }
            }
            if txn.is_empty() {
                txn.abort(cx).map_err(|error| PublishedError::Folder { what: WHAT[0], error })?;
            } else {
                txn.commit_barrier(cx).map_err(|error| PublishedError::Folder { what: WHAT[0], error })?;
            }
            for sealed in plan.objects.iter().filter(|sealed| write_rank(&sealed.object) == 2) {
                let name = sealed.object.name();
                assert!(is_object_name(name.as_str()), "an object's name is made from a digest's hex alone");
                let path = Path::new(name.as_str()).map_err(PublishedError::Path)?;
                dir.publish_synced(cx, &path, Content::bytes(&sealed.bytes)).map_err(|error| PublishedError::Folder { what: WHAT[2], error })?;
                written += 1;
            }
            return Ok(written);
        }
        let ranks: [u8; 3] = match order {
            Order::HeadLast => [0, 1, 2],
            Order::HeadFirst => [2, 1, 0],
        };
        let mut written = 0;
        for rank in ranks {
            for sealed in plan.objects.iter().filter(|sealed| write_rank(&sealed.object) == rank) {
                if written == most {
                    return Ok(written);
                }
                let name = sealed.object.name();
                assert!(is_object_name(name.as_str()), "an object's name is made from a digest's hex alone");
                let path = Path::new(name.as_str()).map_err(PublishedError::Path)?;
                dir.publish_synced(cx, &path, Content::bytes(&sealed.bytes)).map_err(|error| PublishedError::Folder { what: WHAT[usize::from(rank)], error })?;
                written += 1;
            }
        }
        Ok(written)
    }
}

#[cfg(test)]
mod tests {
    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::{Namespace, Settings};
    use blaze_drive::{Key as DriveKey, Kind as DriveKind, Name as DriveName};
    use blaze_engine::{Answer, Gen, Phase, Row, Stage, pages::{self as engine_pages, Kept}, task_table::TaskTable};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::{Kind as _, ReservedTag, TestIndex, TestPostings, TestRun};
    use blaze_own::Vec as OwnVec;

    use crate::guarded::Scratch;
    use blaze_run::head::{self as test_head, HeadRow, ReadDigest};
    use blaze_run::plan::{Address, Last, NotKept};
    use blaze_run::postings::{self as test_postings, Ask, FnName, ReadName};
    use blaze_run::result::{self as test_result, Captured, Ended, Failed, PASS_LEN, Passed, Slot, Verdict};
    use blaze_run::{CheckoutKey, TestId};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::{
        PublishedError, ToolchainId, Walked, test_receipt_name, test_receipt_set_id, test_receipt_set_key, walk_test_receipts,
        walk_workspace_base, workspace_base_name, workspace_base_set_id, workspace_base_set_key,
    };
    use crate::store::plain_place::PlainPlace;
    use crate::store::{Facts, Home};
    use crate::test_cache::{CheckoutHash, result_slot_key, suite_head_ptr_key};

    fn make_bzts_v4<'a>(
        suite_cert: [u8; 32],
        head_key: CasKey,
        postings_key: CasKey,
        alloc: blaze_own::Alloc<'a>,
    ) -> Scratch<'a, u8> {
        with alloc = alloc {
            let mut out = Scratch::with_capacity(super::SUITE_STATE_HEADER_LEN);
            out.extend_from_slice(&super::SUITE_STATE_MAGIC);
            out.extend_from_slice(&super::SUITE_STATE_VERSION.to_le_bytes());
            out.extend_from_slice(&[0x11; 32]); // cert
            out.extend_from_slice(&suite_cert);
            out.extend_from_slice(&[0x22; 32]); // tools_digest
            out.extend_from_slice(&head_key.0.0);
            out.extend_from_slice(&postings_key.0.0);
            // 7 u32 counts (all zero)
            out.extend_from_slice(&[0u8; 4 * 7]);
            out
        }
    }

    #[test]
    fn workspace_base_and_test_receipt_names_are_deterministic_and_path_safe() {
        let alloc = blaze_own::testing::heap().alloc();
        let ws = ContentId([0xab; 32]);
        let tools = ContentId([0xcd; 32]);
        let suite = ContentId([0xef; 32]);
        let cert = [0x42; 32];

        let ws_name = workspace_base_name(ws, "aarch64-apple-darwin", tools, alloc).expect("valid triple");
        assert!(ws_name.0.as_str().starts_with("ws."));
        assert!(ws_name.0.as_str().contains(".aarch64-apple-darwin."));
        assert_eq!(ws_name.0.as_str().len(), 3 + 64 + 1 + "aarch64-apple-darwin".len() + 1 + 64);

        let ws_key_1 = workspace_base_set_key(ws, "aarch64-apple-darwin", tools).expect("ws key");
        let ws_key_2 = workspace_base_set_key(ws, "aarch64-apple-darwin", tools).expect("ws key repeat");
        assert_eq!(ws_key_1, ws_key_2);
        let ws_id = workspace_base_set_id(ws, "aarch64-apple-darwin", tools).expect("ws set id");
        let ws_id_linux = workspace_base_set_id(ws, "aarch64-unknown-linux-gnu", tools).expect("linux set id");
        assert_ne!(ws_id, ws_id_linux);

        for bad_triple in ["", "../escape", "a/b", "AARCH64", ".dot", "-dash"] {
            match bstd::test::expect_err(workspace_base_name(ws, bad_triple, tools, alloc).map(|_| ())) {
                PublishedError::Set(_) => {}
                other => panic!("bad triple {bad_triple:?} must be refused, got {other:?}"),
            }
            match bstd::test::expect_err(workspace_base_set_key(ws, bad_triple, tools)) {
                PublishedError::Set(_) => {}
                other => panic!("bad triple {bad_triple:?} key must be refused, got {other:?}"),
            }
        }

        let tr_name = test_receipt_name(ws, suite, cert, alloc);
        assert!(tr_name.0.as_str().starts_with("ws-tests."));
        assert_eq!(tr_name.0.as_str().len(), 9 + 64 + 1 + 64 + 1 + 64);
        let tr_key = test_receipt_set_key(ws, suite, cert);
        let tr_id = test_receipt_set_id(ws, suite, cert).expect("receipt set id");
        let tr_id_other = test_receipt_set_id(ws, suite, [0x43; 32]).expect("other cert id");
        assert_ne!(tr_id, tr_id_other);
        assert_ne!(tr_id, ws_id);
        assert_ne!(tr_key, ws_key_1);
    }

    #[test]
    fn walk_workspace_base_collects_ber7_bep7_bext_and_publishable_task_records() {
        let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/ws-walk"))).expect("home");
        let alloc = blaze_own::testing::heap().alloc();
        let shared = blaze_own::testing::heap().shared();
        let settings = Settings { trusted_writer: true, ..Settings::default() };
        let lent = home.open_store(&settings, Facts { boot: Some(1), nonce: 11 }, alloc).expect("store");

        let scope_name = DriveName::new(DriveKind::CrateScope, ContentId([1; 32]));
        let sig_name = DriveName::new(DriveKind::Signature, ContentId([2; 32]));
        let impl_name = DriveName::new(DriveKind::ImplBucket, ContentId([3; 32]));
        let body_name = DriveName::new(DriveKind::BodyCheck, ContentId([4; 32]));
        let lint_name = DriveName::new(DriveKind::Lint, ContentId([5; 32]));
        let file_name = DriveName::new(DriveKind::FileItems, ContentId([6; 32]));

        let scope_bytes = b"crate-scope-payload";
        let mut builder = blaze_build::compiled_world::ShardSetBuilder::new_in(alloc);
        builder.push_item(blaze_build::compiled_world::item_key_from_content_id(sig_name.subject), 1, b"signature-payload");
        let shards = builder.finish().expect("build head shard");
        let frame = shards.shards()[0].as_bytes();
        let frame_key = crate::engine_check::world_frame_key(frame);
        let sig_bytes = blaze_drive::record::write_listed(
            DriveName::new(DriveKind::Signature, frame_key.0), frame_key.0, frame_key.0, &[],
            &blaze_drive::record::Listed { parts: &[], paths: &[], findings: &[] }, b"trailer", alloc,
        );
        let impl_bytes = b"impl-bucket-payload";
        let body_bytes = b"body-check-payload";
        let lint_bytes = b"local-lint-payload";
        let exp_bytes = b"macro-expansion-payload";

        let scope_key = blaze_drive::key::content_key(scope_bytes);
        let sig_key = crate::engine_check::signature_group_key(&sig_bytes);
        let impl_key = blaze_drive::key::content_key(impl_bytes);
        let body_key = blaze_drive::key::content_key(body_bytes);
        let lint_key = blaze_drive::key::content_key(lint_bytes);
        let exp_key = blaze_drive::key::content_key(exp_bytes);

        let mut kept = Kept::new_in(shared);
        kept.answer = Answer::new_in(shared);
        kept.answer.serial = Gen(1);
        for (name, key) in [
            (scope_name, scope_key),
            (sig_name, sig_key),
            (impl_name, impl_key),
            (body_name, body_key),
            (lint_name, lint_key),
        ] {
            kept.answer.by_file.entry(file_name).or_insert_with(|| OwnVec::new_in(shared)).push(name);
            kept.answer.rows.insert(
                name,
                Row {
                    key,
                    phase: Phase::new(Stage::Names, 0),
                    file: file_name,
                    source: ContentId([9; 32]),
                    out: key.0,
                    serial: Gen(1),
                    findings: 0,
                    inline: false,
                    failed: false,
                    defines: OwnVec::new_in(shared),
                    reads: OwnVec::new_in(shared),
                    by_cell: OwnVec::new_in(shared),
                },
            );
            kept.records.insert(name, key);
        }
        for members in kept.answer.by_file.values_mut() {
            members.sort_unstable();
        }

        let mut tasks = TaskTable::new_in(shared);
        let encoded = engine_pages::encode_compact(&kept, &mut tasks, None, shared).expect("encode compact BER7");

        {
            let mut place = PlainPlace::new(&lent, true);
            for (k, bytes) in encoded.puts.iter() {
                place.put_record(*k, true, ReservedTag::Drive.tag(), bytes.as_slice()).expect("put page/root");
            }
            for &(k, bytes) in &[
                (scope_key, &scope_bytes[..]),
                (sig_key, &sig_bytes[..]),
                (frame_key, frame),
                (impl_key, &impl_bytes[..]),
                (body_key, &body_bytes[..]),
                (lint_key, &lint_bytes[..]),
            ] {
                place.put_record(k, true, ReservedTag::Drive.tag(), bytes).expect("put task record");
            }
            place.put_record(exp_key, true, ReservedTag::Expansion.tag(), exp_bytes).expect("put expansion");
            // File expansion beside CrateScope as PUBLIC index so walk_workspace_base captures both.
            let bkey = super::beside_key(CasKey(scope_key.0));
            lent.put(&bkey, Namespace::PUBLIC, ReservedTag::Index.tag(), &exp_key.0.0).expect("put beside index");
            place.commit().expect("commit");
        }

        let mut walked: OwnVec<Walked<'_>, super::StoreAlloc> = OwnVec::new_in(alloc);
        let summary = walk_workspace_base(&lent, encoded.root, shared, &mut walked).expect("walk workspace base");
        assert!(summary.pages >= 1);
        assert!(summary.task_chunks >= 1);
        assert_eq!(summary.task_records, 4, "CrateScope + Signature + ImplBucket + BodyCheck walked");
        assert_eq!(summary.expansion_records, 2, "beside index + expansion record walked");

        let has_key = |k: DriveKey| walked.iter().any(|w| w.key == k.0);
        assert!(has_key(encoded.root), "BER7 root walked");
        assert!(has_key(scope_key), "CrateScope walked");
        assert!(has_key(sig_key), "Signature walked");
        assert!(has_key(frame_key), "Signature source walked without a directory");
        assert!(has_key(impl_key), "ImplBucket walked");
        assert!(has_key(body_key), "BodyCheck walked");
        assert!(has_key(exp_key), "Expansion walked");
        assert!(!has_key(lint_key), "Lint record is NOT part of WorkspaceBase semantic closure");

        let root = CasKey(encoded.root.0);
        let index = lent.index_beside(root, &[CasKey(frame_key.0)]).expect("index head shards");
        let mut indexed = OwnVec::new_in(alloc);
        walk_workspace_base(&lent, encoded.root, shared, &mut indexed).expect("walk indexed workspace base");
        assert!(indexed.iter().any(|w| w.key == index.0));
        assert_eq!(indexed.iter().filter(|w| w.key == frame_key.0).count(), 1);
    }

    #[test]
    fn walk_test_receipts_bundles_bzts_bzth_bzps_and_only_canonical_bztr_v2_passes_never_fails() {
        let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/tr-walk"))).expect("home");
        let alloc = blaze_own::testing::heap().alloc();
        let settings = Settings { trusted_writer: true, ..Settings::default() };
        let lent = home.open_store(&settings, Facts { boot: Some(1), nonce: 13 }, alloc).expect("store");

        let checkout_hash = ContentId([0x10; 32]);
        let suite_id = ContentId([0x20; 32]);
        let suite_cert = [0x30; 32];

        let t_pass = TestId([1; 32]);
        let t_fail = TestId([2; 32]);
        let t_not_kept = TestId([3; 32]);
        let t_flaky = TestId([4; 32]);

        let addr_pass = Address([0xa1; 32]);
        let addr_fail = Address([0xa2; 32]);
        let addr_flaky = Address([0xa4; 32]);

        let fn_ask = Ask::Fn(FnName([0xb1; 32]));
        let read_ask = Ask::Read(ReadName([0xb2; 32]));

        let head_rows = [
            HeadRow { test: t_pass, last: Last::Passed { address: addr_pass }, micros: 42, asks: &[fn_ask, read_ask] },
            HeadRow { test: t_fail, last: Last::Failed, micros: 99, asks: &[fn_ask] },
            HeadRow { test: t_not_kept, last: Last::NotKept(NotKept::Clock), micros: 15, asks: &[] },
            HeadRow { test: t_flaky, last: Last::Passed { address: addr_flaky }, micros: 55, asks: &[fn_ask] },
        ];
        let head_bytes = test_head::encode(&head_rows, &[(ReadName([0xb2; 32]), ReadDigest([0xc2; 32]))], alloc)
            .expect("encode BZTH");
        let postings_bytes = test_postings::encode(&[(fn_ask, t_pass), (read_ask, t_pass), (fn_ask, t_flaky)], alloc)
            .expect("encode BZPS");

        let pass_bytes = Verdict::Pass(Passed::KEPT).encode(alloc).expect("encode BZTR pass");
        assert_eq!(pass_bytes.len(), PASS_LEN);
        let fail_bytes = Verdict::Fail(Failed {
            run: CheckoutKey([0x77; 32]),
            micros: 123,
            ended: Ended::Panicked { message: "LOCAL-SECRET-PANIC", at: None },
            output: Captured::NONE,
        })
        .encode(alloc)
        .expect("encode BZTR v2 fail");

        let head_key = CasKey(ContentId::of("test receipt unit BZTH", head_bytes.as_slice()));
        let postings_key = CasKey(ContentId::of("test receipt unit BZPS", postings_bytes.as_slice()));
        let state_bytes = make_bzts_v4(suite_cert, head_key, postings_key, alloc);
        let state_key = CasKey(ContentId::of("test receipt unit BZTS", state_bytes.as_slice()));

        let pass_key_1 = result_slot_key(addr_pass, Slot::Pass);
        let pass_key_flaky = result_slot_key(addr_flaky, Slot::Pass);
        let fail_key_flaky = result_slot_key(addr_flaky, Slot::Failure);
        let fail_key_fail = result_slot_key(addr_fail, Slot::Failure);

        {
            let mut place = PlainPlace::new(&lent, true);
            place.put_record(DriveKey(head_key.0), true, TestIndex::TAG, head_bytes.as_slice()).expect("put BZTH");
            place.put_record(DriveKey(postings_key.0), true, TestPostings::TAG, postings_bytes.as_slice()).expect("put BZPS");
            place.put_record(DriveKey(state_key.0), true, TestIndex::TAG, state_bytes.as_slice()).expect("put BZTS");
            place.put_record(DriveKey(pass_key_1.0), true, TestRun::TAG, pass_bytes.as_slice()).expect("put pass 1");
            place.put_record(DriveKey(pass_key_flaky.0), true, TestRun::TAG, pass_bytes.as_slice()).expect("put pass flaky");
            // Store local Slot::Failure records (even if tagged PUBLIC accidentally, walk MUST NEVER include them!).
            place.put_record(DriveKey(fail_key_flaky.0), true, TestRun::TAG, fail_bytes.as_slice()).expect("put fail flaky");
            place.put_record(DriveKey(fail_key_fail.0), true, TestRun::TAG, fail_bytes.as_slice()).expect("put fail");
            let ptr_key = suite_head_ptr_key(CheckoutHash(checkout_hash), suite_id);
            lent.point(TestIndex::TAG, &ptr_key, &state_key).expect("point head");
            place.commit().expect("commit");
        }

        let mut walked: OwnVec<Walked<'_>, super::StoreAlloc> = OwnVec::new_in(alloc);
        let summary = walk_test_receipts(&lent, checkout_hash, suite_id, suite_cert, &mut walked)
            .expect("walk test receipts");
        assert_eq!(summary.suite_state, state_key);
        assert_eq!(summary.head, head_key);
        assert_eq!(summary.postings, postings_key);
        assert_eq!(summary.passes, 2);
        assert_eq!(summary.skipped_non_pass, 2, "Failed and NotKept rows skipped");
        assert_eq!(walked.len(), 5, "BZTS + BZTH + BZPS + 2 canonical 16-byte BZTR v2 passes");

        for w in walked.iter() {
            assert_ne!(w.key, fail_key_flaky.0, "Slot::Failure for flaky test MUST NEVER be published");
            assert_ne!(w.key, fail_key_fail.0, "Slot::Failure for failed test MUST NEVER be published");
            assert!(!w.bytes.windows(b"LOCAL-SECRET-PANIC".len()).any(|win| win == b"LOCAL-SECRET-PANIC"));
            if w.tag == TestRun::TAG {
                assert_eq!(w.bytes.len(), PASS_LEN);
                assert_eq!(test_result::open(w.bytes), Ok(Verdict::Pass(Passed::KEPT)));
            }
        }

        // CONTROL (rule 23): mismatched suite_cert is refused by name.
        let mut bad_out: OwnVec<Walked<'_>, super::StoreAlloc> = OwnVec::new_in(alloc);
        match bstd::test::expect_err(walk_test_receipts(&lent, checkout_hash, suite_id, [0x99; 32], &mut bad_out)) {
            PublishedError::TestReceipt { .. } => {}
            other => panic!("expected TestReceipt error, got {other:?}"),
        }
        assert!(bad_out.is_empty());
    }

    #[test]
    fn walk_toolchain_walks_std_bstd_typed_air_blzlir_and_opt_public_records() {
        let io = Io::simulated(SimWorld::new(79, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/tc-walk"))).expect("home");
        let alloc = blaze_own::testing::heap().alloc();
        let settings = Settings { trusted_writer: true, ..Settings::default() };
        let lent = home.open_store(&settings, Facts { boot: Some(1), nonce: 19 }, alloc).expect("store");
        let tc = ToolchainId([0x44; 32]);

        let typed_key = CasKey(ContentId([0x01; 32]));
        let air_key = CasKey(ContentId([0x02; 32]));
        let lir_key = CasKey(ContentId([0x03; 32]));
        let opt_key = CasKey(ContentId([0x04; 32]));
        let local_key = CasKey(ContentId([0x05; 32]));
        let ptr_key = CasKey(ContentId([0x06; 32]));

        let mut typed_bytes = blaze_typeck::checked_record::CHECKED_RECORD_MAGIC.to_vec();
        typed_bytes.extend_from_slice(b"std-typed-payload");
        let air_bytes = crate::engine_body_record::test_air_body(42, alloc);
        let mut lir_bytes = blaze_ladder::run::make_one::export_lto::BUILT_LIR_CACHE_MAGIC.to_vec();
        lir_bytes.extend_from_slice(b"std-bstd-lir-payload");

        let mut opt_rec = blaze_tier::record::Emitted::new_in(alloc);
        with alloc = alloc { opt_rec.code.extend_from_slice(&[0xc0, 0x03, 0x5f, 0xd6]); } // ret
        let mut opt_buf: OwnVec<u8, _> = OwnVec::new_in(alloc);
        blaze_tier::record::encode(&blaze_tier::record::seal(opt_rec).expect("seal opt code record"), &mut opt_buf);

        lent.put(&typed_key, Namespace::PUBLIC, ReservedTag::Drive.tag(), &typed_bytes).expect("put typed");
        lent.put(&air_key, Namespace::PUBLIC, ReservedTag::Drive.tag(), &air_bytes).expect("put air");
        lent.put(&lir_key, Namespace::PUBLIC, ReservedTag::Code.tag(), &lir_bytes).expect("put blzlir");
        lent.put(&opt_key, Namespace::PUBLIC, ReservedTag::Code.tag(), opt_buf.as_slice()).expect("put opt");
        lent.put(&local_key, Namespace::LOCAL, ReservedTag::Drive.tag(), &typed_bytes).expect("put local");
        lent.point(ReservedTag::Code.tag(), &ptr_key, &opt_key).expect("point to opt");

        let root_name = super::RootName::toolchain(tc);
        // Include a duplicate key across indexes and a PointerTag key to verify dedup + pointer resolution.
        let idx1 = lent
            .index(&[typed_key, air_key, lir_key, opt_key, local_key])
            .expect("index toolchain records");
        let idx2 = lent
            .index(&[opt_key, ptr_key])
            .expect("index duplicate + pointer toolchain records");
        lent.root_through(root_name.as_str(), &[idx1, idx2], super::TOOLCHAIN_LIFE_NS)
            .expect("root toolchain");
        let _ = crate::store::plain_place::after_answer(&cx, &lent, 0).expect("commit");

        let mut walked: std::vec::Vec<super::Walked<'_>, super::StoreAlloc> = std::vec::Vec::new_in(alloc);
        super::walk_toolchain(&lent, tc, &mut walked).expect("walk_toolchain");
        let counts = super::summarize_toolchain_records(&walked);
        assert_eq!(counts.typed, 1, "std/bstd Typed PUBLIC record");
        assert_eq!(counts.body_ir, 1, "std/bstd BZAIR01 PUBLIC record");
        assert_eq!(counts.lir, 1, "std/bstd BLZLIR02 PUBLIC record");
        assert_eq!(counts.opt_code, 1, "std/bstd opt CodeRecord PUBLIC record (deduped across direct + pointer)");
        assert!(counts.has_std_bstd_artifacts());
        // LOCAL record is walked with Namespace::LOCAL so lay_out_bound filters it out and counts excludes it.
        assert_eq!(walked.iter().filter(|w| w.namespace == Namespace::LOCAL).count(), 1);
    }
}
