//! Driver: `blaze cache push | pull | status | keys`, and the doctor's rows for the cache. Each
//! command reads the settings once ([`Settings::read`]); with no cache configured, or the cache
//! disabled, no bucket is made and nothing is contacted (the tests count it).
//!
//! - `blaze cache status`: what can leave this machine, said plainly; which namespaces the store
//!   reads and writes (from its settings, `<root>/store.json`, alone); which settings are set
//!   and where from (never a value of a secret). Contacts nothing.
//! - `blaze cache pull <toolchain> <target> <cfg> [<namespace>]`: the bundle of that toolchain,
//!   target and cfg set (std, blaze-std) into the plain store, ahead of a first build. Each
//!   segment is checked once, by the store as it adopts it.
//! - `blaze cache push '<json>'`: the plain store's segments of a namespace, with their
//!   statements, index and root (and a bundle naming them all, when asked). Only on a trusted
//!   writer (`trusted_writer` in the store's settings), and only a namespace its store writes
//!   other than local: elsewhere the store holds nothing but local, by construction. The JSON is
//!   `{"toolchain": "<name>", "namespace": "public", "tier": "top", "bundle": {"target":
//!   "<triple>", "cfg": "<name>"}}`; `namespace` defaults to `public`, `tier` to `top`, and
//!   `bundle` is optional. Every setting it lacks is named at once, before anything is sent.
//! - `blaze cache keys public`: the public keys of the signing seed and the anchor seed that are
//!   set. `blaze cache keys sign '<json>'`: a key list signed by the anchor seed
//!   (`BLAZE_CACHE_ANCHOR_SEED`, read from the environment only), written to `out`. The JSON is
//!   `{"namespace": "public", "serial": N, "issued": unix_s, "keys": [{"key": "<64 hex>",
//!   "roles": ["build", "root"], "from": unix_s, "until": unix_s}], "out": "<relative path>"}`.
//!
//! Everything is made in the caller's allocator (`alloc`; the store in its own, `store`), the
//! environment is the caller's [`Env`] and the time its `now_s`. `std` is named by path for
//! what forces it: `std::path::Path` (a root, a file named), the key list's atomic rename
//! and its `std::io::Error`, blaze-cas's settings (a `std` string error) and its segment ids (a
//! `std` vector), and, in [`main`] alone (the binary's edge), the monotonic clock
//! `std::time::Instant` the HTTP driver's deadlines read.

use core::fmt;
use std::path::Path;

use blaze_cas::plain::{Driven, Namespace, Settings as StoreSettings};
use blaze_data::{Cursor, FromValue, ShapeError};
use blaze_keyed::store::StoreError;
use blaze_own::{Alloc, BTreeMap, Box, DropWith, LinearGuard, OsStr, String, Vec, cap, format_in, format_into};

use crate::settings::{FILE_MOST, FileWhy, Place, Unread, as_path, joined, read_form_list, read_json, read_whole, reject_symlinks};
use crate::{
    Bounded,
    bucket::{Bucket, Failure, drive::drive},
    bundle::BundleId,
    name::{self, BadName, Toolchain},
    pull::Remote,
    push::{BundleOut, Plan, Push},
    segment::{SegmentId, SegmentRef},
    settings::{Env, Leaves, Settings, SettingsError},
    trust::{BadSeed, KEY_LIST_MOST, KEYS_MOST, KeyEntry, KeyList, Ledger, PublicKey, Roles, Signer, Trusted, Why, tier_named},
};

/// The words this module answers after `blaze cache`.
pub const WORDS: [&str; 4] = ["push", "pull", "status", "keys"];

/// The usage, for the CLI's.
pub const USAGE: &str = "blaze cache status | blaze cache pull <toolchain> <target> <cfg> [<namespace>] | blaze cache push '{\"toolchain\": ..., \"namespace\": \"public\", \"tier\": \"top\", \"bundle\": {\"target\": ..., \"cfg\": ...}}' | blaze cache keys public | blaze cache keys sign '<json>'";

/// Makes the bucket a command talks to: the HTTP driver, or a test's fake. The bucket answers
/// in `'a`, the command's allocator, and may borrow what the maker borrows (`'k`: the binary's
/// clock). The maker is lent for `'m`, apart from `'k`: tied to one lifetime, a maker whose
/// type has drop glue over `'k` (a test's `impl FnMut + 'k`) would be borrowed until its own
/// drop, which is refused.
pub type Connect<'m, 'k, 'a> = &'m mut dyn FnMut(&Settings<'a>) -> Result<Box<dyn Bucket<'a> + 'k, Alloc<'a>>, Failure<'a>>;

/// Why a command did not do what it was asked: each names the setting, the file or the
/// namespace, never a secret's value.
#[derive(Debug)]
pub enum CmdError<'a> {
    /// The words are none of the commands.
    Usage,
    Settings(SettingsError<'a>),
    /// The store's settings (`<root>/store.json`) were not read, in blaze-cas's words.
    StoreSettings(std::string::String),
    Store(StoreError),
    /// The cache contacts nothing: what `status` says of it.
    ContactsNothing { status: String<Alloc<'a>> },
    Name(BadName),
    Failure(Failure<'a>),
    /// The namespace is set with no anchor key.
    NoAnchor { namespace: String<Alloc<'a>> },
    /// The namespace is not one the store reads (those it does).
    NotRead { namespace: String<Alloc<'a>>, reads: blaze_own::FixedVec<Namespace, 3> },
    PushInput(Unread<'a>),
    SignInput(Unread<'a>),
    /// The tier given is neither `top` nor `fast`.
    Tier { text: String<Alloc<'a>> },
    /// The store is no trusted writer: it holds `here` segments, all of namespace local.
    NotTrustedWriter { namespace: String<Alloc<'a>>, here: usize, at: Place<'a> },
    /// The namespace is not one the store writes (those it does, set at `at`).
    NotWritten { namespace: String<Alloc<'a>>, writes: blaze_own::FixedVec<Namespace, 3>, at: Place<'a> },
    /// The key list could not be read.
    KeyListRead { path: String<Alloc<'a>>, why: FileWhy },
    /// A segment the store's generation names and does not hold.
    SegmentNotFound { id: u64 },
    /// A segment the store does not map, so its bytes cannot be pushed.
    SegmentNotMapped { id: u64, digest: [u8; 32] },
    /// The store holds no segment of the namespace (`other` of other namespaces).
    NothingToPush { namespace: String<Alloc<'a>>, other: usize },
    /// A variable is set to bytes that are not UTF-8.
    NotUtf8 { var: &'static str },
    Seed(BadSeed),
    /// A key that is not 64 hex digits.
    NotAKey { text: String<Alloc<'a>> },
    /// A role that is neither `build` nor `root`.
    NotARole { key: PublicKey, role: String<Alloc<'a>> },
    FromAfterUntil { key: PublicKey, from: u64, until: u64 },
    /// The key list is not one a decoder takes.
    KeyList { namespace: String<Alloc<'a>>, why: Why },
    /// The signed key list could not be written.
    Write { path: String<Alloc<'a>>, why: std::io::Error },
}

impl<'a> From<SettingsError<'a>> for CmdError<'a> {
    fn from(it: SettingsError<'a>) -> CmdError<'a> {
        CmdError::Settings(it)
    }
}

impl From<StoreError> for CmdError<'_> {
    fn from(it: StoreError) -> Self {
        CmdError::Store(it)
    }
}

impl From<BadName> for CmdError<'_> {
    fn from(it: BadName) -> Self {
        CmdError::Name(it)
    }
}

impl<'a> From<Failure<'a>> for CmdError<'a> {
    fn from(it: Failure<'a>) -> CmdError<'a> {
        CmdError::Failure(it)
    }
}

impl fmt::Display for CmdError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CmdError::Usage => f.write_str(USAGE),
            CmdError::Settings(it) => write!(f, "{it}"),
            CmdError::StoreSettings(it) => f.write_str(it),
            CmdError::Store(it) => write!(f, "{it}"),
            CmdError::ContactsNothing { status } => write!(f, "{status}nothing was contacted"),
            CmdError::Name(it) => write!(f, "{it}"),
            CmdError::Failure(it) => write!(f, "{it}"),
            CmdError::NoAnchor { namespace } => write!(f, "namespace {namespace}: no anchor key is set, so nothing of it can be trusted"),
            CmdError::NotRead { namespace, reads } => write!(
                f,
                "namespace {namespace} is not one this store reads ({}); nothing was contacted. An organisation's namespace is read once `org` names it in the store's settings",
                Spaces(reads)
            ),
            CmdError::PushInput(it) => write!(f, "blaze cache push: {it}: {USAGE}"),
            CmdError::SignInput(it) => write!(f, "blaze cache keys sign: {it}: {USAGE}"),
            CmdError::Tier { text } => write!(f, "tier {:?}: {}", text.as_str(), crate::trust::NotATier),
            CmdError::NotTrustedWriter { namespace, here, at } => write!(
                f,
                "the store holds no segment of namespace {namespace} ({here} segment(s) stay here); nothing pushed. `trusted_writer` is off in {at}: this machine writes namespace local alone, which never leaves it"
            ),
            CmdError::NotWritten { namespace, writes, at } => write!(f, "namespace {namespace} is not one this store writes ({}, set in {at}); nothing pushed", Spaces(writes)),
            CmdError::KeyListRead { path, why } => write!(f, "{path}: {why}"),
            CmdError::SegmentNotFound { id } => write!(f, "segment {id}: named by the store's generation and not found in it"),
            CmdError::SegmentNotMapped { id, digest } => write!(f, "segment {id} ({}): not mapped by this store, so its bytes cannot be pushed", blaze_hex::Hex(digest)),
            CmdError::NothingToPush { namespace, other } => write!(f, "the store holds no segment of namespace {namespace} ({other} of other namespaces stay here); nothing pushed"),
            CmdError::NotUtf8 { var } => write!(f, "{var} is not UTF-8"),
            CmdError::Seed(it) => write!(f, "{it}"),
            CmdError::NotAKey { text } => write!(f, "key {:?}: not 64 hex digits (an Ed25519 public key)", text.as_str()),
            CmdError::NotARole { key, role } => write!(f, "key {key}: role {:?} is not `build` or `root`", role.as_str()),
            CmdError::FromAfterUntil { key, from, until } => write!(f, "key {key}: valid from {from} after until {until}"),
            CmdError::KeyList { namespace, why } => write!(f, "the key list of namespace {namespace}: {why}"),
            CmdError::Write { path, why } => write!(f, "{path}: {why}"),
        }
    }
}

impl core::error::Error for CmdError<'_> {}

/// `blaze cache <words>` over HTTPS: the binary's entry. Everything is made on `heap`, the
/// grant `main` passes down; the HTTP client's side of it crosses to the driver's thread. The
/// monotonic clock is read here (the one ambient read), the signing time is `now_s` moved on
/// by it.
#[cfg(feature = "bucket")]
pub fn main<'a>(root: &'a Path, env: Env<'_>, words: &[&str], now_s: u64, heap: &'static blaze_own::Heap) -> Result<String<Alloc<'a>>, CmdError<'a>> {
    use crate::http::{Clock, HttpBucket};
    let start = std::time::Instant::now();
    let since_start = || start.elapsed();
    let unix_s = || now_s.saturating_add(start.elapsed().as_secs());
    let clock = Clock { since_start: &since_start, unix_s: &unix_s };
    let (alloc, shared) = (heap.alloc(), heap.shared());
    let connect: Connect<'_, '_, 'a> = &mut |settings: &Settings<'a>| {
        let bucket = HttpBucket::new(settings, env, clock, shared, alloc)?;
        let bucket: Box<dyn Bucket<'a> + '_, Alloc<'a>> = Box::new_in(bucket, alloc);
        Ok(bucket)
    };
    run(root, env, words, now_s, connect, alloc, alloc)
}

/// `blaze cache <words>`, the bucket made by `connect` (called only when the cache contacts
/// a bucket and the command needs one), everything made in `alloc` but the store, opened in
/// `store`.
pub fn run<'a>(root: &'a Path, env: Env<'_>, words: &[&str], now_s: u64, connect: Connect<'_, '_, 'a>, alloc: Alloc<'a>, store: Alloc<'_>) -> Result<String<Alloc<'a>>, CmdError<'a>> {
    match words {
        ["status"] => {
            let settings = Settings::read(root, env, alloc)?;
            let store_settings = read_store_settings(root, alloc)?;
            let mut out = store_status(&store_settings, alloc);
            out.push_str(&status(&settings, alloc));
            Ok(out)
        }
        ["pull", toolchain, target, cfg] => pull(root, env, toolchain, target, cfg, "public", connect, alloc, store),
        ["pull", toolchain, target, cfg, namespace] => pull(root, env, toolchain, target, cfg, namespace, connect, alloc, store),
        ["push", json] => push(root, env, json, now_s, connect, alloc, store),
        ["keys", "public"] => keys_public(root, env, alloc),
        ["keys", "sign", json] => keys_sign(env, json, alloc),
        _ => Err(CmdError::Usage),
    }
}

/// A namespace as `status` says it.
struct Space(Namespace);

impl fmt::Display for Space {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 == Namespace::LOCAL {
            return f.write_str("local");
        }
        match name::space(self.0) {
            Ok(it) => write!(f, "{it}"),
            Err(_) => write!(f, "{:016x}", self.0.0),
        }
    }
}

/// Namespaces as `status` lists them.
struct Spaces<'s>(&'s [Namespace]);

// Store settings name at most local, one organisation and public.
fn namespace_list<'a>(names: &[Namespace]) -> Result<blaze_own::FixedVec<Namespace, 3>, Failure<'a>> {
    let mut list = blaze_own::FixedVec::new();
    list.try_extend(names.iter().copied()).map_err(|full| Failure::Allocation(blaze_own::AllocFailure::CapacityOverflow {
        what: "store namespaces", len: full.cap, additional: names.len().saturating_sub(full.cap),
    }))?;
    Ok(list)
}

impl fmt::Display for Spaces<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, it) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{}", Space(*it))?;
        }
        Ok(())
    }
}

/// A setting's value as `status` shows it, or that it is not set.
struct Said<'s, 'a>(&'s Option<String<Alloc<'a>>>);

impl fmt::Display for Said<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0.as_ref().map_or("not set", |it| it.as_str()))
    }
}

/// What `status` says of the store's namespaces, from its settings alone (`<root>/store.json`):
/// which it reads and which it writes, and, when no organisation is set and `trusted_writer` is
/// off, that nothing it writes leaves this machine. Contacts nothing. In `alloc`.
pub fn store_status<'o>(store: &StoreSettings, alloc: Alloc<'o>) -> String<Alloc<'o>> {
    // The two namespace lists are blaze-cas's (a `std` vector), in `alloc`.
    let (reads, writes) = (store.reads(alloc), store.writes(alloc));
    let mut out = format_in!(alloc, "the store reads namespaces {}; it writes {}\n", Spaces(&reads), Spaces(&writes));
    if let Some(org) = &store.org {
        format_into!(&mut out, "organisation {org:?}: namespace {}\n", Space(Namespace::named(org)));
    }
    if store.trusted_writer {
        out.push_str("trusted_writer is on: what this machine builds of public or organisation code is filed in those namespaces, and `blaze cache push` may send it\n");
    } else if store.org.is_none() {
        out.push_str("no organisation is set and trusted_writer is off: everything this machine writes is namespace local, and nothing of it leaves this machine\n");
    } else {
        out.push_str("trusted_writer is off: everything this machine writes is namespace local, and nothing of it leaves this machine; the organisation's namespace is only read\n");
    }
    out
}

/// What `status` says of the shared cache's settings, in `alloc`.
pub fn status<'o>(settings: &Settings<'_>, alloc: Alloc<'o>) -> String<Alloc<'o>> {
    let mut out = String::new_in(alloc);
    out.push_str(match settings.leaves() {
        Leaves::Nothing if !settings.enabled => "the cache is disabled: blaze contacts nothing, and nothing leaves this machine\n",
        Leaves::Nothing => "no cache is configured: blaze contacts nothing, and nothing leaves this machine\n",
        Leaves::Reads => "reads only: blaze asks the bucket for objects by name and digest (index, statements, segments); no source, record or name of this workspace's is sent, and nothing is written\n",
        Leaves::Pushes => "reads and pushes: `blaze cache push` sends this store's segments of the namespace it is given, with statements signed by this machine's key; nothing is pushed by a build\n",
    });
    if let Some(bucket) = settings.contacts() {
        format_into!(
            &mut out,
            "bucket: {} at {}; anonymous reads from {}; compare-and-swap {}\n",
            Said(&bucket.name),
            Said(&bucket.endpoint),
            Said(&bucket.public_url),
            if bucket.cas { "on" } else { "off" }
        );
    }
    for ns in settings.namespaces().iter() {
        format_into!(&mut out, "namespace {}: {} anchor(s)", ns.name(), ns.anchors().len());
        for key in ns.anchors().iter() {
            format_into!(&mut out, " {key}");
        }
        out.push('\n');
    }
    let set = |it: bool| if it { "set" } else { "not set" };
    format_into!(&mut out, "credentials {}; signing key {}", set(settings.credentials.is_some()), set(settings.signer.is_some()));
    if let Some(signer) = &settings.signer {
        format_into!(&mut out, " (public {})", signer.public());
    }
    out.push('\n');
    for (what, from) in settings.from().iter() {
        format_into!(&mut out, "{what}: from the {from}\n");
    }
    out
}

/// `what` is not configured: [`Failure::NotConfigured`] naming it.
fn not_configured<'a>(what: &str, alloc: Alloc<'a>) -> CmdError<'a> {
    CmdError::Failure(Failure::not_configured(String::from_str_in(what, alloc)))
}

fn trusted<'a>(settings: &Settings<'a>, toolchain: Toolchain, namespace: Namespace, alloc: Alloc<'a>) -> Result<Trusted<'a>, CmdError<'a>> {
    let Some(ns) = settings.namespace(namespace) else {
        let what = format_in!(alloc, "namespace {} with its anchors (remote.json `namespaces`, or BLAZE_CACHE_PUBLIC_ANCHORS)", Space(namespace));
        return Err(not_configured(&what, alloc));
    };
    if ns.anchors().is_empty() {
        return Err(CmdError::NoAnchor { namespace: String::from_str_in(ns.name(), alloc) });
    }
    let mut trusted = Trusted::new(toolchain, alloc);
    trusted.anchor(namespace, ns.anchors());
    Ok(trusted)
}

fn contacts_nothing<'a>(settings: &Settings<'_>, alloc: Alloc<'a>) -> CmdError<'a> {
    CmdError::ContactsNothing { status: status(settings, alloc) }
}

fn read_store_settings<'a>(root: &Path, alloc: Alloc<'a>) -> Result<StoreSettings, CmdError<'a>> {
    let file = joined(root, blaze_cas::plain::settings::FILE, alloc);
    let path = as_path(&file);
    match read_whole(path, FILE_MOST, alloc) {
        Ok(None) => Ok(StoreSettings::default()),
        Ok(Some(input)) => StoreSettings::parse(&input.bytes, alloc)
            .map_err(|why| CmdError::StoreSettings(std::format!("{}: {why}", path.display()))),
        Err(why) => Err(CmdError::StoreSettings(std::format!("{}: {why}", path.display()))),
    }
}

// Driven::open creates root/plain before opening the native filesystem driver.
fn check_store_dir(root: &Path, alloc: Alloc<'_>) -> Result<(), StoreError> {
    let dir = joined(root, "plain", alloc);
    reject_symlinks(as_path(&dir)).map_err(|why| StoreError::Io {
        doing: "checking",
        file: blaze_keyed::store::StoreFile::Directory,
        error: std::format!("{}: {why}", as_path(&dir).display()),
    })
}

fn pull<'a>(root: &'a Path, env: Env<'_>, toolchain: &str, target: &str, cfg: &str, namespace: &str, connect: Connect<'_, '_, 'a>, alloc: Alloc<'a>, store: Alloc<'_>) -> Result<String<Alloc<'a>>, CmdError<'a>> {
    let settings = Settings::read(root, env, alloc)?;
    if settings.contacts().is_none() {
        return Err(contacts_nothing(&settings, alloc));
    }
    let id = BundleId::new(toolchain, target, cfg)?;
    let ns = name::namespace_named(namespace)?;
    let trusted = trusted(&settings, id.toolchain.clone(), ns, alloc)?;
    let store_settings = read_store_settings(root, alloc)?;
    let reads = store_settings.reads(alloc);
    if !reads.contains(&ns) {
        return Err(CmdError::NotRead { namespace: String::from_str_in(namespace, alloc), reads: namespace_list(&reads)? });
    }
    check_store_dir(root, alloc)?;
    let mut driven = Driven::open(root, &store_settings, store)?;
    driven.map_all_for_maintenance()?;
    let mut have = BTreeMap::new_in(alloc);
    for segment in driven.core().mapped_segments(ns) {
        let id = SegmentId(segment.digest);
        let at = SegmentRef::new(id, segment.len, segment.index_at, segment.count)
            .map_err(|why| StoreError::Wire { what: "a mapped segment's reference", why })?;
        have.insert(id, at);
    }
    let mut bucket = connect(&settings)?;
    let ledger = Ledger::new(alloc);
    let mut remote = Remote::new(&mut *bucket, &settings.root, trusted, &ledger, alloc);
    let (bundle, segments) = remote.bundle_missing(ns, &id, &have)?;
    // The trust as it stands after the manifest (the key list taken once); the store checks
    // each segment's statement under the verifier of this namespace, and its bytes, once each.
    let trusted = remote.trusted().clone();
    let verifier = trusted.verifier(ns, &ledger);
    let ids = driven.pull(&mut remote, &verifier, ns, &segments)?;
    let counts = remote.report.counts;
    Ok(format_in!(
        alloc,
        "pulled bundle {}/{}/{}: {} segment(s) adopted, {} requests, {} bytes received\n",
        bundle.id.toolchain.as_str(),
        bundle.id.target.as_str(),
        bundle.id.cfg.as_str(),
        ids.len(),
        counts.requests,
        counts.received
    ))
}

/// `namespace` is `public` and `tier` `top` when absent; unknown fields refused.
struct PushInput<'a> {
    toolchain: String<Alloc<'a>>,
    namespace: String<Alloc<'a>>,
    /// `top` or `fast` ([`tier_named`]).
    tier: String<Alloc<'a>>,
    bundle: Option<BundleInput<'a>>,
}

impl<'a> FromValue<Alloc<'a>> for PushInput<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<PushInput<'a>, ShapeError<Alloc<'a>>> {
        let alloc = *c.alloc();
        c.fields(|f| {
            Ok(PushInput {
                toolchain: f.take("toolchain")?,
                namespace: f.take_opt("namespace")?.unwrap_or_else(|| String::from_str_in("public", alloc)),
                tier: f.take_opt("tier")?.unwrap_or_else(|| String::from_str_in("top", alloc)),
                bundle: f.take_opt("bundle")?,
            })
        })
    }
}

struct BundleInput<'a> {
    target: String<Alloc<'a>>,
    cfg: String<Alloc<'a>>,
}

impl<'a> FromValue<Alloc<'a>> for BundleInput<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<BundleInput<'a>, ShapeError<Alloc<'a>>> {
        c.fields(|f| Ok(BundleInput { target: f.take("target")?, cfg: f.take("cfg")? }))
    }
}

/// What a push needs that may be missing, each by its setting.
const PUSH_NEEDS: [&str; 5] = [
    "bucket.endpoint (BLAZE_CACHE_ENDPOINT)",
    "bucket.name (BLAZE_CACHE_BUCKET)",
    "the access key (BLAZE_CACHE_ACCESS_KEY_ID and BLAZE_CACHE_SECRET_ACCESS_KEY)",
    "the signing seed (BLAZE_CACHE_SIGNING_SEED)",
    "the signed key list (BLAZE_CACHE_KEY_LIST)",
];

fn push<'a>(root: &'a Path, env: Env<'_>, json: &str, now_s: u64, connect: Connect<'_, '_, 'a>, alloc: Alloc<'a>, store: Alloc<'_>) -> Result<String<Alloc<'a>>, CmdError<'a>> {
    let input: PushInput<'a> = read_json(json.as_bytes(), alloc).map_err(CmdError::PushInput)?;
    let settings = Settings::read(root, env, alloc)?;
    let Some(bucket_settings) = settings.contacts() else {
        return Err(contacts_nothing(&settings, alloc));
    };
    let (Some(_), Some(_), Some(_), Some(signer), Some(key_list_path)) = (&bucket_settings.endpoint, &bucket_settings.name, &settings.credentials, &settings.signer, &settings.key_list) else {
        let absent = [
            bucket_settings.endpoint.is_none(),
            bucket_settings.name.is_none(),
            settings.credentials.is_none(),
            settings.signer.is_none(),
            settings.key_list.is_none(),
        ];
        let mut missing = blaze_own::FixedVec::new();
        for (absent, what) in absent.into_iter().zip(PUSH_NEEDS) {
            if absent {
                missing.push(String::from_str_in(what, alloc)).map_err(|full| Failure::Allocation(blaze_own::AllocFailure::CapacityOverflow {
                    what: "missing push settings", len: full.cap, additional: 1,
                }))?;
            }
        }
        return Err(CmdError::Failure(Failure::NotConfigured { missing }));
    };
    let tier = tier_named(&input.tier).map_err(|crate::trust::NotATier| CmdError::Tier { text: input.tier.clone() })?;
    let toolchain = Toolchain::new(&input.toolchain)?;
    let ns = name::namespace_named(&input.namespace)?;
    let store_settings = read_store_settings(root, alloc)?;
    let store_file = Place { dir: root, file: blaze_cas::plain::settings::FILE };
    check_store_dir(root, alloc)?;
    let mut driven = Driven::open(root, &store_settings, store)?;
    if !store_settings.trusted_writer {
        // By construction: a machine that is not a trusted writer files everything in
        // namespace local, so its store holds nothing of a namespace that can be pushed.
        return Err(CmdError::NotTrustedWriter { namespace: input.namespace, here: driven.core().segments().len(), at: store_file });
    }
    let writes = store_settings.writes(alloc);
    if ns == Namespace::LOCAL || !writes.contains(&ns) {
        return Err(CmdError::NotWritten { namespace: input.namespace, writes: namespace_list(&writes)?, at: store_file });
    }
    let trusted = trusted(&settings, toolchain, ns, alloc)?;
    let key_list = match read_whole(Path::new(key_list_path.as_str()), KEY_LIST_MOST, alloc) {
        Ok(Some(it)) => it.bytes,
        Ok(None) => return Err(CmdError::KeyListRead { path: key_list_path.clone(), why: FileWhy::Io(std::io::ErrorKind::NotFound.into()) }),
        Err(why) => return Err(CmdError::KeyListRead { path: key_list_path.clone(), why }),
    };

    // The store opens lazily (a segment mapped at its first probe): a push reads every
    // segment's bytes, so every one is mapped first.
    driven.map_all_for_maintenance()?;
    // blaze-cas takes the ids to mark published as a `std` vector, in the store's allocator.
    let mut ids = std::vec::Vec::new_in(store);
    let (report, counts, other) = {
        let core = driven.core();
        let mut other = 0usize;
        let mut segments = LinearGuard::new(cap::Vec::<&[u8]>::new(), |v| v.drop_with(alloc));
        let mut digests = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        for (id, _) in core.segments() {
            let Some((seg, bytes)) = core.segment(id) else {
                return Err(CmdError::SegmentNotFound { id });
            };
            if seg.namespace != ns {
                other += 1;
                continue;
            }
            let Some(bytes) = bytes else {
                return Err(CmdError::SegmentNotMapped { id, digest: seg.digest.0 });
            };
            ids.push(id);
            with alloc = alloc {
                digests.try_push(SegmentId(seg.digest)).map_err(|err| Failure::Allocation(err.why))?;
                segments.try_push(bytes).map_err(|err| Failure::Allocation(err.why))?;
            }
        }
        if segments.is_empty() {
            return Err(CmdError::NothingToPush { namespace: input.namespace, other });
        }
        let bundle = match &input.bundle {
            None => None,
            Some(it) => Some(BundleOut { id: BundleId::new(&input.toolchain, &it.target, &it.cfg)?, segments: digests.as_slice() }),
        };
        let ledger = Ledger::new(alloc);
        let plan = Plan {
            namespace: ns,
            root_name: &settings.root,
            tier,
            signer,
            key_list: &key_list,
            trusted,
            segments: segments.as_slice(),
            bundles: bundle.as_slice(),
            rebuilt: &[],
            sample_per_1024: settings.sample_per_1024,
            cas: bucket_settings.cas,
            now_s,
            ledger: &ledger,
            alloc,
        };
        let mut machine = Push::new(plan)?;
        let mut bucket = connect(&settings)?;
        let report = drive(&mut machine, &mut *bucket, &mut |()| Ok(()), alloc)?;
        (report, bucket.counts(), other)
    };
    driven.publish(ids)?;
    Ok(format_in!(
        alloc,
        "pushed {} records in {} segment(s) to {} ({} put, {} already there, {} bytes); {} shard(s), {} merge(s), root generation {} after {} attempt(s), {} key(s) sampled against the bucket; {} requests, {} bytes sent; {other} segment(s) of other namespaces stay here\n",
        report.records,
        report.segments_put + report.segments_present,
        input.namespace,
        report.segments_put,
        report.segments_present,
        report.bytes_put,
        report.shards_put,
        report.merges,
        report.generation,
        report.tries,
        report.sampled,
        counts.requests,
        counts.sent
    ))
}

/// The anchor seed, if `BLAZE_CACHE_ANCHOR_SEED` is set and not empty.
fn anchor_seed<'a>(env: Env<'_>) -> Result<Option<Signer>, CmdError<'a>> {
    const VAR: &str = "BLAZE_CACHE_ANCHOR_SEED";
    match env.get_str(OsStr::from_text(VAR)) {
        Err(_) => Err(CmdError::NotUtf8 { var: VAR }),
        Ok(None | Some("")) => Ok(None),
        Ok(Some(text)) => Signer::from_hex("the anchor seed (BLAZE_CACHE_ANCHOR_SEED)", text).map(Some).map_err(CmdError::Seed),
    }
}

fn keys_public<'a>(root: &'a Path, env: Env<'_>, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, CmdError<'a>> {
    let settings = Settings::read(root, env, alloc)?;
    let anchor = anchor_seed(env)?;
    if settings.signer.is_none() && anchor.is_none() {
        return Err(not_configured("the signing seed (BLAZE_CACHE_SIGNING_SEED) or the anchor seed (BLAZE_CACHE_ANCHOR_SEED)", alloc));
    }
    let mut out = String::new_in(alloc);
    if let Some(signer) = &settings.signer {
        format_into!(&mut out, "signing key (a builder's, for the key list): {}\n", signer.public());
    }
    if let Some(anchor) = &anchor {
        format_into!(&mut out, "anchor key (for remote.json `anchors` or BLAZE_CACHE_PUBLIC_ANCHORS): {}\n", anchor.public());
    }
    Ok(out)
}

/// Every field required; unknown fields refused.
struct SignInput<'a> {
    namespace: String<Alloc<'a>>,
    serial: u64,
    issued: u64,
    keys: cap::Vec<KeyInput<'a>>,
    /// The path to write the list to.
    out: String<Alloc<'a>>,
}

impl<'a> FromValue<Alloc<'a>> for SignInput<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<SignInput<'a>, ShapeError<Alloc<'a>>> {
        let mut keys = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(*c.alloc()));
        let (namespace, serial, issued, out) = c.fields(|f| {
            let namespace = f.take("namespace")?;
            let serial = f.take("serial")?;
            let issued = f.take("issued")?;
            read_form_list(&f.cursor("keys")?, &mut keys)?;
            Ok::<_, ShapeError<Alloc<'a>>>((namespace, serial, issued, f.take("out")?))
        })?;
        Ok(SignInput { namespace, serial, issued, keys: LinearGuard::dismiss(keys), out })
    }
}

/// `revoked` false when absent; unknown fields refused.
struct KeyInput<'a> {
    key: String<Alloc<'a>>,
    roles: cap::Vec<String<Alloc<'a>>>,
    from: u64,
    until: u64,
    revoked: bool,
}

impl Drop for KeyInput<'_> {
    fn drop(&mut self) {
        // The key and list were decoded by the same cursor.
        blaze_own::replace_linear(&mut self.roles, cap::Vec::new()).drop_with(*self.key.allocator());
    }
}

impl<'a> FromValue<Alloc<'a>> for KeyInput<'a> {
    fn from_value(c: &Cursor<'_, '_, Alloc<'a>>) -> Result<KeyInput<'a>, ShapeError<Alloc<'a>>> {
        c.fields(|f| {
            let key = f.take("key")?;
            let mut roles = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(*c.alloc()));
            read_form_list(&f.cursor("roles")?, &mut roles)?;
            Ok(KeyInput {
                key,
                from: f.take("from")?,
                until: f.take("until")?,
                revoked: f.take_opt("revoked")?.unwrap_or(false),
                roles: LinearGuard::dismiss(roles),
            })
        })
    }
}

const STAGING_ATTEMPTS: usize = 64;

/// Publish a complete, synced file. On Unix, also persist the directory entry.
fn publish_keys(path: &Path, bytes: &[u8], first: usize, alloc: Alloc<'_>) -> std::io::Result<()> {
    use std::{fs, io::Write};
    #[cfg(unix)]
    use std::os::unix::fs::OpenOptionsExt;
    reject_symlinks(path)?;
    let dir = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    #[cfg(unix)]
    let directory = fs::File::open(dir)?;
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    options.mode(0o600);
    let destination = path.file_name().and_then(|name| name.to_str());
    for attempt in 0..STAGING_ATTEMPTS {
        let nonce = first.wrapping_add(attempt);
        let leaf = format_in!(alloc, ".blaze-keys-{}-{nonce}.tmp", std::process::id());
        if destination.is_some_and(|name| name.trim_end_matches([' ', '.']).eq_ignore_ascii_case(leaf.as_str())) {
            continue;
        }
        let staging = joined(dir, &leaf, alloc);
        let temp = as_path(&staging);
        let mut file = match options.open(temp) {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        };
        let written = file.write_all(bytes).and_then(|()| file.sync_all());
        drop(file);
        if let Err(error) = written.and_then(|()| fs::rename(temp, path)) {
            fs::remove_file(temp)?;
            return Err(error);
        }
        #[cfg(unix)]
        directory.sync_all()?;
        return Ok(());
    }
    Err(std::io::ErrorKind::AlreadyExists.into())
}

#[cfg(test)]
#[test]
fn publish_keys_skips_stale_files_and_the_destination() {
    use std::fs;
    let alloc = blaze_own::testing::heap().alloc();
    let pid = std::process::id();
    let dir = std::env::temp_dir().canonicalize().expect("temporary directory").join(format_in!(alloc, "blaze-remote-keys-{pid}").as_str());
    fs::create_dir(&dir).unwrap();
    let stale = dir.join(format_in!(alloc, ".blaze-keys-{pid}-0.tmp").as_str());
    let path = dir.join(format_in!(alloc, ".blaze-keys-{pid}-1.tmp").as_str());
    fs::write(&stale, b"stale").unwrap();
    publish_keys(&path, b"signed", 0, alloc).unwrap();
    assert_eq!(fs::read(&stale).unwrap().as_slice(), b"stale");
    assert_eq!(fs::read(&path).unwrap().as_slice(), b"signed");
    #[cfg(unix)]
    {
        let link = dir.join("plain");
        std::os::unix::fs::symlink(&dir, &link).unwrap();
        assert!(check_store_dir(&dir, alloc).is_err());
        assert!(publish_keys(&link.join("keys"), b"signed", 0, alloc).is_err());
        assert!(!dir.join("keys").exists());
    }
    fs::remove_dir_all(&dir).unwrap();
}

fn keys_sign<'a>(env: Env<'_>, json: &str, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, CmdError<'a>> {
    use core::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let input: SignInput<'a> = read_json(json.as_bytes(), alloc).map_err(CmdError::SignInput)?;
    let entries = LinearGuard::new(input.keys, |v| v.drop_with(alloc));
    let Some(anchor) = anchor_seed(env)? else {
        return Err(not_configured("the anchor seed (BLAZE_CACHE_ANCHOR_SEED)", alloc));
    };
    let namespace = name::namespace_named(&input.namespace)?;
    if entries.len() > KEYS_MOST {
        return Err(CmdError::KeyList {
            namespace: input.namespace,
            why: Why::TooMany { count: crate::wide(entries.len()), most: crate::wide(KEYS_MOST) },
        });
    }
    if !name::valid_relative(&input.out) {
        return Err(CmdError::Write { path: input.out, why: std::io::ErrorKind::InvalidInput.into() });
    }
    let mut keys = Vec::try_with_capacity_in(entries.len(), alloc).map_err(Failure::Allocation)?;
    let mut unique = blaze_own::BTreeSet::new_in(alloc);
    for it in entries.iter() {
        let Some(key) = PublicKey::from_hex(&it.key) else {
            return Err(CmdError::NotAKey { text: it.key.clone() });
        };
        if !unique.try_insert(key).map_err(|err| Failure::Allocation(err.why))? {
            return Err(CmdError::KeyList { namespace: input.namespace.clone(), why: Why::Malformed("duplicate builder key") });
        }
        let mut roles = Roles(0);
        for role in it.roles.iter() {
            let one = match role.as_str() {
                "build" => Roles::BUILD,
                "root" => Roles::ROOT,
                _ => return Err(CmdError::NotARole { key, role: role.clone() }),
            };
            roles = Roles(roles.0 | one.0);
        }
        if it.from > it.until {
            return Err(CmdError::FromAfterUntil { key, from: it.from, until: it.until });
        }
        keys.try_push(KeyEntry { key, roles, revoked: it.revoked, from: it.from, until: it.until }).map_err(|err| Failure::Allocation(err.why))?;
    }
    let keys = Bounded::new(keys).map_err(|why| CmdError::KeyList { namespace: input.namespace.clone(), why })?;
    let list = KeyList { namespace, serial: input.serial, issued: input.issued, keys };
    let bytes = list.encode(&anchor, alloc);
    let first = NEXT.fetch_add(STAGING_ATTEMPTS, Ordering::Relaxed);
    publish_keys(Path::new(input.out.as_str()), &bytes, first, alloc).map_err(|why| CmdError::Write { path: input.out.clone(), why })?;
    Ok(format_in!(
        alloc,
        "key list serial {} of namespace {} ({} keys, {} bytes) signed by anchor {}, written to {}\n",
        list.serial,
        input.namespace,
        list.keys.len(),
        bytes.len(),
        anchor.public(),
        input.out
    ))
}

/// A doctor's verdict.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    Ok,
    /// Not configured, and nothing needs it.
    Absent,
    Warn,
    Fault,
}

/// One row of `blaze doctor` about the cache.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Row<'a> {
    pub what: &'static str,
    pub verdict: Verdict,
    pub said: String<Alloc<'a>>,
    pub fix: Option<&'static str>,
}

/// A key that expires within this many seconds is a warning.
pub const EXPIRES_SOON_S: u64 = 30 * 86_400;

/// The doctor's rows, in `alloc`: the settings, what can leave the machine, the anchors, and
/// the key list's validity for this machine's signing key at `now_s`. Contacts nothing.
pub fn doctor<'a>(root: &'a Path, env: Env<'_>, now_s: u64, alloc: Alloc<'a>) -> Result<LinearGuard<cap::Vec<Row<'a>>, impl FnOnce(cap::Vec<Row<'a>>) + use<'a>>, blaze_own::AllocFailure> {
    let mut rows = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
    let add = |rows: &mut cap::Vec<Row<'a>>, row| {
        with alloc = alloc { rows.try_push(row).map_err(|err| err.why) }
    };
    let row = |what, verdict, said: String<Alloc<'a>>, fix: Option<&'static str>| Row { what, verdict, said, fix };
    let settings = match Settings::read(root, env, alloc) {
        Ok(it) => it,
        Err(why) => {
            add(&mut rows, row("cache settings", Verdict::Fault, format_in!(alloc, "{why}"), Some("fix remote.json or remote-credentials.json, or the BLAZE_CACHE_* variables")))?;
            return Ok(rows);
        }
    };
    let said = status(&settings, alloc);
    let first_line = String::from_str_in(said.lines().next().unwrap_or_default(), alloc);
    add(&mut rows, row("cache", if settings.contacts().is_some() { Verdict::Ok } else { Verdict::Absent }, first_line, None))?;
    if settings.contacts().is_none() {
        return Ok(rows);
    }
    if settings.namespaces().is_empty() {
        add(&mut rows, row("cache anchors", Verdict::Fault, String::from_str_in("no namespace has anchors, so every pull is refused", alloc), Some("set BLAZE_CACHE_PUBLIC_ANCHORS or remote.json `namespaces`")))?;
    }
    for ns in settings.namespaces().iter() {
        if ns.anchors().is_empty() {
            add(&mut rows, row("cache anchors", Verdict::Fault, format_in!(alloc, "namespace {}: no anchor", ns.name()), Some("add the anchor's public key (`blaze cache keys public` where the anchor seed is)")))?;
        }
    }
    let (Some(path), Some(signer)) = (&settings.key_list, &settings.signer) else {
        if settings.signer.is_some() != settings.key_list.is_some() {
            add(&mut rows, row(
                "cache signing",
                Verdict::Fault,
                String::from_str_in("a signing seed and a key list go together, and only one is set", alloc),
                Some("set both BLAZE_CACHE_SIGNING_SEED and BLAZE_CACHE_KEY_LIST, or neither"),
            ))?;
        }
        return Ok(rows);
    };
    let bytes = match read_whole(Path::new(path.as_str()), KEY_LIST_MOST, alloc) {
        Ok(Some(it)) => it.bytes,
        Ok(None) => {
            add(&mut rows, row("cache key list", Verdict::Fault, format_in!(alloc, "{path}: no such file"), None))?;
            return Ok(rows);
        }
        Err(why) => {
            add(&mut rows, row("cache key list", Verdict::Fault, format_in!(alloc, "{path}: {why}"), None))?;
            return Ok(rows);
        }
    };
    // The untrusted header only selects the configured anchors. Decode authenticates it.
    let Some(namespace) = crate::wire::u64_at(&bytes, 8).map(Namespace) else {
        add(&mut rows, row("cache key list", Verdict::Fault, format_in!(alloc, "{path}: truncated key list namespace ({} bytes)", bytes.len()), None))?;
        return Ok(rows);
    };
    let Some(ns) = settings.namespace(namespace) else {
        add(&mut rows, row("cache key list", Verdict::Fault, format_in!(alloc, "{path}: no settings for namespace {}", Space(namespace)), Some("configure the namespace and its anchors")))?;
        return Ok(rows);
    };
    let ledger = Ledger::new(alloc);
    let list = match KeyList::decode(path, &bytes, ns.namespace, ns.anchors(), alloc, &ledger) {
        Ok(list) => list,
        Err(why) => {
            add(&mut rows, row("cache key list", Verdict::Fault, format_in!(alloc, "{why}"), Some("check the configured anchors and signed key list")))?;
            return Ok(rows);
        }
    };
    let me = signer.public();
    let Some(entry) = list.keys.iter().find(|it| it.key == me) else {
        add(&mut rows, row("cache key list", Verdict::Fault, format_in!(alloc, "namespace {}: serial {} does not list this machine's key {me}", ns.name(), list.serial), Some("add the key and sign a new serial")))?;
        return Ok(rows);
    };
    let (verdict, said) = if entry.revoked {
        (Verdict::Fault, format_in!(alloc, "key {me} is revoked in serial {}", list.serial))
    } else if now_s > entry.until {
        (Verdict::Fault, format_in!(alloc, "key {me} expired at {} (unix s); it is {now_s}", entry.until))
    } else if now_s < entry.from {
        (Verdict::Fault, format_in!(alloc, "key {me} is valid only from {} (unix s)", entry.from))
    } else if !entry.roles.has(Roles::BUILD) || !entry.roles.has(Roles::ROOT) {
        (Verdict::Fault, format_in!(alloc, "key {me} lacks the build or root role, both of which a push needs"))
    } else if entry.until - now_s < EXPIRES_SOON_S {
        (Verdict::Warn, format_in!(alloc, "key {me} expires in {} days", (entry.until - now_s) / 86_400))
    } else {
        (Verdict::Ok, format_in!(alloc, "key {me}: valid until {} (unix s), serial {} of namespace {}", entry.until, list.serial, ns.name()))
    };
    let fix = (verdict != Verdict::Ok).then_some("sign a new key list serial with `blaze cache keys sign`");
    add(&mut rows, row("cache key list", verdict, said, fix))?;
    Ok(rows)
}

/// Typed failure unpacking a `BZEX01` pre-warmed store bundle straight into `~/.blaze/store`.
#[derive(Debug)]
pub enum StoreBundleInstallError {
    Bundle(crate::store_bundle::StoreBundleError),
    Put(blaze_cas::plain::PutError),
    Store(StoreError),
}

impl fmt::Display for StoreBundleInstallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bundle(err) => write!(f, "install store bundle: {err}"),
            Self::Put(err) => write!(f, "install store bundle batch staging failed: {err:?}"),
            Self::Store(err) => write!(f, "install store bundle commit failed: {err}"),
        }
    }
}

impl core::error::Error for StoreBundleInstallError {}

/// Atomically unpack and verify a `BZEX01` (`BZWC01`-backed) pre-indexed sysroot/CAS store bundle
/// directly into a plain store root (`~/.blaze/store`) with verify-once semantics.
///
/// 1. Enforces optional authenticated [`crate::store_bundle::StoreBundleExpect`] and
///    [`crate::store_bundle::StoreBundleLimits`] BEFORE allocating.
/// 2. Verifies the bundle BLAKE3 digest and EVERY segment's streaming `BLPS` digest ONCE.
/// 3. Stages all verified records into an isolated local [`blaze_cas::plain::Batch`] — on any
///    staging error, the batch is dropped and the store is untouched.
/// 4. Opens `root` and commits the verified batch in ONE atomic generation flip.
pub fn install_store_bundle<SA: core::alloc::Allocator + Clone>(
    root: &Path,
    store_settings: &StoreSettings,
    bundle: &[u8],
    expected: Option<crate::store_bundle::StoreBundleExpect<'_>>,
    limits: crate::store_bundle::StoreBundleLimits,
    alloc: Alloc<'_>,
    store_alloc: SA,
) -> Result<crate::store_bundle::StoreBundleHeader, StoreBundleInstallError> {
    let mut batch: Option<blaze_cas::plain::Batch> = None;
    let mut put_err: Option<blaze_cas::plain::PutError> = None;
    let header = crate::store_bundle::unpack_store_bundle_checked(bundle, expected, limits, alloc, |verified| {
        let ns = verified.described().namespace;
        let dst = batch.get_or_insert_with(|| blaze_cas::plain::Batch::new(ns));
        for (key, tag, payload) in verified.iter() {
            if let Err(err) = dst.put(blaze_cas::Key(key), tag, payload) {
                if let Some(prev) = blaze_own::replace_linear(&mut put_err, Some(err)) {
                    match prev {
                        blaze_cas::plain::PutError::Mismatch(_)
                        | blaze_cas::plain::PutError::TooLong { .. }
                        | blaze_cas::plain::PutError::NotWritable { .. }
                        | blaze_cas::plain::PutError::Machine { .. } => {}
                    }
                }
                return Err("batch put failed");
            }
        }
        Ok(())
    });
    if let Some(err) = put_err {
        return Err(StoreBundleInstallError::Put(err));
    }
    let header = header.map_err(StoreBundleInstallError::Bundle)?;
    if let Some(batch) = batch {
        check_store_dir(root, alloc).map_err(StoreBundleInstallError::Store)?;
        let mut driven = Driven::open(root, store_settings, store_alloc).map_err(StoreBundleInstallError::Store)?;
        driven.commit(&[&batch]).map_err(StoreBundleInstallError::Store)?;
    }
    Ok(header)
}
