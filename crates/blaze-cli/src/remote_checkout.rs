//! Remote GitHub repository checkout cache (`blaze run github:owner/repo`,
//! `blaze check https://github.com/owner/repo@rev`, `blaze test ...`).
//!
//! GitHub runs pin the ref before prebuilt selection and reuse the tree verified from a PACK.
//! Crates.io archives use staged directories and a completion sentinel.
//!
//! Every failure returns a typed [`RemoteCheckoutError`] naming the exact specifier, URL, SHA, or
//! path (rule 19, zero silent fallbacks).

use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};
#[cfg(feature = "fetch")]
use core::time::Duration;

use blaze_fetch::github::{
    GIT_UPLOAD_HEADERS, MAX_TARBALL_BYTES, RemoteEffect, RemoteEvent, RemoteResolveError,
    RemoteResolveMachine, RemoteRev, parse_remote_spec,
};
use blaze_fetch::index::request::{INDEX_HEADERS, RegistryConfig, config_in};
use blaze_fetch::remote_spec::{
    CRATES_IO_SPARSE_BASE, CRATES_IO_STATIC_DL, MAX_CRATE_CONFIG_BYTES, MAX_CRATE_INDEX_BYTES,
    MAX_CRATE_TARBALL_BYTES, crate_checkout_leaf_in, crate_download_url_in, is_crate_spec,
    parse_crate_spec, select_crate_version, sparse_index_url_in, verify_crate_tarball_sha256,
};
use blaze_fetch::unpack::{
    Limits as UnpackLimits, TarGzError, TarGzEvent, stream_tar_gz_strip_first,
};
#[cfg(feature = "fetch")]
use blaze_fetch::Limits as FetchLimits;
use blaze_fetch::NetFailure;
use blaze_ladder::{Covariant, format_covariant};
use blaze_own::{Alloc, Erased};
use blaze_own::cap::String as CapString;
use crate::guarded::{Guarded, Scratch, format_scratch, guard};
use blaze_text::adapt::Shown;
use bstd::cx::Cx;
use bstd::fs::{Content, Dir, Durable, Fs, FsError, FsKind, ReadWrite, RemoveAllOpts, Unsynced, WalkError, WalkLimits};
use bstd::mem::Frame;
use bstd::out::Out;
use bstd::path::{Path, PathError};

use crate::CliError;
use crate::home::HomeRoot;
use crate::run_package::Located;

/// Machine-wide cache of content-addressed remote repository checkouts, beneath the user's home
/// (`<home>/.blaze/remote-checkouts/` stores PACKs, verified trees and checkout anchors).
pub(crate) const REMOTE_CHECKOUTS: &str = blaze_paths::home::REMOTE_CHECKOUTS;

/// Optional environment variable overriding the crates.io sparse index base URL
/// (default `https://index.crates.io/`), used for custom registries and loopback E2E tests.
pub(crate) const BLAZE_CRATES_INDEX_URL_VAR: &str = "BLAZE_CRATES_INDEX_URL";

/// Sentinel file written into a staged checkout directory only after every entry in the tarball
/// has been unpacked cleanly. Only crates.io archives use this marker.
pub(crate) const COMPLETE_SENTINEL: &str = ".blaze-remote-complete";

/// User-Agent header sent on GitHub git smart-HTTP and codeload requests.
#[cfg(feature = "fetch")]
const USER_AGENT: &str = concat!("blaze/", env!("CARGO_PKG_VERSION"));


/// Slack added past the HTTP driver's per-request deadline when waiting on the reply channel so
/// the driver's own timeout fires first while the asker's wait remains strictly bounded (rule 18).
#[cfg(feature = "fetch")]
const HTTP_WAIT_SLACK: Duration = Duration::from_secs(2);

/// Monotonic per-process counter guaranteeing unique staging directory names across concurrent
/// calls within one process.
static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Why preparing a remote repository checkout failed; every variant names the exact specifier,
/// URL, SHA, or path involved (rule 19, zero silent fallbacks).
#[derive(Debug)]
pub enum RemoteCheckoutError {
    /// The remote specifier was malformed or refused by `blaze_fetch::github::parse_remote_spec`.
    Spec { raw: Covariant<'static, CapString>, why: Covariant<'static, CapString> },
    /// `HOME` was not set or could not be opened as a second filesystem tree (`Fs::home`).
    NoHome { home: Option<Covariant<'static, CapString>>, why: Covariant<'static, CapString> },
    /// HTTPS client setup or an HTTP/HTTPS request failed (TLS, driver, timeout, non-200 status,
    /// response over limit, or blaze built without the `fetch` feature).
    Http { url: Covariant<'static, CapString>, why: Covariant<'static, CapString> },
    /// `RemoteResolveMachine` could not resolve the ref to a 40-hex commit SHA or exceeded its
    /// step bound.
    Resolve { raw: Covariant<'static, CapString>, why: Covariant<'static, CapString> },
    /// Tarball decompression, path validation, permission preservation, or extraction failed.
    Unpack {
        sha: Covariant<'static, CapString>,
        url: Covariant<'static, CapString>,
        why: Covariant<'static, CapString>,
    },
    /// A filesystem operation on the remote checkout cache or staging directory failed.
    Fs { path: Covariant<'static, CapString>, error: FsError },
    /// Publication failed and the competing checkout could not be inspected.
    Publish {
        path: Covariant<'static, CapString>,
        rename: FsError,
        probe: Covariant<'static, CapString>,
    },
    /// A failed checkout or lost publication race left a staging directory behind.
    Cleanup {
        path: Covariant<'static, CapString>,
        cause: Covariant<'static, CapString>,
        error: WalkError<core::convert::Infallible>,
    },
    /// A relative path inside the remote checkout cache or tarball was invalid.
    Path { raw: Covariant<'static, CapString>, error: PathError },
}

impl fmt::Display for RemoteCheckoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RemoteCheckoutError::Spec { raw, why } => {
                write!(f, "remote checkout `{}`: invalid specifier: {} (remote_checkout.rs)", raw.as_str(), why.as_str())
            }
            RemoteCheckoutError::NoHome { home: None, why } => {
                write!(f, "remote checkout: HOME is not set (`{REMOTE_CHECKOUTS}` lives beneath it): {} (remote_checkout.rs)", why.as_str())
            }
            RemoteCheckoutError::NoHome { home: Some(home), why } => {
                write!(f, "remote checkout: home `{}` could not be opened for `{REMOTE_CHECKOUTS}`: {} (remote_checkout.rs)", home.as_str(), why.as_str())
            }
            RemoteCheckoutError::Http { url, why } => {
                write!(f, "remote checkout: HTTPS request `{}` failed: {} (remote_checkout.rs)", url.as_str(), why.as_str())
            }
            RemoteCheckoutError::Resolve { raw, why } => {
                write!(f, "remote checkout `{}`: could not resolve commit: {} (remote_checkout.rs)", raw.as_str(), why.as_str())
            }
            RemoteCheckoutError::Unpack { sha, url, why } => {
                write!(f, "remote checkout `{}` (from `{}`): unpack failed: {} (remote_checkout.rs)", sha.as_str(), url.as_str(), why.as_str())
            }
            RemoteCheckoutError::Fs { path, error } => {
                write!(f, "remote checkout: filesystem error at `{}`: {error} (remote_checkout.rs)", path.as_str())
            }
            RemoteCheckoutError::Publish { path, rename, probe } => {
                write!(f, "cannot publish checkout `{}`: {rename}; checking competing checkout failed: {}", path.as_str(), probe.as_str())
            }
            RemoteCheckoutError::Cleanup { path, cause, error } => {
                write!(f, "{}; failed to remove staging directory `{}`: {error}", cause.as_str(), path.as_str())
            }
            RemoteCheckoutError::Path { raw, error } => {
                write!(f, "remote checkout: invalid path `{}`: {error} (remote_checkout.rs)", raw.as_str())
            }
        }
    }
}

impl core::error::Error for RemoteCheckoutError {}

/// Pure path helper returning `.blaze/remote-checkouts/<40-hex>` in `alloc`.
pub(crate) fn checkout_rel_dir<'a>(sha_hex: &str, alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    format_scratch(alloc, format_args!("{REMOTE_CHECKOUTS}/{sha_hex}"))
}

/// Pure path helper returning `.blaze/remote-checkouts/.stage-<40-hex>-<pid>-<seq>` in `alloc`.
pub(crate) fn stage_rel_dir<'a>(sha_hex: &str, pid: u32, seq: u64, alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    format_scratch(alloc, format_args!("{REMOTE_CHECKOUTS}/.stage-{sha_hex}-{pid}-{seq}"))
}

/// Returns the leaf directory name `.stage-<sha_hex>-<pid>-<seq>` beneath [`REMOTE_CHECKOUTS`].
fn stage_leaf_name<'a>(sha_hex: &str, pid: u32, seq: u64, alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    format_scratch(alloc, format_args!(".stage-{sha_hex}-{pid}-{seq}"))
}


fn owned_str(text: &str, alloc: Alloc<'static>) -> Covariant<'static, CapString> {
    with alloc = alloc { Covariant::new(CapString::from_str(text), alloc) }
}

fn format_owned(args: fmt::Arguments<'_>, alloc: Alloc<'static>) -> Covariant<'static, CapString> {
    format_covariant(alloc, args)
}

fn make_path(raw: &str, alloc: Alloc<'static>) -> Result<Path, RemoteCheckoutError> {
    Path::new(raw).map_err(|error| RemoteCheckoutError::Path { raw: owned_str(raw, alloc), error })
}

/// Named tags and branches both move. A hit never extends the five-minute lease.
const REF_TTL_NS: u64 = 300_000_000_000;

fn ref_digest(selector: blaze_ids::ContentId, record: &[u8]) -> blaze_ids::ContentId {
    let mut hash = blaze_ids::Hasher::new("blaze github ref record 1");
    hash.update(&selector.0).update(record);
    hash.finish()
}

fn ref_record(selector: blaze_ids::ContentId, now: u64, sha: blaze_git::Oid) -> [u8; 60] {
    let mut bytes = [0; 60];
    bytes[..8].copy_from_slice(&now.to_le_bytes());
    bytes[8..28].copy_from_slice(&sha.0);
    let digest = ref_digest(selector, &bytes[..28]);
    bytes[28..].copy_from_slice(&digest.0);
    bytes
}

fn read_ref(
    selector: blaze_ids::ContentId, bytes: &[u8], now: u64, offline: bool,
) -> Result<Option<blaze_git::Oid>, &'static str> {
    if bytes.len() != 60 || ref_digest(selector, &bytes[..28]).0 != bytes[28..] {
        return Err("invalid GitHub ref record, use --refresh to resolve again");
    }
    let stamp = u64::from_le_bytes(bytes[..8].try_into().map_err(|_| "invalid GitHub ref timestamp")?);
    let fresh = now.checked_sub(stamp).map_or(false, |ns| ns < REF_TTL_NS);
    let oid = bytes[8..28].try_into().map_err(|_| "invalid GitHub ref object id")?;
    Ok((offline || fresh).then_some(blaze_git::Oid(oid)))
}

#[derive(Clone, Copy, Default)]
pub(crate) struct GitRequest {
    pub(crate) commit: Option<blaze_git::Oid>,
    pub(crate) offline: bool,
    pub(crate) now: u64,
    pub(crate) refresh: bool,
}

/// Pin the ref once. The prebuilt and source decisions must see the same commit
/// even if HEAD moves while the attestation is being checked.
#[expect(clippy::too_many_arguments, reason = "GitHub capabilities and a cache-miss notification")]
pub(crate) fn resolve_run<'r>(
    cx: &Cx, fs: &Fs, home_root: HomeRoot<'_>, raw: &'r str, git: GitRequest,
    certs: (Option<&str>, Option<&str>), heap: &'static blaze_own::Heap,
    fetching: &dyn Fn(&str),
) -> Result<(blaze_git::Oid, bool, &'r str), RemoteCheckoutError> {
    let alloc = heap.alloc();
    let spec = parse_remote_spec(raw).map_err(|error| RemoteCheckoutError::Spec {
        raw: owned_str(raw, alloc),
        why: format_owned(format_args!("{error}"), alloc),
    })?;
    let dir = checkout_cache(cx, fs, home_root, alloc)?;
    let mut http = HttpClient::new(certs.0, certs.1, heap);
    let sha = resolve_commit(cx, &dir, raw, spec, git, &mut http, alloc, &|| fetching(spec.repo))?;
    Ok((sha, has_cached_source(cx, &dir, sha, alloc)?, spec.repo))
}

fn checkout_cache(
    cx: &Cx, fs: &Fs, home_root: HomeRoot<'_>, alloc: Alloc<'static>,
) -> Result<Dir<ReadWrite>, RemoteCheckoutError> {
    home_root.open_private_subpath(cx, fs, REMOTE_CHECKOUTS, cx.frame()).map_err(|error| {
        RemoteCheckoutError::NoHome {
            home: Some(owned_str(home_root.anchor_for_fs(), alloc)),
            why: format_owned(format_args!("{error}"), alloc),
        }
    })
}

#[expect(clippy::too_many_arguments, reason = "ref resolution with an explicit network activity signal")]
fn resolve_commit(
    cx: &Cx, dir: &Dir<ReadWrite>, raw: &str, spec: blaze_fetch::github::RemoteSpec<'_>,
    git: GitRequest, http: &mut HttpClient<'_>, alloc: Alloc<'static>, fetching: &dyn Fn(),
) -> Result<blaze_git::Oid, RemoteCheckoutError> {
    if let RemoteRev::Commit(sha) = spec.rev {
        return Ok(sha);
    }
    if let Some(sha) = git.commit {
        return Ok(sha);
    }
    let id = blaze_ids::ContentId::of("blaze github ref 1", raw.as_bytes());
    let leaf = format_owned(format_args!("ref-{id:x}"), alloc);
    let path = make_path(leaf.as_str(), alloc)?;
    let fs_error = |error| RemoteCheckoutError::Fs { path: owned_str(leaf.as_str(), alloc), error };
    let invalid = |why: &str| RemoteCheckoutError::Resolve {
        raw: owned_str(raw, alloc), why: owned_str(why, alloc),
    };
    if !git.refresh {
        match dir.map_read(cx, &path) {
            Ok(mapped) => {
                if let Some(sha) = read_ref(id, mapped.bytes(), git.now, git.offline).map_err(invalid)? {
                    return Ok(sha);
                }
            }
            Err(error) if error.kind == FsKind::NotFound => {}
            Err(error) => return Err(fs_error(error)),
        }
    }
    if git.offline {
        return Err(invalid("offline and no cached GitHub ref for this selector"));
    }
    let mut machine = RemoteResolveMachine::new(spec, alloc);
    let RemoteEffect::HttpPost { url, headers, body, max_bytes } =
        machine.start().map_err(|error| map_resolve_error(error, raw, raw, alloc))?
    else {
        return Err(invalid("expected GitHub ls-refs request"));
    };
    fetching();
    let reply = http.execute(HttpMethod::Post, url.as_str(), headers, body.as_slice(), max_bytes, true)?;
    let event = match reply {
        HttpReply::Response { status, body } => RemoteEvent::HttpResponse {
            status,
            body: blaze_own::Vec::from_slice_in(body.as_slice(), alloc),
        },
        HttpReply::TransportError { net, detail } => {
            let _ = machine.step(RemoteEvent::HttpError(net));
            return Err(RemoteCheckoutError::Http { url: owned_str(url.as_str(), alloc), why: detail });
        }
    };
    let RemoteEffect::CheckCas { sha } =
        machine.step(event).map_err(|error| map_resolve_error(error, raw, url.as_str(), alloc))?
    else {
        return Err(invalid("expected a GitHub commit after ls-refs"));
    };
    publish_ref(cx, dir, id, git, sha, alloc)?;
    Ok(sha)
}

/// Keep newer observations when ordinary requests race. An explicit refresh
/// overrides timestamp ordering so it can repair a ref after clock rollback.
fn publish_ref(
    cx: &Cx, dir: &Dir<ReadWrite>, id: blaze_ids::ContentId, git: GitRequest,
    sha: blaze_git::Oid, alloc: Alloc<'static>,
) -> Result<(), RemoteCheckoutError> {
    use bstd::fs::BoundedRead;
    ensure_checkouts_root(cx, dir, alloc)?;
    let leaf = format_owned(format_args!("ref-{id:x}"), alloc);
    let path = make_path(leaf.as_str(), alloc)?;
    let lock_leaf = format_owned(format_args!("ref-{id:x}.lock"), alloc);
    let fs_error = |error| RemoteCheckoutError::Fs { path: owned_str(leaf.as_str(), alloc), error };
    let lock = dir.lock_exclusive(cx, &make_path(lock_leaf.as_str(), alloc)?).map_err(fs_error)?;
    let replace = match lock.read_bounded(cx, &path, 60, false, alloc).map_err(fs_error)? {
        BoundedRead::Whole(record) if read_ref(id, record.as_slice(), git.now, true).is_ok() => {
            let current = u64::from_le_bytes(record[..8].try_into().map_err(|_| RemoteCheckoutError::Resolve {
                raw: owned_str(leaf.as_str(), alloc),
                why: owned_str("invalid GitHub ref timestamp", alloc),
            })?);
            git.refresh || current < git.now
        }
        // A successful online resolution also repairs damaged records on --refresh.
        BoundedRead::Absent | BoundedRead::Oversized | BoundedRead::Whole(_) => true,
        BoundedRead::Grew => return Err(RemoteCheckoutError::Resolve {
            raw: owned_str(leaf.as_str(), alloc),
            why: owned_str("GitHub ref grew under exclusive lock", alloc),
        }),
    };
    if replace {
        lock.publish_unsynced(cx, &path, &ref_record(id, git.now, sha)).map_err(fs_error)?;
    }
    lock.unlock(cx).map_err(fs_error)
}

/// Resolves a remote GitHub (`github:owner/repo[@rev]`,
/// `https://github.com/owner/repo[/tree/<ref>|/commit/<40-hex>]`) or crates.io
/// (`crate:<name>[@version]`) specifier, ensures its immutable checkout exists under
/// `<home>/.blaze/remote-checkouts/`, and returns a [`Located`] workspace root ready for
/// `blaze run`, `blaze check`, or `blaze test`.
#[expect(clippy::too_many_arguments, reason = "explicit capability arguments handed down from main.rs (rule 75)")]
pub(crate) fn prepare<'f>(
    cx: &Cx,
    fs: &Fs,
    home_root: Option<HomeRoot<'_>>,
    cert_file: Option<&str>,
    cert_dir: Option<&str>,
    crates_index_override: Option<&str>,
    git: GitRequest,
    raw: &str,
    err: &Out,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<Located<'f>, CliError> {
    prepare_inner(cx, fs, home_root, cert_file, cert_dir, crates_index_override, git, raw, err, heap, frame)
        .map_err(|error| CliError::RemoteCheckout(blaze_own::Box::new_in(error, heap.alloc())))
}

/// Typed implementation of [`prepare`], returning [`RemoteCheckoutError`] directly for unit tests.
#[expect(clippy::too_many_arguments, reason = "explicit capability arguments handed down from main.rs (rule 75)")]
pub(crate) fn prepare_inner<'f>(
    cx: &Cx,
    fs: &Fs,
    home_root: Option<HomeRoot<'_>>,
    cert_file: Option<&str>,
    cert_dir: Option<&str>,
    crates_index_override: Option<&str>,
    git: GitRequest,
    raw: &str,
    err: &Out,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<Located<'f>, RemoteCheckoutError> {
    if is_crate_spec(raw) {
        return prepare_crate_checkout(
            cx,
            fs,
            home_root,
            cert_file,
            cert_dir,
            crates_index_override,
            git.offline,
            raw,
            err,
            heap,
            frame,
        );
    }
    let alloc = heap.alloc();

    let spec = parse_remote_spec(raw).map_err(|spec_err| RemoteCheckoutError::Spec {
        raw: owned_str(raw, alloc),
        why: format_owned(format_args!("{spec_err}"), alloc),
    })?;
    let home_root = home_root.ok_or_else(|| RemoteCheckoutError::NoHome {
        home: None,
        why: owned_str("set BLAZE_HOME or HOME to use remote GitHub checkouts", alloc),
    })?;
    let checkouts_dir = checkout_cache(cx, fs, home_root, alloc)?;
    let mut http = HttpClient::new(cert_file, cert_dir, heap);
    let sha = resolve_commit(cx, &checkouts_dir, raw, spec, git, &mut http, alloc, &|| {})?;
    let hex_bytes = sha.hex();
    let sha_hex = core::str::from_utf8(&hex_bytes).map_err(|_| RemoteCheckoutError::Resolve {
        raw: owned_str(raw, alloc),
        why: owned_str("invalid Git object id encoding", alloc),
    })?;
    // Never mix a legacy tarball's files or completion sentinel with PACK inputs.
    let tree = fetch_github_pack_v2_into_source_tree(
        cx, &checkouts_dir, &mut http, spec, sha, git.offline, heap,
    )?;
    let anchor = format_owned(format_args!("pack-{sha_hex}"), alloc);
    let checkout_rel = checkout_rel_dir(anchor.as_str(), alloc);
    ensure_dir_chain(cx, &checkouts_dir, anchor.as_str(), alloc)?;
    let mut located = open_located(cx, fs, home_root, checkout_rel.0.as_str(), alloc, frame)?;
    located.source_tree = Some(std::sync::Arc::new(tree));
    Ok(located)
}

fn pack_leaf(sha: blaze_git::Oid, alloc: Alloc<'static>) -> Covariant<'static, CapString> {
    format_owned(format_args!("{sha}.pack"), alloc)
}

fn tree_leaf(sha: blaze_git::Oid, alloc: Alloc<'static>) -> Covariant<'static, CapString> {
    format_owned(format_args!("{sha}.tree-v1"), alloc)
}

/// Availability hint only. Checkout validates the selected record before use.
fn has_cached_source(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    sha: blaze_git::Oid,
    alloc: Alloc<'static>,
) -> Result<bool, RemoteCheckoutError> {
    for name in [tree_leaf, pack_leaf] {
        let leaf = name(sha, alloc);
        match dir.stat(cx, &make_path(leaf.as_str(), alloc)?) {
            Ok(Some(meta)) if !meta.dir => return Ok(true),
            Ok(_) => {}
            Err(error) if error.kind == FsKind::NotFound => {}
            Err(error) => return Err(RemoteCheckoutError::Fs { path: leaf, error }),
        }
    }
    Ok(false)
}

/// Resolve entirely in the verified tree. Expand each link before processing
/// the remaining components, since a link can change the parent reached by `..`.
pub(crate) fn resolve_pack_link(
    path: &str,
    links: &std::collections::BTreeMap<String, String>,
    files: &std::collections::BTreeMap<String, Vec<u8>>,
) -> Result<String, String> {
    let max_path = usize::from(blaze_git_fetch::TreeLimits::SHIPPED.most_path);
    let invalid = |why: &str| format!("Git PACK symlink at {path}: {why}");
    let mut pending: Vec<_> = path.split('/').rev().collect();
    let mut resolved = String::new();
    let mut hops = 0;
    while let Some(part) = pending.pop() {
        match part {
            "" | "." => continue,
            ".." => {
                if resolved.is_empty() {
                    return Err(invalid("target escapes the checkout root"));
                }
                resolved.truncate(resolved.rfind('/').unwrap_or(0));
                continue;
            }
            _ => {}
        }
        if matches!(part.as_bytes(), [b'a'..=b'z' | b'A'..=b'Z', b':', ..]) {
            return Err(invalid("drive-qualified target"));
        }
        let parent = resolved.len();
        if parent != 0 {
            resolved.push('/');
        }
        resolved.push_str(part);
        if resolved.len() > max_path {
            return Err(invalid("target exceeds the path limit"));
        }
        if let Some(target) = links.get(&resolved) {
            hops += 1;
            if hops > 40 {
                return Err(invalid("cycle or more than 40 symlink hops"));
            }
            if target.is_empty() || target.starts_with('/') || target.contains(['\\', '\0']) {
                return Err(invalid("expected a nonempty relative Git path"));
            }
            if target.len() > max_path {
                return Err(invalid("target exceeds the path limit"));
            }
            resolved.truncate(parent);
            pending.extend(target.split('/').rev());
        } else if !pending.is_empty() {
            // Git records directories implicitly in these two leaf maps.
            let prefix = format!("{resolved}/");
            let dir = files.range(prefix.clone()..).next().map_or(false, |(key, _)| key.starts_with(&prefix))
                || links.range(prefix.clone()..).next().map_or(false, |(key, _)| key.starts_with(&prefix));
            if !dir || files.contains_key(&resolved) {
                return Err(invalid("target traverses a missing directory or file"));
            }
        }
    }
    if resolved.is_empty() {
        return Err(invalid("target resolves to the checkout root"));
    }
    Ok(resolved)
}

/// A tree hit needs no PACK. A damaged or absent record is rebuilt from a
/// verified local or fetched PACK, with no unpacked working-tree files.
fn fetch_github_pack_v2_into_source_tree(
    cx: &Cx,
    checkouts_dir: &Dir<ReadWrite>,
    http: &mut HttpClient<'_>,
    spec: blaze_fetch::github::RemoteSpec<'_>,
    commit_oid: blaze_git::Oid,
    offline: bool,
    heap: &'static blaze_own::Heap,
) -> Result<crate::source_tree::SourceTree, RemoteCheckoutError> {
    let alloc = heap.alloc();
    let record = tree_leaf(commit_oid, alloc);
    let record_path = make_path(record.as_str(), alloc)?;
    let record_error = |error| RemoteCheckoutError::Fs {
        path: format_owned(format_args!("{REMOTE_CHECKOUTS}/{}", record.as_str()), alloc),
        error,
    };
    match checkouts_dir.map_read(cx, &record_path) {
        Ok(mapped) => {
            if let Some(tree) = crate::source_tree::SourceTree::open_verified(commit_oid, mapped.bytes(), heap) {
                return Ok(tree);
            }
        }
        Err(error) if error.kind == FsKind::NotFound => {}
        Err(error) => return Err(record_error(error)),
    }
    let leaf = pack_leaf(commit_oid, alloc);
    let path = make_path(leaf.as_str(), alloc)?;
    let fs_error = |error| RemoteCheckoutError::Fs {
        path: format_owned(format_args!("{REMOTE_CHECKOUTS}/{}", leaf.as_str()), alloc),
        error,
    };
    let import = |bytes: &[u8], origin: &str| {
        let tree = crate::source_tree::SourceTree::open_or_import_remote_pack(commit_oid, bytes, heap)
            .map_err(|why| RemoteCheckoutError::Unpack {
                sha: format_owned(format_args!("{commit_oid}"), alloc),
                url: owned_str(origin, alloc),
                why: owned_str(&why, alloc),
            })?;
        // Another importer may have filled or repaired this slot while we verified
        // the PACK. Never replace a valid snapshot, even during concurrent repair.
        let encoded = tree.encode_verified().map_err(|why| RemoteCheckoutError::Unpack {
            sha: format_owned(format_args!("{commit_oid}"), alloc),
            url: owned_str(origin, alloc),
            why: owned_str(why, alloc),
        })?;
        let lock_leaf = format_owned(format_args!("{}.lock", record.as_str()), alloc);
        let lock = checkouts_dir.lock_exclusive(cx, &make_path(lock_leaf.as_str(), alloc)?)
            .map_err(record_error)?;
        let published = match checkouts_dir.map_read(cx, &record_path) {
            Ok(mapped) if mapped.bytes() == encoded.as_slice() => Ok(()),
            Ok(mapped) if crate::source_tree::SourceTree::open_verified(commit_oid, mapped.bytes(), heap).is_some() => {
                Err(RemoteCheckoutError::Unpack {
                    sha: format_owned(format_args!("{commit_oid}"), alloc),
                    url: owned_str(origin, alloc),
                    why: owned_str("different verified trees for the same Git commit", alloc),
                })
            }
            Ok(_) => lock.publish_synced(cx, &record_path, &encoded).map_err(record_error),
            Err(error) if error.kind == FsKind::NotFound => checkouts_dir
                .publish_new_synced(cx, &record_path, Content::bytes(&encoded))
                .map(|_| ()).map_err(record_error),
            Err(error) => Err(record_error(error)),
        };
        lock.unlock(cx).map_err(record_error)?;
        published?;
        Ok(tree)
    };
    match checkouts_dir.map_read(cx, &path) {
        Ok(pack) => {
            let len = pack.bytes().len();
            if !matches!(u64::try_from(len), Ok(n) if n <= MAX_TARBALL_BYTES) {
                return Err(RemoteCheckoutError::Unpack {
                    sha: format_owned(format_args!("{commit_oid}"), alloc),
                    url: owned_str(leaf.as_str(), alloc),
                    why: format_owned(format_args!("cached PACK exceeds {MAX_TARBALL_BYTES} bytes ({len})"), alloc),
                });
            }
            return import(pack.bytes(), leaf.as_str());
        }
        Err(error) if error.kind == FsKind::NotFound => {
            if offline {
                return Err(RemoteCheckoutError::Resolve {
                    raw: format_owned(format_args!("github:{}/{}@{commit_oid}", spec.owner, spec.repo), alloc),
                    why: owned_str("offline and no cached PACK for this commit", alloc),
                });
            }
        }
        Err(error) => return Err(fs_error(error)),
    }
    let upload_url = format_owned(
        format_args!("https://github.com/{}/{}.git/git-upload-pack", spec.owner, spec.repo),
        alloc,
    );
    // The Git wire and sideband encoders require allocator-bearing output sinks.
    let mut req_body = blaze_own::Vec::new_in(alloc);
    blaze_git::wire::WireClient::encode_fetch(&[commit_oid], &[], Some(1), &mut req_body)
        .map_err(|err| RemoteCheckoutError::Resolve {
            raw: owned_str(upload_url.as_str(), alloc),
            why: format_owned(format_args!("encode git protocol v2 fetch: {err:?}"), alloc),
        })?;

    let resp_body = match http.execute(
        HttpMethod::Post,
        upload_url.as_str(),
        GIT_UPLOAD_HEADERS,
        req_body.as_slice(),
        MAX_TARBALL_BYTES,
        true,
    )? {
        HttpReply::Response { status: 200, body } => body,
        HttpReply::Response { status, .. } => {
            return Err(RemoteCheckoutError::Http {
                url: upload_url,
                why: format_owned(format_args!("git-upload-pack returned HTTP status {status}"), alloc),
            });
        }
        HttpReply::TransportError { detail, .. } => {
            return Err(RemoteCheckoutError::Http { url: upload_url, why: detail });
        }
    };

    let mut pack_bytes = blaze_own::Vec::new_in(alloc);
    blaze_git_fetch::fetched_pack(resp_body.as_slice(), MAX_TARBALL_BYTES, &mut pack_bytes)
        .map_err(|pkt_err| RemoteCheckoutError::Unpack {
            sha: format_owned(format_args!("{commit_oid}"), alloc),
            url: owned_str(upload_url.as_str(), alloc),
            why: format_owned(format_args!("extract PACK v2 stream from sideband: {pkt_err:?}"), alloc),
        })?;

    // Verify the pack and requested tree before atomic publication. Concurrent writers
    // may receive different delta encodings of the same commit. Each is independently
    // valid, and an existing reader retains its mapping across rename.
    ensure_checkouts_root(cx, checkouts_dir, alloc)?;
    let tree = import(pack_bytes.as_slice(), upload_url.as_str())?;
    checkouts_dir.publish_synced(cx, &path, Content::bytes(pack_bytes.as_slice())).map_err(fs_error)?;
    Ok(tree)
}

pub(crate) use blaze_cli_prebuilt::is_loopback_http;

/// Resolves `crate:<name>[@version]` via the crates.io sparse index, verifies the `.crate`
/// tarball SHA-256 against the index checksum before unpacking (Rule 74), and unpacks into
/// `<home>/.blaze/remote-checkouts/crate-<name>-<ver>-<sha256>` with `.blaze-remote-complete`.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities handed down from command edge (rule 75)")]
fn prepare_crate_checkout<'f>(
    cx: &Cx,
    fs: &Fs,
    home_root: Option<HomeRoot<'_>>,
    cert_file: Option<&str>,
    cert_dir: Option<&str>,
    crates_index_override: Option<&str>,
    offline: bool,
    raw: &str,
    err: &Out,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<Located<'f>, RemoteCheckoutError> {
    let alloc = heap.alloc();
    let spec = parse_crate_spec(raw).map_err(|spec_err| RemoteCheckoutError::Spec {
        raw: owned_str(raw, alloc),
        why: format_owned(format_args!("{spec_err}"), alloc),
    })?;
    // Even an exact version needs the sparse index checksum to identify its checkout.
    if offline {
        return Err(RemoteCheckoutError::Resolve {
            raw: owned_str(raw, alloc),
            why: owned_str("--offline forbids the registry index lookup required by crate: targets", alloc),
        });
    }

    let home_root = home_root.ok_or_else(|| RemoteCheckoutError::NoHome {
        home: None,
        why: owned_str("set BLAZE_HOME or HOME to use remote crate checkouts", alloc),
    })?;
    let checkouts_dir = home_root.open_subpath(cx, fs, REMOTE_CHECKOUTS, frame).map_err(|home_err| {
        RemoteCheckoutError::NoHome {
            home: Some(owned_str(home_root.anchor_for_fs(), alloc)),
            why: format_owned(format_args!("{home_err}"), alloc),
        }
    })?;

    let custom_base = crates_index_override.map(str::trim).filter(|s| !s.is_empty());
    let index_base = custom_base.unwrap_or(CRATES_IO_SPARSE_BASE);
    let allow_loopback = custom_base.map_or(false, is_loopback_http);
    let index_https_only = !allow_loopback;

    let index_url = sparse_index_url_in(index_base, spec.name, alloc).map_err(|resolve_err| {
        RemoteCheckoutError::Resolve {
            raw: owned_str(raw, alloc),
            why: format_owned(format_args!("{resolve_err}"), alloc),
        }
    })?;

    let mut http = HttpClient::new(cert_file, cert_dir, heap);
    let index_body = match http.execute(
        HttpMethod::Get,
        index_url.as_str(),
        &INDEX_HEADERS,
        &[],
        MAX_CRATE_INDEX_BYTES,
        index_https_only,
    )? {
        HttpReply::Response { status: 200, body } => body,
        HttpReply::Response { status: 404 | 410 | 451, .. } => {
            return Err(RemoteCheckoutError::Resolve {
                raw: owned_str(raw, alloc),
                why: format_owned(
                    format_args!("crate `{}` was not found on crates.io sparse index (`{}`)", spec.name, index_url.as_str()),
                    alloc,
                ),
            });
        }
        HttpReply::Response { status, .. } => {
            return Err(RemoteCheckoutError::Http {
                url: owned_str(index_url.as_str(), alloc),
                why: format_owned(format_args!("crates.io sparse index returned HTTP status {status}"), alloc),
            });
        }
        HttpReply::TransportError { detail, .. } => {
            return Err(RemoteCheckoutError::Http { url: owned_str(index_url.as_str(), alloc), why: detail });
        }
    };

    let resolved = select_crate_version(spec.name, spec.version, index_body.as_slice(), alloc)
        .map_err(|resolve_err| RemoteCheckoutError::Resolve {
            raw: owned_str(raw, alloc),
            why: format_owned(format_args!("{resolve_err}"), alloc),
        })?;

    if spec.version.is_none() {
        err.line(cx, format_args!("resolved {raw} -> {}@{}", resolved.name.as_str(), resolved.version.as_str()))
            .map_err(|out_err| RemoteCheckoutError::Resolve {
                raw: owned_str(raw, alloc),
                why: format_owned(format_args!("writing resolution note to stderr: {out_err}"), alloc),
            })?;
    }

    let leaf = crate_checkout_leaf_in(
        resolved.name.as_str(),
        resolved.version.as_str(),
        &resolved.sha256,
        alloc,
    )
    .map_err(|alloc_err| RemoteCheckoutError::Resolve {
        raw: owned_str(raw, alloc),
        why: format_owned(format_args!("{alloc_err}"), alloc),
    })?;
    let checkout_rel = checkout_rel_dir(leaf.as_str(), alloc);

    if !has_complete_crate_checkout(cx, &checkouts_dir, leaf.as_str(), alloc)? {
        // Resolve the registry `dl` template (`config.json` when using a custom/loopback index,
        // or canonical crates.io static CDN template by default).
        let registry = if custom_base.is_some() {
            let cfg_url = format_covariant(
                alloc,
                format_args!("{}/{}", index_base.trim_end_matches('/'), RegistryConfig::NAME),
            );
            match http.execute(
                HttpMethod::Get,
                cfg_url.as_str(),
                &[],
                &[],
                MAX_CRATE_CONFIG_BYTES,
                index_https_only,
            )? {
                HttpReply::Response { status: 200, body } => {
                    let parsed_cfg = config_in(body.as_slice(), alloc).map_err(|cfg_err| {
                        RemoteCheckoutError::Resolve {
                            raw: owned_str(raw, alloc),
                            why: format_owned(format_args!("invalid registry config.json: {cfg_err:?}"), alloc),
                        }
                    })?;
                    Some(parsed_cfg.dl)
                }
                HttpReply::Response { status, .. } => {
                    return Err(RemoteCheckoutError::Http {
                        url: cfg_url,
                        why: format_owned(format_args!("registry config.json returned HTTP status {status}"), alloc),
                    });
                }
                HttpReply::TransportError { detail, .. } => {
                    return Err(RemoteCheckoutError::Http { url: cfg_url, why: detail });
                }
            }
        } else {
            None
        };

        let dl_url = crate_download_url_in(
            registry.as_ref().map_or(CRATES_IO_STATIC_DL, |dl| dl.as_str()),
            resolved.name.as_str(),
            resolved.version.as_str(),
            &resolved.sha256,
            alloc,
        )
        .map_err(|resolve_err| RemoteCheckoutError::Resolve {
            raw: owned_str(raw, alloc),
            why: format_owned(format_args!("{resolve_err}"), alloc),
        })?;
        let dl_https_only = !(allow_loopback && is_loopback_http(dl_url.as_str()));

        let crate_bytes = match http.execute(
            HttpMethod::Get,
            dl_url.as_str(),
            &[],
            &[],
            MAX_CRATE_TARBALL_BYTES,
            dl_https_only,
        )? {
            HttpReply::Response { status: 200, body } => body,
            HttpReply::Response { status, .. } => {
                return Err(RemoteCheckoutError::Http {
                    url: owned_str(dl_url.as_str(), alloc),
                    why: format_owned(format_args!("crate download returned HTTP status {status}"), alloc),
                });
            }
            HttpReply::TransportError { detail, .. } => {
                return Err(RemoteCheckoutError::Http { url: owned_str(dl_url.as_str(), alloc), why: detail });
            }
        };

        // Rule 74: verify exact SHA-256 against the sparse index BEFORE unpacking a single byte!
        verify_crate_tarball_sha256(crate_bytes.as_slice(), &resolved.sha256).map_err(|err_verify| {
            RemoteCheckoutError::Unpack {
                sha: owned_str(leaf.as_str(), alloc),
                url: owned_str(dl_url.as_str(), alloc),
                why: format_owned(format_args!("{err_verify}"), alloc),
            }
        })?;

        materialize_tarball(
            cx,
            &checkouts_dir,
            home_root,
            leaf.as_str(),
            dl_url.as_str(),
            crate_bytes.as_slice(),
            alloc,
            frame,
        )?;
    }

    open_located(cx, fs, home_root, checkout_rel.0.as_str(), alloc, frame)
}

/// Maps a [`RemoteResolveError`] to [`RemoteCheckoutError::Http`] (when HTTP-caused) or
/// [`RemoteCheckoutError::Resolve`], preserving the exact URL or specifier.
fn map_resolve_error(
    err: RemoteResolveError,
    raw: &str,
    last_url: &str,
    alloc: Alloc<'static>,
) -> RemoteCheckoutError {
    match err {
        RemoteResolveError::HttpStatus { status: 401 }
            if last_url.ends_with("/git-upload-pack") =>
        {
            RemoteCheckoutError::Http {
                url: owned_str(last_url, alloc),
                why: owned_str(
                    "GitHub returned HTTP status 401 (repository not found or private — check owner/repo or set GITHUB_TOKEN)",
                    alloc,
                ),
            }
        }
        RemoteResolveError::HttpStatus { status } => RemoteCheckoutError::Http {
            url: owned_str(last_url, alloc),
            why: format_owned(format_args!("GitHub returned HTTP status {status}"), alloc),
        },
        RemoteResolveError::HttpNet(failure) => RemoteCheckoutError::Http {
            url: owned_str(last_url, alloc),
            why: owned_str(failure.name(), alloc),
        },
        RemoteResolveError::TooBig { max_bytes, got } => RemoteCheckoutError::Http {
            url: owned_str(last_url, alloc),
            why: format_owned(
                format_args!("response body is {got} bytes, exceeding limit of {max_bytes} bytes"),
                alloc,
            ),
        },
        RemoteResolveError::GitProtocol(_) | RemoteResolveError::RefNotFound
        | RemoteResolveError::EmptyTarball | RemoteResolveError::UnexpectedEvent
        | RemoteResolveError::Alloc(_) => RemoteCheckoutError::Resolve {
            raw: owned_str(raw, alloc),
            why: format_owned(format_args!("{err}"), alloc),
        },
    }
}

/// A completion marker applies exclusively to staged crates.io archives.
fn has_complete_crate_checkout(
    cx: &Cx,
    checkouts_dir: &Dir<ReadWrite>,
    leaf: &str,
    alloc: Alloc<'static>,
) -> Result<bool, RemoteCheckoutError> {
    if !leaf.starts_with("crate-") {
        return Ok(false);
    }
    let sentinel_rel = format_scratch(alloc, format_args!("{leaf}/{COMPLETE_SENTINEL}"));
    let sentinel_path = make_path(sentinel_rel.0.as_str(), alloc)?;
    match checkouts_dir.stat(cx, &sentinel_path) {
        Ok(Some(meta)) => Ok(!meta.dir),
        Ok(None) => Ok(false),
        Err(error) if matches!(error.kind, FsKind::NotFound | FsKind::NotADirectory) => Ok(false),
        Err(error) => Err(RemoteCheckoutError::Fs { path: owned_str(sentinel_rel.0.as_str(), alloc), error }),
    }
}

/// Opens `<home_root>/<checkout_rel>` through `HomeRoot::open_subpath` and returns its [`Located`] handle.
fn open_located<'f>(
    cx: &Cx,
    fs: &Fs,
    home_root: HomeRoot<'_>,
    checkout_rel: &str,
    alloc: Alloc<'static>,
    frame: &'f Frame,
) -> Result<Located<'f>, RemoteCheckoutError> {
    let root = home_root.open_subpath(cx, fs, checkout_rel, frame).map_err(|home_err| RemoteCheckoutError::NoHome {
        home: Some(owned_str(home_root.anchor_for_fs(), alloc)),
        why: format_owned(format_args!("opening `{checkout_rel}`: {home_err}"), alloc),
    })?;
    let abs_at = home_root.format_subpath(checkout_rel, frame);
    let at = crate::work::held_str(abs_at.as_str(), frame);
    Ok(Located { root, at, member: "", manifest: None, source_tree: None })
}

/// Unpacks `archive` into a fresh `.stage-<sha>-<pid>-<seq>` directory, writes
/// [`COMPLETE_SENTINEL`], and atomically renames the stage directory onto `<sha>`, resolving a
/// concurrent winner by removing the stage directory when `<sha>/.blaze-remote-complete` already
/// exists.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and identity fields for staging")]
fn materialize_tarball(
    cx: &Cx,
    checkouts_dir: &Dir<ReadWrite>,
    home_root: HomeRoot<'_>,
    sha_hex: &str,
    url: &str,
    archive: &[u8],
    alloc: Alloc<'static>,
    frame: &Frame,
) -> Result<(), RemoteCheckoutError> {
    ensure_checkouts_root(cx, checkouts_dir, alloc)?;

    let pid = if cx.is_simulated() { 0 } else { std::process::id() };
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let stage_leaf = stage_leaf_name(sha_hex, pid, seq, alloc);
    let stage_leaf_path = make_path(stage_leaf.0.as_str(), alloc)?;
    let stage_rel = stage_rel_dir(sha_hex, pid, seq, alloc);
    let sentinel_path = make_path(COMPLETE_SENTINEL, alloc)?;
    let final_leaf_path = make_path(sha_hex, alloc)?;

    checkouts_dir
        .make_dir(cx, &stage_leaf_path, Durable::No)
        .map_err(|error| RemoteCheckoutError::Fs { path: owned_str(stage_rel.0.as_str(), alloc), error })?;

    let discard = |result: Result<(), RemoteCheckoutError>| {
        // Each archive path byte can create at most one entry. Include the stage root
        // and completion sentinel, and permit the full path depth accepted by unpack.
        let entries = UnpackLimits::REAL.most_inflated + 2;
        let limits = WalkLimits {
            folders: u32::try_from(entries).unwrap_or(u32::MAX),
            entries,
            depth: u32::from(UnpackLimits::REAL.pack.most_path),
        };
        match checkouts_dir.remove_dir_all_unsynced(cx, &stage_leaf_path, RemoveAllOpts { limits, frame }, Unsynced::No) {
            Ok(_) => result,
            Err(error) => Err(RemoteCheckoutError::Cleanup {
                path: owned_str(stage_rel.0.as_str(), alloc),
                cause: match result {
                    Ok(()) => owned_str("another checkout was published first", alloc),
                    Err(cause) => format_owned(format_args!("{cause}"), alloc),
                },
                error,
            }),
        }
    };
    let stage_dir = checkouts_dir.subdir(&stage_leaf_path);
    let abs_stage = home_root.format_subpath(stage_rel.0.as_str(), frame);

    let unpack_res = unpack_tarball_into_stage(
        cx,
        &stage_dir,
        abs_stage.as_str(),
        sha_hex,
        url,
        archive,
        alloc,
        frame,
    );
    if let Err(err) = unpack_res {
        return discard(Err(err));
    }

    // Write the completion sentinel LAST inside the stage directory before atomic publication.
    let sentinel_body = format_scratch(alloc, format_args!("{sha_hex}\n"));
    if let Err(error) = stage_dir.publish_unsynced(
        cx,
        &sentinel_path,
        Content::bytes(sentinel_body.0.as_bytes()),
        Unsynced::No,
    ) {
        let full = format_covariant(alloc, format_args!("{}/{COMPLETE_SENTINEL}", stage_rel.0.as_str()));
        return discard(Err(RemoteCheckoutError::Fs { path: full, error }));
    }

    // Atomically publish `<stage_leaf>` -> `<sha_hex>` inside `<home>/.blaze/remote-checkouts`.
    match checkouts_dir.rename_replacing_unsynced(cx, &stage_leaf_path, &final_leaf_path, Unsynced::No) {
        Ok(()) => Ok(()),
        Err(rename_err) => {
            // If another concurrent `blaze` process won the race and published `<sha_hex>`
            // (producing EEXIST/ENOTEMPTY on directory rename), discard our stage dir and use the
            // published checkout.
            discard(match has_complete_crate_checkout(cx, checkouts_dir, sha_hex, alloc) {
                Ok(true) => Ok(()),
                Ok(false) => Err(RemoteCheckoutError::Fs {
                    path: format_owned(format_args!("{REMOTE_CHECKOUTS}/{sha_hex}"), alloc),
                    error: rename_err,
                }),
                Err(error) => Err(RemoteCheckoutError::Publish {
                    path: format_owned(format_args!("{REMOTE_CHECKOUTS}/{sha_hex}"), alloc),
                    rename: rename_err,
                    probe: format_owned(format_args!("{error}"), alloc),
                }),
            })
        }
    }
}

/// Ensures every directory component of `checkouts_dir`'s base path exists under its tree root so
/// `make_dir` inside `checkouts_dir` never fails on a missing `.blaze/remote-checkouts` parent.
fn ensure_checkouts_root(
    cx: &Cx,
    checkouts_dir: &Dir<ReadWrite>,
    alloc: Alloc<'static>,
) -> Result<(), RemoteCheckoutError> {
    let Some(base_name) = checkouts_dir.name().name() else {
        return Ok(());
    };
    let Some(tree_fs) = checkouts_dir.world().fs() else {
        return Ok(());
    };
    ensure_dir_chain(cx, &tree_fs.root(), base_name.as_str(), alloc)
}

/// Creates each missing prefix directory of `rel_dir` beneath `base`, ignoring `FsKind::Exists`.
fn ensure_dir_chain(
    cx: &Cx,
    base: &Dir<ReadWrite>,
    rel_dir: &str,
    alloc: Alloc<'static>,
) -> Result<(), RemoteCheckoutError> {
    if rel_dir.is_empty() {
        return Ok(());
    }
    let mut start = 0usize;
    loop {
        let end = rel_dir[start..].find('/').map_or(rel_dir.len(), |idx| start + idx);
        let prefix = &rel_dir[..end];
        if !prefix.is_empty() {
            let p = make_path(prefix, alloc)?;
            match base.make_dir(cx, &p, Durable::No) {
                Ok(_) => {}
                Err(err) if matches!(err.kind, FsKind::Exists) => {}
                Err(error) => {
                    return Err(RemoteCheckoutError::Fs { path: owned_str(prefix, alloc), error });
                }
            }
        }
        if end == rel_dir.len() {
            return Ok(());
        }
        start = end + 1;
    }
}

/// Streams `archive` (`.tar.gz` with leading `<repo>-<sha>/` folder stripped) into `stage_dir`,
/// preserving executable bits (`0o755` when `mode & 0o111 != 0`).
#[expect(clippy::too_many_arguments, reason = "explicit stage capabilities and error context")]
fn unpack_tarball_into_stage(
    cx: &Cx,
    stage_dir: &Dir<ReadWrite>,
    abs_stage_dir: &str,
    sha_hex: &str,
    url: &str,
    archive: &[u8],
    alloc: Alloc<'static>,
    frame: &Frame,
) -> Result<(), RemoteCheckoutError> {
    let mut writer = StageUnpacker::new(cx, stage_dir, abs_stage_dir, sha_hex, url, alloc);
    let erased = Erased::new(frame);
    let unpack_res = stream_tar_gz_strip_first(
        archive,
        &UnpackLimits::REAL,
        erased.handle(),
        &mut |event| match event {
            TarGzEvent::Dir { path } => writer.on_dir(path),
            TarGzEvent::FileStart { path, mode, size } => writer.on_file_start(path, mode, size),
            TarGzEvent::FileData { bytes } => writer.on_file_data(bytes),
            TarGzEvent::FileEnd => writer.on_file_end(),
            TarGzEvent::Symlink { path, target } => writer.on_symlink(path, target),
        },
    );
    match unpack_res {
        Ok(_made) => writer.finish(),
        Err(TarGzError::Unpack(unpack_err)) => {
            Err(RemoteCheckoutError::Unpack {
                sha: owned_str(sha_hex, alloc),
                url: owned_str(url, alloc),
                why: format_covariant(alloc, format_args!("{}", Shown(unpack_err))),
            })
        }
        Err(TarGzError::Callback(err)) => Err(err),
    }
}

/// Stateful sink that writes stripped tar entries into a staging directory using a single reusable
/// file buffer (avoiding holding linear `bstd::fs::File<ReadWrite>` handles across callbacks).
struct StageUnpacker<'a> {
    cx: &'a Cx,
    stage_dir: &'a Dir<ReadWrite>,
    abs_stage_dir: &'a str,
    sha_hex: &'a str,
    url: &'a str,
    alloc: Alloc<'static>,
    pending_path: Option<Guarded<'static, CapString>>,
    pending_exec: bool,
    buf: Scratch<'static, u8>,
}

impl<'a> StageUnpacker<'a> {
    fn new(
        cx: &'a Cx,
        stage_dir: &'a Dir<ReadWrite>,
        abs_stage_dir: &'a str,
        sha_hex: &'a str,
        url: &'a str,
        alloc: Alloc<'static>,
    ) -> Self {
        Self {
            cx,
            stage_dir,
            abs_stage_dir,
            sha_hex,
            url,
            alloc,
            pending_path: None,
            pending_exec: false,
            buf: with alloc = alloc { Scratch::new() },
        }
    }

    fn on_dir(&mut self, rel_path: &str) -> Result<(), RemoteCheckoutError> {
        self.flush_pending_file()?;
        if rel_path.is_empty() {
            return Ok(());
        }
        ensure_dir_chain(self.cx, self.stage_dir, rel_path, self.alloc)
    }

    fn on_file_start(&mut self, rel_path: &str, mode: u32, size: u64) -> Result<(), RemoteCheckoutError> {
        self.flush_pending_file()?;
        self.buf.clear();
        if let Ok(cap) = usize::try_from(size) {
            let reserved = with alloc = self.alloc { self.buf.try_reserve(cap) };
            reserved.map_err(|alloc_err| RemoteCheckoutError::Unpack {
                sha: owned_str(self.sha_hex, self.alloc),
                url: owned_str(self.url, self.alloc),
                why: format_owned(format_args!("reserving {size} bytes for `{rel_path}`: {alloc_err}"), self.alloc),
            })?;
        }
        self.pending_path = Some(with alloc = self.alloc {
            guard(CapString::from_str(rel_path), self.alloc)
        });
        self.pending_exec = (mode & 0o111) != 0;
        Ok(())
    }

    fn on_file_data(&mut self, bytes: &[u8]) -> Result<(), RemoteCheckoutError> {
        if self.pending_path.is_none() || bytes.is_empty() {
            return Ok(());
        }
        let appended = with alloc = self.alloc { self.buf.try_extend_from_slice(bytes) };
        appended.map_err(|alloc_err| RemoteCheckoutError::Unpack {
            sha: owned_str(self.sha_hex, self.alloc),
            url: owned_str(self.url, self.alloc),
            why: format_owned(format_args!("buffering file data: {alloc_err}"), self.alloc),
        })
    }

    fn on_file_end(&mut self) -> Result<(), RemoteCheckoutError> {
        self.flush_pending_file()
    }

    fn on_symlink(&mut self, rel_path: &str, target: &str) -> Result<(), RemoteCheckoutError> {
        self.flush_pending_file()?;
        if let Some((parent, _)) = rel_path.rsplit_once('/') {
            ensure_dir_chain(self.cx, self.stage_dir, parent, self.alloc)?;
        }
        #[cfg(unix)]
        if !self.cx.is_simulated() {
            let abs_link = format_scratch(self.alloc, format_args!("{}/{rel_path}", self.abs_stage_dir));
            std::os::unix::fs::symlink(target, abs_link.0.as_str()).map_err(|io_err| {
                RemoteCheckoutError::Unpack {
                    sha: owned_str(self.sha_hex, self.alloc),
                    url: owned_str(self.url, self.alloc),
                    why: format_owned(
                        format_args!("creating symlink `{rel_path}` -> `{target}`: {io_err}"),
                        self.alloc,
                    ),
                }
            })?;
            return Ok(());
        }
        Err(RemoteCheckoutError::Unpack {
            sha: owned_str(self.sha_hex, self.alloc),
            url: owned_str(self.url, self.alloc),
            why: format_owned(
                format_args!("cannot materialize symlink `{rel_path}` -> `{target}` in this world"),
                self.alloc,
            ),
        })
    }

    fn finish(&mut self) -> Result<(), RemoteCheckoutError> {
        self.flush_pending_file()
    }

    fn flush_pending_file(&mut self) -> Result<(), RemoteCheckoutError> {
        let Some(rel_path) = self.pending_path.take() else {
            return Ok(());
        };
        let exec = self.pending_exec;
        self.pending_exec = false;

        let path = make_path(rel_path.0.as_str(), self.alloc)?;
        self.stage_dir
            .publish_unsynced(self.cx, &path, Content::bytes(self.buf.as_slice()), Unsynced::No)
            .map_err(|error| RemoteCheckoutError::Fs { path: owned_str(rel_path.0.as_str(), self.alloc), error })?;
        self.buf.clear();

        if exec && !self.cx.is_simulated() {
            #[cfg(unix)]
            {
                let abs_file = format_scratch(self.alloc, format_args!("{}/{}", self.abs_stage_dir, rel_path.0.as_str()));
                chmod_executable(abs_file.0.as_str(), self.sha_hex, self.url, self.alloc)?;
            }
        }
        Ok(())
    }
}

/// Marks `abs_path` executable (`0o755`) via safe `blaze_sys::posix` calls (`openat` + `fchmod`).
#[cfg(unix)]
fn chmod_executable(
    abs_path: &str,
    sha_hex: &str,
    url: &str,
    alloc: Alloc<'static>,
) -> Result<(), RemoteCheckoutError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::change_mode;

    let bytes = abs_path.as_bytes();
    let mut buf = [0u8; 4096];
    if bytes.len() >= buf.len() || bytes.contains(&0) {
        return Err(RemoteCheckoutError::Unpack {
            sha: owned_str(sha_hex, alloc),
            url: owned_str(url, alloc),
            why: format_owned(format_args!("chmod 0755 `{abs_path}`: path contains NUL or exceeds 4095 bytes"), alloc),
        });
    }
    let Some(dst) = buf.get_mut(..bytes.len()) else {
        return Err(RemoteCheckoutError::Unpack {
            sha: owned_str(sha_hex, alloc),
            url: owned_str(url, alloc),
            why: format_owned(format_args!("chmod 0755 `{abs_path}`: path buffer slice out of bounds"), alloc),
        });
    };
    dst.copy_from_slice(bytes);
    let Some(with_nul) = buf.get(..=bytes.len()) else {
        return Err(RemoteCheckoutError::Unpack {
            sha: owned_str(sha_hex, alloc),
            url: owned_str(url, alloc),
            why: format_owned(format_args!("chmod 0755 `{abs_path}`: NUL termination failed"), alloc),
        });
    };
    let Ok(cstr) = core::ffi::CStr::from_bytes_with_nul(with_nul) else {
        return Err(RemoteCheckoutError::Unpack {
            sha: owned_str(sha_hex, alloc),
            url: owned_str(url, alloc),
            why: format_owned(format_args!("chmod 0755 `{abs_path}`: invalid CStr"), alloc),
        });
    };
    let fd = openat(CWD, blaze_sys::Path::new(cstr), OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0)
        .map_err(|errno| RemoteCheckoutError::Unpack {
            sha: owned_str(sha_hex, alloc),
            url: owned_str(url, alloc),
            why: format_owned(format_args!("openat `{abs_path}` for chmod 0755 failed: {errno:?}"), alloc),
        })?;
    change_mode(fd.fd(), 0o755).map_err(|errno| RemoteCheckoutError::Unpack {
        sha: owned_str(sha_hex, alloc),
        url: owned_str(url, alloc),
        why: format_owned(format_args!("fchmod 0755 `{abs_path}` failed: {errno:?}"), alloc),
    })?;
    Ok(())
}

/// HTTP method dispatched by [`HttpClient`].
#[derive(Clone, Copy)]
enum HttpMethod {
    Get,
    Post,
}

/// Result of one single-try HTTPS request (D172).
#[cfg_attr(not(feature = "fetch"), expect(dead_code, reason = "without fetch, execute returns an error before constructing either reply"))]
enum HttpReply {
    // Keep the driver's buffer. Only the ref resolver needs a local copy.
    Response { status: u16, body: blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>> },
    TransportError { net: NetFailure, detail: Covariant<'static, CapString> },
}

/// Lazy single-client `blaze-http` handle created on the first network request (never on a
/// pinned-SHA CAS hit).
struct HttpClient<'a> {
    cert_file: Option<&'a str>,
    cert_dir: Option<&'a str>,
    alloc: Alloc<'static>,
    #[cfg(feature = "fetch")]
    shared: blaze_own::SharedAlloc<'static>,
    #[cfg(feature = "fetch")]
    http_handle: Option<blaze_http::driver::Handle>,
    #[cfg(feature = "fetch")]
    https_handle: Option<blaze_http::driver::Handle>,
    #[cfg(feature = "fetch")]
    next_key: u64,
}

impl<'a> HttpClient<'a> {
    fn new(cert_file: Option<&'a str>, cert_dir: Option<&'a str>, heap: &'static blaze_own::Heap) -> Self {
        Self {
            cert_file,
            cert_dir,
            alloc: heap.alloc(),
            #[cfg(feature = "fetch")]
            shared: heap.shared(),
            #[cfg(feature = "fetch")]
            http_handle: None,
            #[cfg(feature = "fetch")]
            https_handle: None,
            #[cfg(feature = "fetch")]
            next_key: 1,
        }
    }

    #[cfg(feature = "fetch")]
    fn ensure_handle(&mut self, url: &str) -> Result<&blaze_http::driver::Handle, RemoteCheckoutError> {
        let https = url.starts_with("https://");
        let slot = if https { &mut self.https_handle } else { &mut self.http_handle };
        if slot.is_none() {
            let tls = if https {
                let places = blaze_http::roots::Places {
                    cert_file: self.cert_file.map(std::ffi::OsStr::new),
                    cert_dir: self.cert_dir.map(std::ffi::OsStr::new),
                };
                blaze_http::roots::system(places, self.alloc).map_err(|tls_err| RemoteCheckoutError::Http {
                    url: owned_str(url, self.alloc),
                    why: format_owned(format_args!("HTTPS TLS roots setup failed: {tls_err}"), self.alloc),
                })?
            } else {
                blaze_http::roots::with_roots(blaze_http::roots::empty_roots()).map_err(|tls_err| {
                    RemoteCheckoutError::Http {
                        url: owned_str(url, self.alloc),
                        why: format_owned(format_args!("HTTP TLS config setup failed: {tls_err}"), self.alloc),
                    }
                })?
            };
            let config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls,
                user_agent: USER_AGENT,
                timeout: Duration::from_secs(60),
                alloc: self.shared,
            });
            let client = blaze_http::Client::new(config);
            let handle = blaze_http::driver::Handle::spawn(client, 4).map_err(|io_err| {
                RemoteCheckoutError::Http {
                    url: owned_str(url, self.alloc),
                    why: format_owned(format_args!("blaze-http driver thread failed to start: {io_err}"), self.alloc),
                }
            })?;
            *slot = Some(handle);
        }
        slot.as_ref().ok_or_else(|| RemoteCheckoutError::Http {
            url: owned_str(url, self.alloc),
            why: owned_str("blaze-http handle missing after initialization", self.alloc),
        })
    }

    #[cfg(feature = "fetch")]
    fn execute(
        &mut self,
        method: HttpMethod,
        url: &str,
        headers: &[(&str, &str)],
        body: &[u8],
        max_bytes: u64,
        https_only: bool,
    ) -> Result<HttpReply, RemoteCheckoutError> {
        use blaze_http::driver::Fetched;
        use blaze_http::{Request, mailbox};

        let within = Duration::from_nanos(FetchLimits::REAL.ask_ns);
        let key = self.next_key;
        self.next_key = self.next_key.wrapping_add(1);
        let shared = self.shared;

        let handle = self.ensure_handle(url)?;
        let (to, answers) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
        let mut req_headers = blaze_own::Vec::with_capacity_in(headers.len(), shared);
        for (k, v) in headers {
            req_headers.push((
                blaze_own::String::from_str_in(k, shared),
                blaze_own::String::from_str_in(v, shared),
            ));
        }
        let request = Request {
            method: match method {
                HttpMethod::Get => blaze_http::Method::Get,
                HttpMethod::Post => blaze_http::Method::Post,
            },
            url: blaze_own::String::from_str_in(url, shared),
            range: None,
            headers: req_headers,
            body: blaze_own::Vec::from_slice_in(body, shared),
            gzip: false,
            most: max_bytes,
            https_only,
        };
        handle.fetch(request, within, key, &to);
        drop(to);

        let wait = within.saturating_add(HTTP_WAIT_SLACK);
        match mailbox::answer("remote checkout HTTPS answer", &answers, wait) {
            Ok(Some((got_key, fetched))) if got_key == key => match fetched {
                Fetched::Answered { status, body, .. } => Ok(HttpReply::Response { status, body }),
                Fetched::Failed(err) => {
                    let net = crate::fetch::http_failure(&err.kind);
                    Ok(HttpReply::TransportError {
                        net,
                        detail: format_owned(format_args!("{err}"), self.alloc),
                    })
                }
                Fetched::TimedOut => Ok(HttpReply::TransportError {
                    net: NetFailure::Timeout,
                    detail: format_owned(format_args!("request timed out after {within:?}"), self.alloc),
                }),
            },
            Ok(Some((other_key, _))) => Err(RemoteCheckoutError::Http {
                url: owned_str(url, self.alloc),
                why: format_owned(
                    format_args!("unexpected HTTP response key {other_key} (expected {key})"),
                    self.alloc,
                ),
            }),
            Ok(None) => Ok(HttpReply::TransportError {
                net: NetFailure::Reset,
                detail: owned_str("blaze-http driver channel closed before answering", self.alloc),
            }),
            Err(unanswered) => Ok(HttpReply::TransportError {
                net: NetFailure::Timeout,
                detail: format_owned(format_args!("{unanswered}"), self.alloc),
            }),
        }
    }

    #[cfg(not(feature = "fetch"))]
    fn execute(
        &mut self,
        _method: HttpMethod,
        url: &str,
        _headers: &[(&str, &str)],
        _body: &[u8],
        _max_bytes: u64,
        _https_only: bool,
    ) -> Result<HttpReply, RemoteCheckoutError> {
        let _ = (self.cert_file, self.cert_dir);
        Err(RemoteCheckoutError::Http {
            url: owned_str(url, self.alloc),
            why: owned_str("blaze was built without the `fetch` (HTTPS/TLS) feature", self.alloc),
        })
    }
}

#[cfg(test)]
mod tests {
    use bstd::io::{Io, Limits, SimWorld};
    #[cfg(feature = "fetch")]
    use bstd::mem::Bytes;
    use bstd::mem::{TASK_FRAME, Tag};
    use bstd::test::BUDGET;

    #[cfg(feature = "fetch")]
    use super::Duration;
    use super::{
        COMPLETE_SENTINEL, CliError, Content, Durable, Frame, GitRequest, HttpClient, Path,
        REF_TTL_NS, REMOTE_CHECKOUTS, RemoteCheckoutError, RemoteResolveError, Unsynced,
        checkout_rel_dir, ensure_dir_chain, fetch_github_pack_v2_into_source_tree, format_owned,
        has_cached_source, make_path, map_resolve_error, owned_str, pack_leaf, parse_remote_spec,
        prepare_inner, publish_ref, read_ref, ref_record, stage_rel_dir, tree_leaf,
    };

    const SHA_40: &str = "0123456789abcdef0123456789abcdef01234567";
    const TEST_HOME: &str = "/h";

    #[test]
    fn ref_ttl_expires_without_sliding_and_offline_accepts_stale() {
        let sha = blaze_git::Oid::parse_hex(SHA_40.as_bytes()).unwrap_or_else(|| panic!("oid"));
        let id = blaze_ids::ContentId([1; 32]);
        let record = ref_record(id, 1, sha);
        assert_eq!(read_ref(id, &record, REF_TTL_NS, false), Ok(Some(sha)));
        assert_eq!(read_ref(id, &record, REF_TTL_NS + 1, false), Ok(None));
        assert_eq!(read_ref(id, &record, 0, false), Ok(None));
        assert_eq!(read_ref(id, &record, u64::MAX, true), Ok(Some(sha)));
        assert!(read_ref(id, &record[..27], u64::MAX, true).is_err());
        assert!(read_ref(blaze_ids::ContentId([2; 32]), &record, 1, true).is_err());
    }

    #[test]
    fn only_explicit_refresh_replaces_a_future_ref() {
        let alloc = blaze_own::testing::heap().alloc();
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).unwrap_or_else(|e| panic!("root cx: {e:?}"));
        let dir = io.need_fs().unwrap_or_else(|e| panic!("fs: {e:?}")).root();
        let id = blaze_ids::ContentId([1; 32]);
        let newest = blaze_git::Oid([2; 20]);
        let request = GitRequest { now: 1, ..GitRequest::default() };
        let path = Path::new(&std::format!("ref-{id:x}")).unwrap_or_else(|e| panic!("path: {e:?}"));
        publish_ref(&cx, &dir, id, GitRequest { now: 2, ..request }, newest, alloc).unwrap_or_else(|e| panic!("newer response: {e:?}"));
        publish_ref(&cx, &dir, id, request, blaze_git::Oid([1; 20]), alloc).unwrap_or_else(|e| panic!("late response: {e:?}"));
        let record = dir.map_read(&cx, &path).unwrap_or_else(|e| panic!("record: {e:?}"));
        assert_eq!(read_ref(id, record.bytes(), 2, false), Ok(Some(newest)));
        let refreshed = blaze_git::Oid([3; 20]);
        publish_ref(&cx, &dir, id, GitRequest { refresh: true, ..request }, refreshed, alloc).unwrap_or_else(|e| panic!("refresh: {e:?}"));
        let record = dir.map_read(&cx, &path).unwrap_or_else(|e| panic!("refreshed record: {e:?}"));
        assert_eq!(read_ref(id, record.bytes(), 1, false), Ok(Some(refreshed)));
    }

    #[test]
    fn offline_pack_requires_requested_commit_and_survives_atomic_replacement() {
        use blaze_git::ObjectKind;
        use blaze_git::pack_write::{PackWriteOpts, write_pack_from_store_planted};
        use blaze_git::storage::{MemStore, ObjectStore, Signature, TreeBuildEntry, encode_commit_into, encode_tree_into};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut store = MemStore::new(alloc);
        let blob = store.write_object(ObjectKind::Blob, b"fn main() {}").unwrap_or_else(|e| panic!("blob: {e:?}"));
        let mut scratch = with alloc = alloc { crate::guarded::Scratch::new() };
        let entries = [TreeBuildEntry { mode: 0o100755, name: b"main.rs", oid: blob }];
        with alloc = alloc { encode_tree_into(&entries, &mut scratch) }.unwrap_or_else(|e| panic!("tree: {e:?}"));
        let root = store.write_object(ObjectKind::Tree, scratch.as_slice()).unwrap_or_else(|e| panic!("root: {e:?}"));
        let author = Signature { name: "Blaze", email: "blaze@ix.dev", timestamp: 1, tz: "+0000" };
        with alloc = alloc { encode_commit_into(root, &[], author, author, "demo", &mut scratch); }
        let sha = store.write_object(ObjectKind::Commit, scratch.as_slice()).unwrap_or_else(|e| panic!("commit: {e:?}"));
        let mut pack = with alloc = alloc { crate::guarded::Scratch::new() };
        write_pack_from_store_planted(&store, &[sha, root, blob], PackWriteOpts::FAST, alloc, &mut pack, blaze_own::planted::NoPlant).unwrap_or_else(|e| panic!("pack: {e:?}"));

        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).unwrap_or_else(|e| panic!("root cx: {e:?}"));
        let dir = io.need_fs().unwrap_or_else(|e| panic!("fs: {e:?}")).root();
        let spec = parse_remote_spec("github:acme/demo").unwrap_or_else(|e| panic!("spec: {e:?}"));
        let load = |oid| {
            let mut http = HttpClient::new(None, None, heap);
            fetch_github_pack_v2_into_source_tree(&cx, &dir, &mut http, spec, oid, true, heap)
        };
        let path = |oid| make_path(pack_leaf(oid, alloc).as_str(), alloc).unwrap_or_else(|e| panic!("path: {e:?}"));
        assert!(!has_cached_source(&cx, &dir, sha, alloc).unwrap_or_else(|e| panic!("probe: {e:?}")));
        assert!(matches!(load(sha), Err(RemoteCheckoutError::Resolve { .. })));
        dir.publish_synced(&cx, &path(sha), Content::bytes(pack.as_slice())).unwrap_or_else(|e| panic!("publish: {e:?}"));
        assert!(has_cached_source(&cx, &dir, sha, alloc).unwrap_or_else(|e| panic!("hit: {e:?}")));
        drop(load(sha).unwrap_or_else(|e| panic!("verify and persist: {e:?}")));
        dir.remove(&cx, &path(sha), Durable::No).unwrap_or_else(|e| panic!("evict pack: {e:?}"));
        assert!(has_cached_source(&cx, &dir, sha, alloc).unwrap_or_else(|e| panic!("tree alone: {e:?}")));
        let tree = load(sha).unwrap_or_else(|e| panic!("warm offline hit without a PACK: {e:?}"));
        assert_eq!(tree.base_file_count(), 1);
        let anchor = std::format!("{REMOTE_CHECKOUTS}/pack-{sha}");
        ensure_dir_chain(&cx, &dir, &anchor, alloc).unwrap_or_else(|e| panic!("anchor: {e:?}"));
        let checkout = dir.subdir(&Path::new(&anchor).unwrap_or_else(|e| panic!("path: {e:?}")));
        assert!(checkout.own_entries(&cx).unwrap_or_else(|e| panic!("virtual: {e:?}")).is_empty());
        let residue = Path::new(".main.rs.0123456789abcdef.123.bstd-new").unwrap_or_else(|e| panic!("temporary path: {e:?}"));
        checkout.publish_synced(&cx, &residue, Content::bytes(b"partial")).unwrap_or_else(|e| panic!("interrupted write: {e:?}"));
        tree.prepare_native_inputs(&cx, &checkout, cx.frame()).unwrap_or_else(|e| panic!("physical inputs: {e:?}"));
        assert!(checkout.stat(&cx, &residue).unwrap_or_else(|e| panic!("check residue: {e:?}")).is_none());
        let source = Path::new("main.rs").unwrap_or_else(|e| panic!("path: {e:?}"));
        #[cfg(unix)]
        assert_eq!(checkout.look(&cx, &source).unwrap_or_else(|e| panic!("script mode: {e:?}")).mode & 0o111, 0o111);
        assert_eq!(checkout.map_read(&cx, &source).unwrap_or_else(|e| panic!("projected: {e:?}")).bytes(), b"fn main() {}");
        crate::print::ensure_checkout_ignore(&cx, &checkout).unwrap_or_else(|e| panic!("engine state between runs: {e:?}"));
        tree.prepare_native_inputs(&cx, &checkout, cx.frame()).unwrap_or_else(|e| panic!("verify existing: {e:?}"));
        checkout.remove(&cx, &source, Durable::No).unwrap_or_else(|e| panic!("simulate missing unsynced file: {e:?}"));
        tree.prepare_native_inputs(&cx, &checkout, cx.frame()).unwrap_or_else(|e| panic!("repopulate lost input: {e:?}"));
        assert_eq!(checkout.map_read(&cx, &source).unwrap_or_else(|e| panic!("restored: {e:?}")).bytes(), b"fn main() {}");
        checkout.publish_unsynced(&cx, &source, Content::bytes(b"fn evil() {}"), Unsynced::No).unwrap_or_else(|e| panic!("alter: {e:?}"));
        match tree.prepare_native_inputs(&cx, &checkout, cx.frame()) {
            Err(CliError::Changed { paths }) => assert!(paths.ends_with("main.rs"), "{paths}"),
            Err(other) => panic!("unexpected checkout refusal: {other}"),
            Ok(()) => panic!("accepted a changed native input"),
        }

        let other = blaze_git::Oid::parse_hex(SHA_40.as_bytes()).unwrap_or_else(|| panic!("other commit"));
        dir.publish_synced(&cx, &path(other), Content::bytes(pack.as_slice())).unwrap_or_else(|e| panic!("wrong pack: {e:?}"));
        assert!(matches!(load(other), Err(RemoteCheckoutError::Unpack { .. })));
        let record = make_path(tree_leaf(sha, alloc).as_str(), alloc).unwrap_or_else(|e| panic!("tree path: {e:?}"));
        let original = dir.map_read(&cx, &record).unwrap_or_else(|e| panic!("original tree: {e:?}"));
        dir.publish_synced(&cx, &record, Content::bytes(b"truncated")).unwrap_or_else(|e| panic!("damage tree: {e:?}"));
        let damaged = dir.map_read(&cx, &record).unwrap_or_else(|e| panic!("reader before repair: {e:?}"));
        assert!(matches!(load(sha), Err(RemoteCheckoutError::Resolve { .. })));
        dir.publish_synced(&cx, &path(sha), Content::bytes(pack.as_slice())).unwrap_or_else(|e| panic!("restore pack: {e:?}"));
        drop(load(sha).unwrap_or_else(|e| panic!("repair tree: {e:?}")));
        assert_eq!(damaged.bytes(), b"truncated");
        assert_eq!(dir.map_read(&cx, &record).unwrap_or_else(|e| panic!("repaired snapshot: {e:?}")).bytes(), original.bytes());
        let reader = dir.map_read(&cx, &path(sha)).unwrap_or_else(|e| panic!("first reader: {e:?}"));
        dir.publish_synced(&cx, &path(sha), Content::bytes(b"truncated")).unwrap_or_else(|e| panic!("replace: {e:?}"));
        assert_eq!(reader.bytes(), pack.as_slice());
        assert_eq!(load(sha).unwrap_or_else(|e| panic!("repaired tree: {e:?}")).base_file_count(), 1);
        dir.remove(&cx, &record, Durable::No).unwrap_or_else(|e| panic!("evict tree: {e:?}"));
        assert!(matches!(load(sha), Err(RemoteCheckoutError::Unpack { .. })));
    }

    #[test]
    fn offline_crate_resolution_stops_before_home_or_registry_access() {
        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).unwrap_or_else(|e| panic!("root cx: {e:?}"));
        let fs = io.need_fs().unwrap_or_else(|e| panic!("sim fs: {e:?}"));
        let err = io.need_err().unwrap_or_else(|e| panic!("sim err: {e:?}"));
        for raw in ["crate:demo", "crate:demo@1.2.3"] {
            let git = GitRequest { offline: true, ..GitRequest::default() };
            let result = prepare_inner(&cx, &fs, None, None, None, None, git, raw, &err, heap, cx.frame());
            assert!(matches!(result, Err(RemoteCheckoutError::Resolve { why, .. }) if why.as_str().contains("--offline")));
        }
    }

    #[test]
    fn checkout_rel_dir_formats_under_remote_checkouts() {
        let alloc = blaze_own::testing::heap().alloc();
        let rel = checkout_rel_dir(SHA_40, alloc);
        assert_eq!(rel.0.as_str(), std::format!("{}/{SHA_40}", blaze_paths::home::REMOTE_CHECKOUTS));
    }

    #[test]
    fn stage_rel_dir_formats_with_pid_and_seq() {
        let alloc = blaze_own::testing::heap().alloc();
        let rel = stage_rel_dir(SHA_40, 4242, 7, alloc);
        assert_eq!(
            rel.0.as_str(),
            std::format!("{}/.stage-{SHA_40}-4242-7", blaze_paths::home::REMOTE_CHECKOUTS)
        );
    }

    #[test]
    fn error_display_names_exact_spec_url_sha_and_path() {
        let alloc = blaze_own::testing::heap().alloc();

        let spec_err = RemoteCheckoutError::Spec {
            raw: owned_str("http://github.com/acme/demo", alloc),
            why: owned_str("plain http refused", alloc),
        };
        let s = format_owned(format_args!("{spec_err}"), alloc);
        assert!(s.as_str().contains("http://github.com/acme/demo"), "{s}");
        assert!(s.as_str().contains("plain http refused"), "{s}");

        let no_home = RemoteCheckoutError::NoHome {
            home: None,
            why: owned_str("HOME unset", alloc),
        };
        let s = format_owned(format_args!("{no_home}"), alloc);
        assert!(s.as_str().contains("HOME"), "{s}");
        assert!(s.as_str().contains(REMOTE_CHECKOUTS), "{s}");

        let bad_home = RemoteCheckoutError::NoHome {
            home: Some(owned_str("relative/home", alloc)),
            why: owned_str("not an absolute path", alloc),
        };
        let s = format_owned(format_args!("{bad_home}"), alloc);
        assert!(s.as_str().contains("relative/home"), "{s}");
        assert!(s.as_str().contains(REMOTE_CHECKOUTS), "{s}");

        let http_err = RemoteCheckoutError::Http {
            url: owned_str("https://codeload.github.com/acme/demo/tar.gz/deadbeef", alloc),
            why: owned_str("GitHub returned HTTP status 404", alloc),
        };
        let s = format_owned(format_args!("{http_err}"), alloc);
        assert!(s.as_str().contains("https://codeload.github.com/acme/demo/tar.gz/deadbeef"), "{s}");
        assert!(s.as_str().contains("404"), "{s}");

        let resolve_err = RemoteCheckoutError::Resolve {
            raw: owned_str("github:acme/demo@nonexistent", alloc),
            why: owned_str("requested git ref was not found", alloc),
        };
        let s = format_owned(format_args!("{resolve_err}"), alloc);
        assert!(s.as_str().contains("github:acme/demo@nonexistent"), "{s}");
        assert!(s.as_str().contains("not found"), "{s}");

        let unpack_err = RemoteCheckoutError::Unpack {
            sha: owned_str(SHA_40, alloc),
            url: owned_str("https://codeload.github.com/acme/demo/tar.gz/0123", alloc),
            why: owned_str("corrupt gzip trailer", alloc),
        };
        let s = format_owned(format_args!("{unpack_err}"), alloc);
        assert!(s.as_str().contains(SHA_40), "{s}");
        assert!(s.as_str().contains("https://codeload.github.com/acme/demo/tar.gz/0123"), "{s}");
        assert!(s.as_str().contains("corrupt gzip trailer"), "{s}");

        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).unwrap_or_else(|e| panic!("root cx: {e:?}"));
        let fs_err_inner = io
            .need_fs()
            .unwrap_or_else(|e| panic!("sim fs: {e:?}"))
            .root()
            .open_read(&cx, &Path::new("missing/file.rs").unwrap_or_else(|e| panic!("valid path: {e:?}")))
            .expect_err("missing file must error");
        let sample_path = std::format!("{}/0123/Cargo.toml", blaze_paths::home::REMOTE_CHECKOUTS);
        let fs_err = RemoteCheckoutError::Fs {
            path: owned_str(sample_path.as_str(), alloc),
            error: fs_err_inner,
        };
        let s = format_owned(format_args!("{fs_err}"), alloc);
        assert!(s.as_str().contains(sample_path.as_str()), "{s}");

        let path_err = RemoteCheckoutError::Path {
            raw: owned_str("../escape", alloc),
            error: Path::new("../escape").expect_err(".. must be rejected"),
        };
        let s = format_owned(format_args!("{path_err}"), alloc);
        assert!(s.as_str().contains("../escape"), "{s}");
    }

    #[test]
    fn legacy_github_sentinel_cannot_replace_verified_pack() {
        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).unwrap_or_else(|e| panic!("root cx: {e:?}"));
        let fs = io.need_fs().unwrap_or_else(|e| panic!("sim fs: {e:?}"));
        let err = io.need_err().unwrap_or_else(|e| panic!("sim err: {e:?}"));
        let frame = Frame::new(Tag::Other).unwrap_or_else(|e| panic!("frame: {e:?}"));

        // Pre-populate `<home>/.blaze/remote-checkouts/<SHA_40>/Cargo.toml` and sentinel.
        let checkouts = fs
            .home(&cx, TEST_HOME, &Path::new(REMOTE_CHECKOUTS).unwrap_or_else(|e| panic!("checkouts path: {e:?}")))
            .unwrap_or_else(|e| panic!("open sim checkouts dir: {e:?}"));
        let sha_dir = checkouts.subdir(&Path::new(SHA_40).unwrap_or_else(|e| panic!("sha path: {e:?}")));
        let manifest = b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        sha_dir
            .publish_unsynced(&cx, &Path::new("Cargo.toml").unwrap_or_else(|e| panic!("manifest: {e:?}")), Content::bytes(manifest), Unsynced::No)
            .unwrap_or_else(|e| panic!("write manifest: {e:?}"));
        sha_dir
            .publish_unsynced(
                &cx,
                &Path::new(COMPLETE_SENTINEL).unwrap_or_else(|e| panic!("sentinel: {e:?}")),
                Content::bytes(SHA_40.as_bytes()),
                Unsynced::No,
            )
            .unwrap_or_else(|e| panic!("write sentinel: {e:?}"));

        let spec_raw = blaze_own::text::format(&frame, core::format_args!("github:acme/demo@{SHA_40}"));
        let located = prepare_inner(
            &cx,
            &fs,
            Some(HomeRoot::UserHome(TEST_HOME)),
            None,
            None,
            None,
            GitRequest { offline: true, ..GitRequest::default() },
            spec_raw.as_str(),
            &err,
            heap,
            &frame,
        );
        assert!(matches!(located, Err(RemoteCheckoutError::Resolve { .. })));

        // Missing HOME fails cleanly before any network activity.
        let missing_home = prepare_inner(&cx, &fs, None, None, None, None, GitRequest::default(), spec_raw.as_str(), &err, heap, &frame);
        assert!(matches!(missing_home, Err(RemoteCheckoutError::NoHome { home: None, .. })));

        // Plain HTTP spec is refused at parse time.
        let plain_http = prepare_inner(
            &cx,
            &fs,
            Some(HomeRoot::UserHome(TEST_HOME)),
            None,
            None,
            None,
            GitRequest::default(),
            "http://github.com/acme/demo",
            &err,
            heap,
            &frame,
        );
        assert!(matches!(plain_http, Err(RemoteCheckoutError::Spec { .. })));

        // Invalid crate spec is refused at parse time before any network activity.
        let bad_crate = prepare_inner(
            &cx,
            &fs,
            Some(HomeRoot::UserHome(TEST_HOME)),
            None,
            None,
            None,
            GitRequest::default(),
            "crate:ripgrep@not-semver",
            &err,
            heap,
            &frame,
        );
        assert!(matches!(bad_crate, Err(RemoteCheckoutError::Spec { .. })));
    }

    #[test]
    fn github_401_on_upload_pack_includes_helpful_repo_or_token_hint() {
        let alloc = blaze_own::testing::heap().alloc();
        let url = "https://github.com/ripgrep/ripgrep.git/git-upload-pack";
        let err = map_resolve_error(
            RemoteResolveError::HttpStatus { status: 401 },
            "github:ripgrep/ripgrep",
            url,
            alloc,
        );
        let rendered = format_owned(format_args!("{err}"), alloc);
        assert!(
            rendered.contains("401")
                && rendered.contains("repository not found or private — check owner/repo or set GITHUB_TOKEN"),
            "expected helpful 401 hint, got: {rendered}"
        );
    }

    #[cfg(feature = "fetch")]
    #[test]
    fn crate_spec_loopback_http_e2e_resolves_verifies_sha256_unpacks_and_hits_cas() {
        use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        use std::io::{Read as _, Write as _};
        use std::net::{TcpListener, TcpStream};
        use std::sync::Arc;

        fn crc32_ieee(bytes: &[u8]) -> u32 {
            let mut crc = 0xffff_ffffu32;
            for &b in bytes {
                crc ^= u32::from(b);
                for _ in 0..8 {
                    let mask = (crc & 1).wrapping_neg();
                    crc = (crc >> 1) ^ (0xedb8_8320 & mask);
                }
            }
            !crc
        }

        fn make_tar_gz(files: &[(&str, &[u8])]) -> std::vec::Vec<u8> {
            let mut tar = std::vec::Vec::new();
            for &(path, data) in files {
                let mut hdr = [0u8; 512];
                let pbytes = path.as_bytes();
                hdr[..pbytes.len()].copy_from_slice(pbytes);
                hdr[100..108].copy_from_slice(b"0000644\0");
                hdr[108..116].copy_from_slice(b"0000000\0");
                hdr[116..124].copy_from_slice(b"0000000\0");
                let size_oct = std::format!("{:011o}\0", data.len());
                hdr[124..136].copy_from_slice(size_oct.as_bytes());
                hdr[136..148].copy_from_slice(b"00000000000\0");
                hdr[148..156].copy_from_slice(b"        ");
                hdr[156] = b'0';
                hdr[257..263].copy_from_slice(b"ustar\0");
                hdr[263..265].copy_from_slice(b"00");
                let csum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
                let csum_oct = std::format!("{csum:06o}\0 ");
                hdr[148..156].copy_from_slice(csum_oct.as_bytes());
                tar.extend_from_slice(&hdr);
                tar.extend_from_slice(data);
                let pad = (512 - (data.len() % 512)) % 512;
                tar.resize(tar.len() + pad, 0);
            }
            tar.resize(tar.len() + 1024, 0);

            // RFC 1952 gzip with uncompressed (stored) DEFLATE blocks.
            let mut gz = std::vec::Vec::with_capacity(tar.len() + 64);
            gz.extend_from_slice(&[0x1f, 0x8b, 0x08, 0x00, 0, 0, 0, 0, 0x00, 0x03]);
            let mut pos = 0usize;
            loop {
                let remaining = tar.len() - pos;
                let chunk = remaining.min(65_535);
                let is_final = pos + chunk == tar.len();
                gz.push(if is_final { 0x01 } else { 0x00 });
                let len16 = u16::try_from(chunk).unwrap_or_else(|e| panic!("chunk <= 65535: {e:?}"));
                gz.extend_from_slice(&len16.to_le_bytes());
                gz.extend_from_slice(&(!len16).to_le_bytes());
                gz.extend_from_slice(&tar[pos..pos + chunk]);
                pos += chunk;
                if is_final {
                    break;
                }
            }
            gz.extend_from_slice(&crc32_ieee(&tar).to_le_bytes());
            gz.extend_from_slice(&u32::try_from(tar.len()).unwrap_or_else(|e| panic!("tar len u32: {e:?}")).to_le_bytes());
            gz
        }

        let manifest = b"[package]\nname = \"mini-cli\"\nversion = \"1.2.3\"\nedition = \"2024\"\n";
        let main_rs = b"fn main() {}\n";
        let crate_bytes = make_tar_gz(&[
            ("mini-cli-1.2.3/Cargo.toml", manifest),
            ("mini-cli-1.2.3/src/main.rs", main_rs),
        ]);
        let hashed = blaze_fetch::digest::Hashed::of(blaze_fetch::digest::Algo::Sha256, &crate_bytes);
        let mut sha256 = [0u8; 32];
        sha256.copy_from_slice(hashed.digest.bytes());
        let mut hex_buf = [0u8; 64];
        let sha_hex = blaze_hex::encode_array_str::<32, 64>(&sha256, &mut hex_buf).to_owned();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap_or_else(|e| panic!("bind loopback: {e:?}"));
        let port = listener.local_addr().unwrap_or_else(|e| panic!("addr: {e:?}")).port();
        let base_url = std::format!("http://127.0.0.1:{port}");
        let index_body = std::format!(
            "{{\"name\":\"mini-cli\",\"vers\":\"1.2.3\",\"deps\":[],\"cksum\":\"{sha_hex}\",\"features\":{{}},\"yanked\":false}}\n"
        )
        .into_bytes();
        let cfg_body = std::format!(
            "{{\"dl\":\"http://127.0.0.1:{port}/dl/{{crate}}/{{version}}.crate\"}}"
        )
        .into_bytes();

        let stop = Arc::new(AtomicBool::new(false));
        let dl_hits = Arc::new(AtomicUsize::new(0));
        let stop_srv = Arc::clone(&stop);
        let dl_hits_srv = Arc::clone(&dl_hits);
        let crate_bytes_srv = crate_bytes.clone();

        let srv = std::thread::spawn(move || {
            for stream_res in listener.incoming() {
                if stop_srv.load(Ordering::Acquire) {
                    break;
                }
                let Ok(mut stream) = stream_res else { break };
                let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                let mut req = [0u8; 4096];
                let Ok(n) = stream.read(&mut req) else { continue };
                if n == 0 {
                    continue;
                }
                let Ok(head) = core::str::from_utf8(&req[..n]) else { continue };
                let Some(path) = head.lines().next().and_then(|l| l.split(' ').nth(1)) else { continue };
                let (status, body): (&str, &[u8]) = match path {
                    "/mi/ni/mini-cli" => ("200 OK", index_body.as_slice()),
                    "/config.json" => ("200 OK", cfg_body.as_slice()),
                    "/dl/mini-cli/1.2.3.crate" => {
                        dl_hits_srv.fetch_add(1, Ordering::Relaxed);
                        ("200 OK", crate_bytes_srv.as_slice())
                    }
                    _ => ("404 Not Found", &[]),
                };
                let reply = std::format!(
                    "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    body.len()
                );
                let _ = stream.write_all(reply.as_bytes());
                let _ = stream.write_all(body);
                let _ = stream.flush();
            }
        });

        let home_dir = std::path::PathBuf::from(std::format!("/tmp/blaze-e2e-crate-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&home_dir);
        std::fs::create_dir_all(&home_dir).unwrap_or_else(|e| panic!("create crate e2e home: {e:?}"));
        let home_str = home_dir.to_str().unwrap_or_else(|| panic!("utf8 home"));

        let heap = blaze_own::testing::heap();
        let io = bstd::test::native(home_dir.as_path()).unwrap_or_else(|e| panic!("native io: {e:?}"));
        let cx = io
            .cx(Duration::from_secs(180), TASK_FRAME)
            .unwrap_or_else(|e| panic!("native cx: {e:?}"));
        let fs = io.need_fs().unwrap_or_else(|e| panic!("native fs: {e:?}"));
        let err = io.need_err().unwrap_or_else(|e| panic!("native err: {e:?}"));
        let frame = Frame::new(Tag::Other).unwrap_or_else(|e| panic!("frame: {e:?}"));

        // 1st run: resolves latest 1.2.3 from sparse index, downloads .crate, verifies SHA-256,
        // unpacks into `<home>/.blaze/remote-checkouts/crate-mini-cli-1.2.3-<sha>`, writes sentinel!
        let located = prepare_inner(
            &cx,
            &fs,
            Some(HomeRoot::UserHome(home_str)),
            None,
            None,
            Some(base_url.as_str()),
            GitRequest::default(),
            "crate:mini-cli",
            &err,
            heap,
            &frame,
        )
        .unwrap_or_else(|e| panic!("crate:mini-cli loopback checkout must succeed: {e:?}"));
        assert_eq!(dl_hits.load(Ordering::Relaxed), 1);
        assert!(located.at.contains(&std::format!("crate-mini-cli-1.2.3-{sha_hex}")), "{}", located.at);

        let mut got_manifest = Bytes::new_in(&frame, "read unpacked Cargo.toml");
        located
            .root
            .read_all(&cx, &Path::new("Cargo.toml").unwrap_or_else(|e| panic!("p: {e:?}")), &mut got_manifest)
            .unwrap_or_else(|e| panic!("read Cargo.toml: {e:?}"));
        assert_eq!(got_manifest.as_slice(), manifest);
        assert!(
            located
                .root
                .stat(&cx, &Path::new(COMPLETE_SENTINEL).unwrap_or_else(|e| panic!("sentinel: {e:?}")))
                .unwrap_or_else(|e| panic!("stat sentinel: {e:?}"))
                .is_some(),
            "complete sentinel must exist for fail-closed remote sandbox"
        );

        // 2nd run: hits `<home>/.blaze/remote-checkouts/crate-mini-cli-1.2.3-<sha>` with 0 tarball downloads!
        let _located2 = prepare_inner(
            &cx,
            &fs,
            Some(HomeRoot::UserHome(home_str)),
            None,
            None,
            Some(base_url.as_str()),
            GitRequest::default(),
            "crate:mini-cli@1.2.3",
            &err,
            heap,
            &frame,
        )
        .unwrap_or_else(|e| panic!("2nd run hits CAS without re-downloading: {e:?}"));
        assert_eq!(dl_hits.load(Ordering::Relaxed), 1, "2nd run must not re-download .crate");

        stop.store(true, Ordering::Release);
        let _ = TcpStream::connect(std::format!("127.0.0.1:{port}"));
        let _ = srv.join();
        let _ = std::fs::remove_dir_all(&home_dir);
    }
}
