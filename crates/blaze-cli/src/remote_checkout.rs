//! Remote GitHub repository checkout cache (`blaze run github:owner/repo`,
//! `blaze check https://github.com/owner/repo@rev`, `blaze test ...`).
//!
//! Resolves a remote GitHub target through [`blaze_fetch::github::RemoteResolveMachine`] over
//! `blaze-http` (HTTPS only, bounded deadline [`blaze_fetch::Limits::REAL`]`::ask_ns`, single try
//! per D172), checks the machine-wide content-addressed checkout cache at
//! `<home>/.blaze/v2/remote-checkouts/<40-hex-sha>` before downloading, and on a miss unpacks the
//! codeload tarball into a process-unique staging directory, writes [`COMPLETE_SENTINEL`], and
//! atomically renames it into place.
//!
//! Every failure returns a typed [`RemoteCheckoutError`] naming the exact specifier, URL, SHA, or
//! path (rule 19, zero silent fallbacks).

use core::fmt::{self, Write as _};
use core::sync::atomic::{AtomicU64, Ordering};
#[cfg(feature = "fetch")]
use core::time::Duration;

use blaze_fetch::github::{
    RemoteEffect, RemoteEvent, RemoteResolveError, RemoteResolveMachine, RemoteRev,
    parse_remote_spec,
};
use blaze_fetch::unpack::{
    Limits as UnpackLimits, TarGzError, TarGzEvent, stream_tar_gz_strip_first,
};
#[cfg(feature = "fetch")]
use blaze_fetch::Limits as FetchLimits;
use blaze_fetch::NetFailure;
use blaze_own::{AString, AVec, Alloc, Erased};
use blaze_text::Writes as _;
use bstd::cx::Cx;
use bstd::fs::{Content, Dir, Durable, EntryKind, Fs, FsError, FsKind, ReadWrite, Unsynced};
use bstd::mem::Frame;
use bstd::out::Out;
use bstd::path::{Path, PathError};

use crate::CliError;
use crate::run_package::Located;

/// Machine-wide cache of content-addressed remote repository checkouts, beneath the user's home
/// (`<home>/.blaze/v2/remote-checkouts/<40-hex-commit-sha>`).
pub(crate) const REMOTE_CHECKOUTS: &str = blaze_paths::home::REMOTE_CHECKOUTS;

/// Sentinel file written into a staged checkout directory only after every entry in the tarball
/// has been unpacked cleanly; its presence under `<sha>/` proves a complete, reusable checkout.
pub(crate) const COMPLETE_SENTINEL: &str = ".blaze-remote-complete";

/// User-Agent header sent on GitHub git smart-HTTP and codeload requests.
#[cfg(feature = "fetch")]
const USER_AGENT: &str = concat!("blaze/", env!("CARGO_PKG_VERSION"));

/// Maximum state-machine transitions for [`RemoteResolveMachine`] (Init -> Advert -> LsRefs ->
/// CheckCas -> DownloadTarball -> Done; rule 18).
const RESOLVE_STEPS_MOST: usize = 8;

/// Maximum directory depth walked when cleaning up a failed or raced staging directory (rule 18).
const STAGE_REMOVE_DEPTH_MOST: u32 = 64;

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
    Spec { raw: AString<'static>, why: AString<'static> },
    /// `HOME` was not set or could not be opened as a second filesystem tree (`Fs::home`).
    NoHome { home: Option<AString<'static>>, why: AString<'static> },
    /// HTTPS client setup or an HTTP/HTTPS request failed (TLS, driver, timeout, non-200 status,
    /// response over limit, or blaze built without the `fetch` feature).
    Http { url: AString<'static>, why: AString<'static> },
    /// `RemoteResolveMachine` could not resolve the ref to a 40-hex commit SHA or exceeded its
    /// step bound.
    Resolve { raw: AString<'static>, why: AString<'static> },
    /// Tarball decompression, path validation, permission preservation, or extraction failed.
    Unpack { sha: AString<'static>, url: AString<'static>, why: AString<'static> },
    /// A filesystem operation on the remote checkout cache or staging directory failed.
    Fs { path: AString<'static>, error: FsError },
    /// A relative path inside the remote checkout cache or tarball was invalid.
    Path { raw: AString<'static>, error: PathError },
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
            RemoteCheckoutError::Path { raw, error } => {
                write!(f, "remote checkout: invalid path `{}`: {error} (remote_checkout.rs)", raw.as_str())
            }
        }
    }
}

impl core::error::Error for RemoteCheckoutError {}

/// Pure path helper returning `.blaze/v2/remote-checkouts/<40-hex>` in `alloc`.
pub(crate) fn checkout_rel_dir<'a>(sha_hex: &str, alloc: Alloc<'a>) -> AString<'a> {
    let mut out = AString::with_capacity_in(REMOTE_CHECKOUTS.len() + 1 + sha_hex.len(), alloc);
    out.push_str(REMOTE_CHECKOUTS);
    out.push('/');
    out.push_str(sha_hex);
    out
}

/// Pure path helper returning `.blaze/v2/remote-checkouts/.stage-<40-hex>-<pid>-<seq>` in `alloc`.
pub(crate) fn stage_rel_dir<'a>(sha_hex: &str, pid: u32, seq: u64, alloc: Alloc<'a>) -> AString<'a> {
    let mut out = AString::with_capacity_in(REMOTE_CHECKOUTS.len() + 8 + sha_hex.len() + 32, alloc);
    let _ = write!(out, "{REMOTE_CHECKOUTS}/.stage-{sha_hex}-{pid}-{seq}");
    out
}

/// Returns the leaf directory name `.stage-<sha_hex>-<pid>-<seq>` beneath [`REMOTE_CHECKOUTS`].
fn stage_leaf_name<'a>(sha_hex: &str, pid: u32, seq: u64, alloc: Alloc<'a>) -> AString<'a> {
    let mut out = AString::with_capacity_in(8 + sha_hex.len() + 32, alloc);
    let _ = write!(out, ".stage-{sha_hex}-{pid}-{seq}");
    out
}

/// Abbreviated 12-character commit SHA for stderr resolution notes.
fn short_sha(sha_hex: &str) -> &str {
    sha_hex.get(..12).unwrap_or(sha_hex)
}

fn owned_str(text: &str, alloc: Alloc<'static>) -> AString<'static> {
    let mut out = AString::with_capacity_in(text.len(), alloc);
    out.push_str(text);
    out
}

fn format_owned(args: fmt::Arguments<'_>, alloc: Alloc<'static>) -> AString<'static> {
    let mut out = AString::new_in(alloc);
    let _ = fmt::write(&mut out, args);
    out
}

fn make_path(raw: &str, alloc: Alloc<'static>) -> Result<Path, RemoteCheckoutError> {
    Path::new(raw).map_err(|error| RemoteCheckoutError::Path { raw: owned_str(raw, alloc), error })
}

/// Resolves a remote GitHub specifier (`github:owner/repo[@rev]`,
/// `https://github.com/owner/repo[/tree/<ref>|/commit/<40-hex>]`), ensures its immutable commit
/// checkout exists under `<home>/.blaze/v2/remote-checkouts/<40-hex>`, and returns a [`Located`]
/// workspace root ready for `blaze run`, `blaze check`, or `blaze test`.
#[expect(clippy::too_many_arguments, reason = "explicit capability arguments handed down from main.rs (rule 75)")]
pub(crate) fn prepare<'f>(
    cx: &Cx,
    fs: &Fs,
    home_var: Option<&str>,
    cert_file: Option<&str>,
    cert_dir: Option<&str>,
    raw: &str,
    err: &Out,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<Located<'f>, CliError> {
    prepare_inner(cx, fs, home_var, cert_file, cert_dir, raw, err, heap, frame)
        .map_err(|error| CliError::RemoteCheckout(blaze_own::Box::new_in(error, heap.alloc())))
}

/// Typed implementation of [`prepare`], returning [`RemoteCheckoutError`] directly for unit tests.
#[expect(clippy::too_many_arguments, reason = "explicit capability arguments handed down from main.rs (rule 75)")]
pub(crate) fn prepare_inner<'f>(
    cx: &Cx,
    fs: &Fs,
    home_var: Option<&str>,
    cert_file: Option<&str>,
    cert_dir: Option<&str>,
    raw: &str,
    err: &Out,
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
) -> Result<Located<'f>, RemoteCheckoutError> {
    let alloc = heap.alloc();

    let spec = parse_remote_spec(raw).map_err(|spec_err| RemoteCheckoutError::Spec {
        raw: owned_str(raw, alloc),
        why: format_owned(format_args!("{spec_err}"), alloc),
    })?;
    let is_floating = !matches!(spec.rev, RemoteRev::Commit(_));

    // Validate and open `<home>/.blaze/v2/remote-checkouts` before opening any network socket.
    let home = home_var.ok_or_else(|| RemoteCheckoutError::NoHome {
        home: None,
        why: owned_str("set HOME to use remote GitHub checkouts", alloc),
    })?;
    let checkouts_path = make_path(REMOTE_CHECKOUTS, alloc)?;
    let checkouts_dir = fs.home(cx, home, &checkouts_path).map_err(|home_err| {
        RemoteCheckoutError::NoHome {
            home: Some(owned_str(home, alloc)),
            why: format_owned(format_args!("{home_err}"), alloc),
        }
    })?;

    // Drive `RemoteResolveMachine` with lazy HTTPS setup: a pinned-SHA CAS hit never touches TLS
    // or spawns the HTTP driver thread.
    let mut http = HttpClient::new(cert_file, cert_dir, heap);
    let mut machine = RemoteResolveMachine::new(spec, alloc);
    let mut effect = machine.start().map_err(|resolve_err| RemoteCheckoutError::Resolve {
        raw: owned_str(raw, alloc),
        why: format_owned(format_args!("{resolve_err}"), alloc),
    })?;

    let mut last_url = AString::new_in(alloc);
    let mut printed_resolution = false;
    let mut resolved = None;

    for _ in 0..RESOLVE_STEPS_MOST {
        let next_event = match effect {
            RemoteEffect::HttpGet { url, headers, max_bytes } => {
                last_url.clear();
                last_url.push_str(url.as_str());
                match http.execute(HttpMethod::Get, url.as_str(), headers, &[], max_bytes)? {
                    HttpReply::Response { status, body } => {
                        RemoteEvent::HttpResponse { status, body }
                    }
                    HttpReply::TransportError { net, detail } => {
                        // Feed transport error into the machine so its state transitions to Failed,
                        // then surface the full URL + detailed error to the caller.
                        let _ = machine.step(RemoteEvent::HttpError(net));
                        return Err(RemoteCheckoutError::Http { url: owned_str(url.as_str(), alloc), why: detail });
                    }
                }
            }
            RemoteEffect::HttpPost { url, headers, body, max_bytes } => {
                last_url.clear();
                last_url.push_str(url.as_str());
                match http.execute(HttpMethod::Post, url.as_str(), headers, body.as_slice(), max_bytes)? {
                    HttpReply::Response { status, body } => {
                        RemoteEvent::HttpResponse { status, body }
                    }
                    HttpReply::TransportError { net, detail } => {
                        let _ = machine.step(RemoteEvent::HttpError(net));
                        return Err(RemoteCheckoutError::Http { url: owned_str(url.as_str(), alloc), why: detail });
                    }
                }
            }
            RemoteEffect::CheckCas { sha } => {
                let hex_bytes = sha.hex();
                let sha_hex = core::str::from_utf8(&hex_bytes).unwrap_or("");
                if is_floating && !printed_resolution {
                    err.line(cx, format_args!("resolved {raw} -> {}", short_sha(sha_hex)))
                        .map_err(|out_err| RemoteCheckoutError::Resolve {
                            raw: owned_str(raw, alloc),
                            why: format_owned(format_args!("writing resolution note to stderr: {out_err}"), alloc),
                        })?;
                    printed_resolution = true;
                }
                let hit = has_complete_checkout(cx, &checkouts_dir, sha_hex, alloc)?;
                RemoteEvent::CasResult { hit }
            }
            RemoteEffect::Done { sha, tarball } => {
                resolved = Some((sha, tarball));
                break;
            }
        };

        effect = machine.step(next_event).map_err(|resolve_err| {
            map_resolve_error(resolve_err, raw, last_url.as_str(), alloc)
        })?;
    }

    let Some((sha, tarball)) = resolved else {
        return Err(RemoteCheckoutError::Resolve {
            raw: owned_str(raw, alloc),
            why: format_owned(
                format_args!("resolution machine did not finish within {RESOLVE_STEPS_MOST} steps (rule 18)"),
                alloc,
            ),
        });
    };

    let hex_bytes = sha.hex();
    let sha_hex = core::str::from_utf8(&hex_bytes).unwrap_or("");
    let checkout_rel = checkout_rel_dir(sha_hex, alloc);

    if let Some(archive) = tarball {
        let download_url = if last_url.is_empty() {
            blaze_fetch::github::tarball_url(spec, sha, alloc).unwrap_or_else(|_| owned_str(raw, alloc))
        } else {
            owned_str(last_url.as_str(), alloc)
        };
        materialize_tarball(
            cx,
            &checkouts_dir,
            home,
            sha_hex,
            download_url.as_str(),
            archive.as_slice(),
            alloc,
            frame,
        )?;
    }

    open_located(cx, fs, home, checkout_rel.as_str(), alloc, frame)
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
        other => RemoteCheckoutError::Resolve {
            raw: owned_str(raw, alloc),
            why: format_owned(format_args!("{other}"), alloc),
        },
    }
}

/// Returns `true` when `<sha_hex>/.blaze-remote-complete` exists as a regular file beneath
/// `checkouts_dir`.
fn has_complete_checkout(
    cx: &Cx,
    checkouts_dir: &Dir<ReadWrite>,
    sha_hex: &str,
    alloc: Alloc<'static>,
) -> Result<bool, RemoteCheckoutError> {
    let mut sentinel_rel = AString::with_capacity_in(sha_hex.len() + 1 + COMPLETE_SENTINEL.len(), alloc);
    sentinel_rel.push_str(sha_hex);
    sentinel_rel.push('/');
    sentinel_rel.push_str(COMPLETE_SENTINEL);
    let sentinel_path = make_path(sentinel_rel.as_str(), alloc)?;
    match checkouts_dir.stat(cx, &sentinel_path) {
        Ok(Some(meta)) => Ok(!meta.dir),
        Ok(None) => Ok(false),
        Err(error) if matches!(error.kind, FsKind::NotFound | FsKind::NotADirectory) => Ok(false),
        Err(error) => Err(RemoteCheckoutError::Fs { path: sentinel_rel, error }),
    }
}

/// Opens `<home>/<checkout_rel>` through `fs.home` and returns its [`Located`] handle.
fn open_located<'f>(
    cx: &Cx,
    fs: &Fs,
    home: &str,
    checkout_rel: &str,
    alloc: Alloc<'static>,
    frame: &'f Frame,
) -> Result<Located<'f>, RemoteCheckoutError> {
    let rel_path = make_path(checkout_rel, alloc)?;
    let root = fs.home(cx, home, &rel_path).map_err(|home_err| RemoteCheckoutError::NoHome {
        home: Some(owned_str(home, alloc)),
        why: format_owned(format_args!("opening `{checkout_rel}`: {home_err}"), alloc),
    })?;
    let abs_at = bstd::mem::format_in!(frame, "{}/{}", home.trim_end_matches('/'), checkout_rel);
    let at = crate::work::held_str(abs_at.as_str(), frame);
    Ok(Located { root, at, member: "" })
}

/// Unpacks `archive` into a fresh `.stage-<sha>-<pid>-<seq>` directory, writes
/// [`COMPLETE_SENTINEL`], and atomically renames the stage directory onto `<sha>`, resolving a
/// concurrent winner by removing the stage directory when `<sha>/.blaze-remote-complete` already
/// exists.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and identity fields for staging")]
fn materialize_tarball(
    cx: &Cx,
    checkouts_dir: &Dir<ReadWrite>,
    home: &str,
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
    let stage_leaf_path = make_path(stage_leaf.as_str(), alloc)?;
    let stage_rel = stage_rel_dir(sha_hex, pid, seq, alloc);

    checkouts_dir
        .make_dir(cx, &stage_leaf_path, Durable::No)
        .map_err(|error| RemoteCheckoutError::Fs { path: owned_str(stage_rel.as_str(), alloc), error })?;

    let stage_dir = checkouts_dir.subdir(&stage_leaf_path);
    let abs_stage = bstd::mem::format_in!(frame, "{}/{}", home.trim_end_matches('/'), stage_rel.as_str());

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
        let _ = remove_dir_tree(cx, checkouts_dir, &stage_leaf_path, 0);
        return Err(err);
    }

    // Write the completion sentinel LAST inside the stage directory before atomic publication.
    let sentinel_path = make_path(COMPLETE_SENTINEL, alloc)?;
    let mut sentinel_body = AString::with_capacity_in(sha_hex.len() + 1, alloc);
    sentinel_body.push_str(sha_hex);
    sentinel_body.push('\n');
    if let Err(error) = stage_dir.publish_unsynced(
        cx,
        &sentinel_path,
        Content::bytes(sentinel_body.as_bytes()),
        Unsynced::No,
    ) {
        let _ = remove_dir_tree(cx, checkouts_dir, &stage_leaf_path, 0);
        let mut full = owned_str(stage_rel.as_str(), alloc);
        full.push('/');
        full.push_str(COMPLETE_SENTINEL);
        return Err(RemoteCheckoutError::Fs { path: full, error });
    }

    // Atomically publish `<stage_leaf>` -> `<sha_hex>` inside `<home>/.blaze/v2/remote-checkouts`.
    let final_leaf_path = make_path(sha_hex, alloc)?;
    match checkouts_dir.rename_replacing_unsynced(cx, &stage_leaf_path, &final_leaf_path, Unsynced::No) {
        Ok(()) => Ok(()),
        Err(rename_err) => {
            // If another concurrent `blaze` process won the race and published `<sha_hex>`
            // (producing EEXIST/ENOTEMPTY on directory rename), discard our stage dir and use the
            // published checkout.
            if has_complete_checkout(cx, checkouts_dir, sha_hex, alloc).unwrap_or(false) {
                let _ = remove_dir_tree(cx, checkouts_dir, &stage_leaf_path, 0);
                Ok(())
            } else {
                let _ = remove_dir_tree(cx, checkouts_dir, &stage_leaf_path, 0);
                Err(RemoteCheckoutError::Fs {
                    path: checkout_rel_dir(sha_hex, alloc),
                    error: rename_err,
                })
            }
        }
    }
}

/// Ensures every directory component of `checkouts_dir`'s base path exists under its tree root so
/// `make_dir` inside `checkouts_dir` never fails on a missing `.blaze/v2/remote-checkouts` parent.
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

/// Recursively removes `path` (a staging directory beneath `parent`), bounded to
/// [`STAGE_REMOVE_DEPTH_MOST`] levels and never following symbolic links.
fn remove_dir_tree(cx: &Cx, parent: &Dir<ReadWrite>, path: &Path, depth: u32) -> Result<(), FsError> {
    if depth > STAGE_REMOVE_DEPTH_MOST {
        return Ok(());
    }
    let Some(entries) = parent.entries(cx, path)? else {
        return Ok(());
    };
    for i in 0..entries.len() {
        let Ok(child) = entries.path(i) else {
            continue;
        };
        match entries.kind(i) {
            EntryKind::File | EntryKind::Link => {
                parent.remove(cx, &child, Durable::No)?;
            }
            EntryKind::Dir => {
                remove_dir_tree(cx, parent, &child, depth + 1)?;
            }
            EntryKind::Gone | EntryKind::Other | EntryKind::Unknown => {}
        }
    }
    match parent.remove_dir(cx, path, Durable::No) {
        Ok(()) => Ok(()),
        Err(err) if matches!(err.kind, FsKind::NotFound) => Ok(()),
        Err(err) => Err(err),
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
            let mut why = AString::new_in(alloc);
            why.show(&unpack_err);
            Err(RemoteCheckoutError::Unpack {
                sha: owned_str(sha_hex, alloc),
                url: owned_str(url, alloc),
                why,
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
    pending_path: Option<AString<'static>>,
    pending_exec: bool,
    buf: AVec<'static, u8>,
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
            buf: AVec::new_in(alloc),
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
            self.buf.try_reserve(cap).map_err(|alloc_err| RemoteCheckoutError::Unpack {
                sha: owned_str(self.sha_hex, self.alloc),
                url: owned_str(self.url, self.alloc),
                why: format_owned(format_args!("reserving {size} bytes for `{rel_path}`: {alloc_err}"), self.alloc),
            })?;
        }
        self.pending_path = Some(owned_str(rel_path, self.alloc));
        self.pending_exec = (mode & 0o111) != 0;
        Ok(())
    }

    fn on_file_data(&mut self, bytes: &[u8]) -> Result<(), RemoteCheckoutError> {
        if self.pending_path.is_none() || bytes.is_empty() {
            return Ok(());
        }
        self.buf.try_extend_from_slice(bytes).map_err(|alloc_err| RemoteCheckoutError::Unpack {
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
            let mut abs_link = AString::with_capacity_in(self.abs_stage_dir.len() + 1 + rel_path.len(), self.alloc);
            abs_link.push_str(self.abs_stage_dir);
            abs_link.push('/');
            abs_link.push_str(rel_path);
            std::os::unix::fs::symlink(target, abs_link.as_str()).map_err(|io_err| {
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

        let path = make_path(rel_path.as_str(), self.alloc)?;
        self.stage_dir
            .publish_unsynced(self.cx, &path, Content::bytes(self.buf.as_slice()), Unsynced::No)
            .map_err(|error| RemoteCheckoutError::Fs { path: owned_str(rel_path.as_str(), self.alloc), error })?;
        self.buf.clear();

        if exec && !self.cx.is_simulated() {
            #[cfg(unix)]
            {
                let mut abs_file =
                    AString::with_capacity_in(self.abs_stage_dir.len() + 1 + rel_path.len(), self.alloc);
                abs_file.push_str(self.abs_stage_dir);
                abs_file.push('/');
                abs_file.push_str(rel_path.as_str());
                chmod_executable(abs_file.as_str(), self.sha_hex, self.url, self.alloc)?;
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
#[cfg_attr(not(feature = "fetch"), allow(dead_code, reason = "constructed by blaze-http under the `fetch` feature"))]
enum HttpReply {
    Response { status: u16, body: AVec<'static, u8> },
    TransportError { net: NetFailure, detail: AString<'static> },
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
    handle: Option<blaze_http::driver::Handle>,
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
            handle: None,
            #[cfg(feature = "fetch")]
            next_key: 1,
        }
    }

    #[cfg(feature = "fetch")]
    fn ensure_handle(&mut self, url: &str) -> Result<&blaze_http::driver::Handle, RemoteCheckoutError> {
        if self.handle.is_none() {
            let places = blaze_http::roots::Places {
                cert_file: self.cert_file.map(std::ffi::OsStr::new),
                cert_dir: self.cert_dir.map(std::ffi::OsStr::new),
            };
            let tls = blaze_http::roots::system(places, self.alloc).map_err(|tls_err| RemoteCheckoutError::Http {
                url: owned_str(url, self.alloc),
                why: format_owned(format_args!("HTTPS TLS roots setup failed: {tls_err}"), self.alloc),
            })?;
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
            self.handle = Some(handle);
        }
        self.handle.as_ref().ok_or_else(|| RemoteCheckoutError::Http {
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
    ) -> Result<HttpReply, RemoteCheckoutError> {
        use blaze_http::driver::Fetched;
        use blaze_http::{Kind, Request, Step, mailbox};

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
            https_only: true,
        };
        handle.fetch(request, within, key, &to);
        drop(to);

        let wait = within.saturating_add(HTTP_WAIT_SLACK);
        match mailbox::answer("remote checkout HTTPS answer", &answers, wait) {
            Ok(Some((got_key, fetched))) if got_key == key => match fetched {
                Fetched::Answered { status, body, .. } => {
                    let mut out = AVec::with_capacity_in(body.len(), self.alloc);
                    out.extend_from_slice(body.as_slice());
                    Ok(HttpReply::Response { status, body: out })
                }
                Fetched::Failed(err) => {
                    let net = match &err.kind {
                        Kind::Io { step: Step::Connect | Step::Proxy, .. } => NetFailure::Connect,
                        Kind::Io { step: Step::Tls, .. } => NetFailure::Refused,
                        Kind::Io { .. } => NetFailure::Reset,
                        Kind::NoAnswer { .. } | Kind::Stalled { .. } => NetFailure::Timeout,
                        Kind::TooBig { said, .. } => NetFailure::TooBig { said: *said },
                        _ => NetFailure::Refused,
                    };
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
    use bstd::mem::{Bytes, TASK_FRAME, Tag};
    use bstd::test::BUDGET;

    use super::*;

    const SHA_40: &str = "0123456789abcdef0123456789abcdef01234567";
    const TEST_HOME: &str = "/h";

    #[test]
    fn checkout_rel_dir_formats_under_remote_checkouts() {
        let alloc = blaze_own::testing::heap().alloc();
        let rel = checkout_rel_dir(SHA_40, alloc);
        assert_eq!(rel.as_str(), std::format!("{}/{SHA_40}", blaze_paths::home::REMOTE_CHECKOUTS));
    }

    #[test]
    fn stage_rel_dir_formats_with_pid_and_seq() {
        let alloc = blaze_own::testing::heap().alloc();
        let rel = stage_rel_dir(SHA_40, 4242, 7, alloc);
        assert_eq!(
            rel.as_str(),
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
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs_err_inner = io
            .need_fs()
            .expect("sim fs")
            .root()
            .open_read(&cx, &Path::new("missing/file.rs").expect("valid path"))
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
    fn cas_hit_short_circuits_with_zero_network() {
        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("sim fs");
        let err = io.need_err().expect("sim err");
        let frame = Frame::new(Tag::Other).expect("frame");

        // Pre-populate `<home>/.blaze/v2/remote-checkouts/<SHA_40>/Cargo.toml` and sentinel.
        let checkouts = fs
            .home(&cx, TEST_HOME, &Path::new(REMOTE_CHECKOUTS).expect("checkouts path"))
            .expect("open sim checkouts dir");
        let sha_dir = checkouts.subdir(&Path::new(SHA_40).expect("sha path"));
        let manifest = b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        sha_dir
            .publish_unsynced(&cx, &Path::new("Cargo.toml").expect("manifest"), Content::bytes(manifest), Unsynced::No)
            .expect("write manifest");
        sha_dir
            .publish_unsynced(
                &cx,
                &Path::new(COMPLETE_SENTINEL).expect("sentinel"),
                Content::bytes(SHA_40.as_bytes()),
                Unsynced::No,
            )
            .expect("write sentinel");

        let spec_raw = bstd::mem::format_in!(&frame, "github:acme/demo@{SHA_40}");
        let located = prepare_inner(
            &cx,
            &fs,
            Some(TEST_HOME),
            None,
            None,
            spec_raw.as_str(),
            &err,
            heap,
            &frame,
        )
        .expect("pinned-SHA CAS hit must succeed without network");

        assert_eq!(located.member, "");
        assert_eq!(
            located.at,
            bstd::mem::format_in!(&frame, "{TEST_HOME}/{REMOTE_CHECKOUTS}/{SHA_40}").as_str()
        );

        let mut read_back = Bytes::new_in(&frame, "read manifest from located root");
        located
            .root
            .read_all(&cx, &Path::new("Cargo.toml").expect("Cargo.toml"), &mut read_back)
            .expect("read Cargo.toml through located.root");
        assert_eq!(read_back.as_slice(), manifest);

        // Missing HOME fails cleanly before any network activity.
        let missing_home = prepare_inner(&cx, &fs, None, None, None, spec_raw.as_str(), &err, heap, &frame);
        assert!(matches!(missing_home, Err(RemoteCheckoutError::NoHome { home: None, .. })));

        // Plain HTTP spec is refused at parse time.
        let plain_http = prepare_inner(
            &cx,
            &fs,
            Some(TEST_HOME),
            None,
            None,
            "http://github.com/acme/demo",
            &err,
            heap,
            &frame,
        );
        assert!(matches!(plain_http, Err(RemoteCheckoutError::Spec { .. })));
    }
}
