//! GitHub remote repository specification parser and sans-IO resolution state machine.
//!
//! Accepts GitHub targets (`github:owner/repo`, `https://github.com/owner/repo`, `@rev`,
//! `/tree/<ref>`, `/commit/<40-hex>`), resolves mutable refs via git smart HTTP protocol v2
//! (`info/refs` + `ls-refs` through [`blaze_git_fetch::protocol`]), checks the local CAS store
//! before downloading, and on a miss fetches the immutable commit tarball from
//! `https://codeload.github.com/<owner>/<repo>/tar.gz/<40-hex>`.
//!
//! Pure sans-IO (`#![blaze::sans_io]`): zero sockets, zero filesystem, zero clock, zero global
//! heap. Every allocation goes through the explicit [`Alloc`] handed to [`RemoteResolveMachine`].

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_git_fetch::{
    Oid, PktWhy,
    protocol::{check_advertisement, find_ref, ls_refs},
};
use blaze_own::{Alloc, AllocFailure, String, Vec};

use crate::fetch::NetFailure;

/// Accepted short scheme prefix for GitHub remote specifications.
pub const GITHUB_SCHEME: &str = "github:";
/// Accepted HTTPS URL prefix for GitHub remote specifications.
pub const GITHUB_HTTPS_PREFIX: &str = "https://github.com/";
/// Plain HTTP prefix recognized by [`is_remote_spec`] so [`parse_remote_spec`] can refuse it
/// explicitly with [`RemoteSpecError::PlainHttp`].
pub const GITHUB_HTTP_PREFIX: &str = "http://github.com/";

/// Maximum bytes accepted for a git protocol v2 `info/refs` advertisement (1 MiB).
pub const MAX_ADVERT_BYTES: u64 = 1024 * 1024;
/// Maximum bytes accepted for a git protocol v2 `ls-refs` response (1 MiB).
pub const MAX_LS_REFS_BYTES: u64 = 1024 * 1024;
/// Maximum bytes accepted for a GitHub codeload commit tarball (256 MiB).
pub const MAX_TARBALL_BYTES: u64 = 256 * 1024 * 1024;

/// HTTP headers required for a git protocol v2 `info/refs` GET.
pub const GIT_ADVERT_HEADERS: &[(&str, &str)] = &[("Git-Protocol", "version=2")];
/// HTTP headers required for a git protocol v2 `git-upload-pack` POST (`ls-refs`).
pub const GIT_UPLOAD_HEADERS: &[(&str, &str)] = &[
    ("Content-Type", "application/x-git-upload-pack-request"),
    ("Accept", "application/x-git-upload-pack-result"),
    ("Git-Protocol", "version=2"),
];
/// HTTP headers for a GitHub codeload tarball GET.
pub const TARBALL_HEADERS: &[(&str, &str)] = &[];

/// The revision selector of a remote GitHub repository specification.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RemoteRev<'a> {
    /// No explicit revision specified: resolve the repository's `HEAD` (default branch).
    DefaultBranch,
    /// A full 40-hex-character SHA-1 commit object ID.
    Commit(Oid),
    /// A branch name, tag name, or explicit `refs/...` reference.
    Ref(&'a str),
}

/// A parsed and validated remote GitHub repository target.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RemoteSpec<'a> {
    pub owner: &'a str,
    pub repo: &'a str,
    pub rev: RemoteRev<'a>,
}

/// Why a remote GitHub specification string was refused by [`parse_remote_spec`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RemoteSpecError<'a> {
    /// A `#fragment` appeared in the specification.
    HashFragment(&'a str),
    /// Plain `http://github.com/` was used instead of `https://github.com/` or `github:`.
    PlainHttp(&'a str),
    /// The specification lacked a `<repo>` segment after `<owner>`.
    MissingRepo(&'a str),
    /// `<owner>` violated GitHub / path-segment validation rules.
    InvalidOwner(&'a str),
    /// `<repo>` violated GitHub / path-segment validation rules.
    InvalidRepo(&'a str),
    /// `<rev>` violated commit SHA / git reference validation rules.
    InvalidRev(&'a str),
    /// An unsupported URL prefix, path suffix (`/blob/...`, `/pull/...`), or `?query` appeared.
    UnsupportedPath(&'a str),
}

impl fmt::Display for RemoteSpecError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RemoteSpecError::HashFragment(raw) => write!(
                f,
                "`{raw}`: `#` fragments are not supported in remote specs; use `-p <pkg>` or `--bin <name>` instead of `#`"
            ),
            RemoteSpecError::PlainHttp(raw) => write!(
                f,
                "`{raw}`: plain `http://` is refused; use `https://github.com/...` or `github:...`"
            ),
            RemoteSpecError::MissingRepo(raw) => {
                write!(f, "`{raw}`: missing repository name; expected `<owner>/<repo>`")
            }
            RemoteSpecError::InvalidOwner(owner) => write!(
                f,
                "`{owner}`: invalid GitHub owner (must be 1..=100 ASCII `[A-Za-z0-9._-]`, not `.` or `..`, with no leading or trailing `.`)"
            ),
            RemoteSpecError::InvalidRepo(repo) => write!(
                f,
                "`{repo}`: invalid GitHub repository name (must be 1..=100 ASCII `[A-Za-z0-9._-]`, not `.` or `..`, with no leading or trailing `.`)"
            ),
            RemoteSpecError::InvalidRev(rev) => write!(
                f,
                "`{rev}`: invalid revision (expected a 40-hex commit SHA or a valid git ref)"
            ),
            RemoteSpecError::UnsupportedPath(path) => write!(
                f,
                "`{path}`: unsupported GitHub URL path or query (expected `<owner>/<repo>`, `@<rev>`, `/tree/<ref>`, or `/commit/<40-hex>`)"
            ),
        }
    }
}

impl core::error::Error for RemoteSpecError<'_> {}

/// Returns `true` when `raw` starts with `github:`, `https://github.com/`, or
/// `http://github.com/`.
///
/// `http://github.com/` returns `true` so callers route it into [`parse_remote_spec`], which
/// refuses plain HTTP with [`RemoteSpecError::PlainHttp`] rather than treating it as a local path.
#[inline]
pub fn is_remote_spec(raw: &str) -> bool {
    raw.starts_with(GITHUB_SCHEME)
        || raw.starts_with(GITHUB_HTTPS_PREFIX)
        || raw.starts_with(GITHUB_HTTP_PREFIX)
}

/// Parses and validates a GitHub remote specification.
///
/// Supported forms:
/// - `github:<owner>/<repo>` or `https://github.com/<owner>/<repo>` (optional trailing `/` or `.git`)
/// - `<prefix><owner>/<repo>@<rev>` (optional `.git` stripped from `<repo>` before `@`)
/// - `<prefix><owner>/<repo>/tree/<branch-or-tag>` (branch names containing `/` are supported)
/// - `<prefix><owner>/<repo>/commit/<40-hex>`
pub fn parse_remote_spec(raw: &str) -> Result<RemoteSpec<'_>, RemoteSpecError<'_>> {
    if raw.contains('#') {
        return Err(RemoteSpecError::HashFragment(raw));
    }
    if raw.starts_with(GITHUB_HTTP_PREFIX) {
        return Err(RemoteSpecError::PlainHttp(raw));
    }
    let rest = if let Some(stripped) = raw.strip_prefix(GITHUB_SCHEME) {
        stripped
    } else if let Some(stripped) = raw.strip_prefix(GITHUB_HTTPS_PREFIX) {
        stripped
    } else {
        return Err(RemoteSpecError::UnsupportedPath(raw));
    };

    let (owner, after_owner) = rest.split_once('/').ok_or(RemoteSpecError::MissingRepo(raw))?;
    if !is_valid_segment(owner) {
        return Err(RemoteSpecError::InvalidOwner(owner));
    }
    if after_owner.is_empty() {
        return Err(RemoteSpecError::MissingRepo(raw));
    }

    // Valid repo names never contain `/`, `@`, or `?`, so the first of those ends the repo segment.
    let first_delim = after_owner.find(['/', '@', '?']);
    match first_delim {
        None => {
            let repo = strip_dot_git(after_owner);
            if !is_valid_segment(repo) {
                return Err(RemoteSpecError::InvalidRepo(repo));
            }
            Ok(RemoteSpec { owner, repo, rev: RemoteRev::DefaultBranch })
        }
        Some(idx) => {
            let (repo_raw, suffix) = after_owner.split_at(idx);
            let delim = suffix.as_bytes()[0];
            let tail = &suffix[1..];
            match delim {
                b'@' => {
                    let repo = strip_dot_git(repo_raw);
                    if !is_valid_segment(repo) {
                        return Err(RemoteSpecError::InvalidRepo(repo));
                    }
                    let rev = parse_rev(tail)?;
                    Ok(RemoteSpec { owner, repo, rev })
                }
                b'/' => {
                    let repo = strip_dot_git(repo_raw);
                    if !is_valid_segment(repo) {
                        return Err(RemoteSpecError::InvalidRepo(repo));
                    }
                    if tail.is_empty() {
                        return Ok(RemoteSpec { owner, repo, rev: RemoteRev::DefaultBranch });
                    }
                    if tail.contains('?') {
                        return Err(RemoteSpecError::UnsupportedPath(tail));
                    }
                    if let Some(tree_ref) = tail.strip_prefix("tree/") {
                        let rev = parse_rev(tree_ref)?;
                        Ok(RemoteSpec { owner, repo, rev })
                    } else if let Some(commit_str) = tail.strip_prefix("commit/") {
                        if commit_str.contains('/') {
                            return Err(RemoteSpecError::UnsupportedPath(tail));
                        }
                        let oid = Oid::parse_hex(commit_str.as_bytes())
                            .ok_or(RemoteSpecError::InvalidRev(commit_str))?;
                        Ok(RemoteSpec { owner, repo, rev: RemoteRev::Commit(oid) })
                    } else {
                        Err(RemoteSpecError::UnsupportedPath(tail))
                    }
                }
                // `b'?'` (the only remaining delimiter matched by `find`).
                _ => Err(RemoteSpecError::UnsupportedPath(suffix)),
            }
        }
    }
}

#[inline]
fn strip_dot_git(repo: &str) -> &str {
    repo.strip_suffix(".git").unwrap_or(repo)
}

fn is_valid_segment(segment: &str) -> bool {
    let bytes = segment.as_bytes();
    if bytes.is_empty() || bytes.len() > 100 {
        return false;
    }
    if bytes[0] == b'.' || bytes[bytes.len() - 1] == b'.' {
        return false;
    }
    bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
}

fn parse_rev(rev: &str) -> Result<RemoteRev<'_>, RemoteSpecError<'_>> {
    if rev.len() == 40
        && let Some(oid) = Oid::parse_hex(rev.as_bytes())
    {
        return Ok(RemoteRev::Commit(oid));
    }
    if rev.is_empty()
        || rev.starts_with('-')
        || rev.starts_with('/')
        || rev.ends_with('/')
        || rev.contains("//")
        || rev.contains("..")
        || rev.contains("@{")
        || rev.chars().any(|c| {
            c.is_control()
                || c.is_whitespace()
                || matches!(c, '~' | '^' | ':' | '?' | '*' | '[' | '\\')
        })
    {
        return Err(RemoteSpecError::InvalidRev(rev));
    }
    Ok(RemoteRev::Ref(rev))
}

/// Typed failure of [`RemoteResolveMachine`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RemoteResolveError {
    /// Non-200 HTTP status returned by GitHub.
    HttpStatus { status: u16 },
    /// Transport-level HTTP failure reported by the driver.
    HttpNet(NetFailure),
    /// Response body exceeded the step's byte cap.
    TooBig { max_bytes: u64, got: u64 },
    /// Git protocol v2 advertisement or `ls-refs` framing/protocol failure.
    GitProtocol(PktWhy),
    /// The requested branch, tag, or `HEAD` was not advertised by the repository.
    RefNotFound,
    /// GitHub codeload returned an empty tarball payload.
    EmptyTarball,
    /// An event was delivered that is invalid for the machine's current state.
    UnexpectedEvent,
    /// The explicit allocator refused an allocation.
    Alloc(AllocFailure),
}

impl fmt::Display for RemoteResolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RemoteResolveError::HttpStatus { status } => {
                write!(f, "GitHub returned HTTP status {status}")
            }
            RemoteResolveError::HttpNet(failure) => {
                write!(f, "HTTP request failed: {}", failure.name())
            }
            RemoteResolveError::TooBig { max_bytes, got } => {
                write!(f, "HTTP response body is {got} bytes, exceeding limit of {max_bytes} bytes")
            }
            RemoteResolveError::GitProtocol(why) => {
                write!(f, "git protocol v2 error: {why:?}")
            }
            RemoteResolveError::RefNotFound => {
                f.write_str("requested git ref was not found on remote repository")
            }
            RemoteResolveError::EmptyTarball => {
                f.write_str("GitHub codeload returned an empty tarball")
            }
            RemoteResolveError::UnexpectedEvent => {
                f.write_str("unexpected event for current remote resolve state")
            }
            RemoteResolveError::Alloc(failure) => fmt::Display::fmt(&failure, f),
        }
    }
}

impl core::error::Error for RemoteResolveError {}

/// Explicit state of [`RemoteResolveMachine`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RemoteState {
    Init,
    Advert,
    LsRefs,
    CheckCas(Oid),
    DownloadTarball(Oid),
    Done(Oid),
    Failed(RemoteResolveError),
}

/// An effect emitted by [`RemoteResolveMachine`] for its driver to execute.
#[derive(Debug)]
pub enum RemoteEffect<'a> {
    /// Perform an HTTPS GET with `headers`, capping the body at `max_bytes`.
    HttpGet {
        url: String<Alloc<'a>>,
        headers: &'static [(&'static str, &'static str)],
        max_bytes: u64,
    },
    /// Perform an HTTPS POST with `headers` and `body`, capping the response at `max_bytes`.
    HttpPost {
        url: String<Alloc<'a>>,
        headers: &'static [(&'static str, &'static str)],
        body: Vec<u8, Alloc<'a>>,
        max_bytes: u64,
    },
    /// Query the local content-addressed store for the resolved commit `sha`.
    CheckCas { sha: Oid },
    /// Resolution finished for `sha`.
    ///
    /// `tarball` is `None` when [`RemoteEffect::CheckCas`] hit (zero download), or `Some(bytes)`
    /// containing the downloaded `.tar.gz` payload on a CAS miss.
    Done { sha: Oid, tarball: Option<Vec<u8, Alloc<'a>>> },
}

/// An external completion fed into [`RemoteResolveMachine::step`].
#[derive(Debug)]
pub enum RemoteEvent<'a> {
    /// Begin execution from [`RemoteState::Init`].
    Start,
    /// HTTP response for the active [`RemoteEffect::HttpGet`] or [`RemoteEffect::HttpPost`].
    HttpResponse { status: u16, body: Vec<u8, Alloc<'a>> },
    /// Transport-level HTTP failure for the active request.
    HttpError(NetFailure),
    /// Result of [`RemoteEffect::CheckCas`].
    CasResult { hit: bool },
}

/// Sans-IO state machine resolving a [`RemoteSpec`] to a commit [`Oid`] and optional tarball.
///
/// State graph:
/// `Init -> Advert -> LsRefs -> CheckCas(Oid) -> DownloadTarball(Oid) -> Done(Oid) | Failed(RemoteResolveError)`
///
/// Shortcuts:
/// - [`RemoteRev::Commit`] skips `Advert` and `LsRefs`, going straight from `Init` to `CheckCas`.
/// - A CAS hit skips `DownloadTarball`, going straight from `CheckCas` to `Done` with `tarball: None`.
pub struct RemoteResolveMachine<'a> {
    spec: RemoteSpec<'a>,
    state: RemoteState,
    alloc: Alloc<'a>,
}

impl<'a> RemoteResolveMachine<'a> {
    /// Constructs a new machine in [`RemoteState::Init`], allocating exclusively from `alloc`.
    #[inline]
    pub const fn new(spec: RemoteSpec<'a>, alloc: Alloc<'a>) -> Self {
        Self { spec, state: RemoteState::Init, alloc }
    }

    /// The parsed remote specification this machine resolves.
    #[inline]
    pub const fn spec(&self) -> RemoteSpec<'a> {
        self.spec
    }

    /// Current state of the machine.
    #[inline]
    pub const fn state(&self) -> RemoteState {
        self.state
    }

    /// Starts the machine from [`RemoteState::Init`] and returns its first [`RemoteEffect`].
    pub fn start(&mut self) -> Result<RemoteEffect<'a>, RemoteResolveError> {
        self.step(RemoteEvent::Start)
    }

    /// Advances the state machine by one [`RemoteEvent`].
    pub fn step(&mut self, event: RemoteEvent<'a>) -> Result<RemoteEffect<'a>, RemoteResolveError> {
        match (self.state, event) {
            (RemoteState::Init, RemoteEvent::Start) => self.on_start(),
            (RemoteState::Advert, RemoteEvent::HttpResponse { status, body }) => {
                self.on_advert(status, body.as_slice())
            }
            (RemoteState::LsRefs, RemoteEvent::HttpResponse { status, body }) => {
                self.on_ls_refs(status, body.as_slice())
            }
            (RemoteState::CheckCas(oid), RemoteEvent::CasResult { hit }) => {
                self.on_cas_result(oid, hit)
            }
            (RemoteState::DownloadTarball(oid), RemoteEvent::HttpResponse { status, body }) => {
                self.on_tarball(oid, status, body)
            }
            (
                RemoteState::Advert | RemoteState::LsRefs | RemoteState::DownloadTarball(_),
                RemoteEvent::HttpError(failure),
            ) => Err(self.fail(RemoteResolveError::HttpNet(failure))),
            (RemoteState::Done(_) | RemoteState::Failed(_), _) => {
                Err(RemoteResolveError::UnexpectedEvent)
            }
            _ => Err(self.fail(RemoteResolveError::UnexpectedEvent)),
        }
    }

    fn fail(&mut self, err: RemoteResolveError) -> RemoteResolveError {
        self.state = RemoteState::Failed(err);
        err
    }

    fn on_start(&mut self) -> Result<RemoteEffect<'a>, RemoteResolveError> {
        match self.spec.rev {
            RemoteRev::Commit(oid) => {
                self.state = RemoteState::CheckCas(oid);
                Ok(RemoteEffect::CheckCas { sha: oid })
            }
            RemoteRev::DefaultBranch | RemoteRev::Ref(_) => {
                let url = push_parts(
                    &[
                        GITHUB_HTTPS_PREFIX,
                        self.spec.owner,
                        "/",
                        self.spec.repo,
                        ".git/info/refs?service=git-upload-pack",
                    ],
                    self.alloc,
                )
                .map_err(|e| self.fail(RemoteResolveError::Alloc(e)))?;
                self.state = RemoteState::Advert;
                Ok(RemoteEffect::HttpGet {
                    url,
                    headers: GIT_ADVERT_HEADERS,
                    max_bytes: MAX_ADVERT_BYTES,
                })
            }
        }
    }

    fn on_advert(
        &mut self,
        status: u16,
        body: &[u8],
    ) -> Result<RemoteEffect<'a>, RemoteResolveError> {
        if status != 200 {
            return Err(self.fail(RemoteResolveError::HttpStatus { status }));
        }
        let got = body.len() as u64;
        if got > MAX_ADVERT_BYTES {
            return Err(self.fail(RemoteResolveError::TooBig {
                max_bytes: MAX_ADVERT_BYTES,
                got,
            }));
        }
        if let Err(why) = check_advertisement(body) {
            return Err(self.fail(RemoteResolveError::GitProtocol(why)));
        }

        let url = push_parts(
            &[GITHUB_HTTPS_PREFIX, self.spec.owner, "/", self.spec.repo, ".git/git-upload-pack"],
            self.alloc,
        )
        .map_err(|e| self.fail(RemoteResolveError::Alloc(e)))?;

        let mut req_body = Vec::new_in(self.alloc);
        let encode_res = match self.spec.rev {
            RemoteRev::DefaultBranch => ls_refs(&["HEAD"], &mut req_body),
            RemoteRev::Ref(r) if r.starts_with("refs/") || r == "HEAD" => {
                ls_refs(&[r], &mut req_body)
            }
            RemoteRev::Ref(r) => {
                let tag_ref = push_parts(&["refs/tags/", r], self.alloc)
                    .map_err(|e| self.fail(RemoteResolveError::Alloc(e)))?;
                let head_ref = push_parts(&["refs/heads/", r], self.alloc)
                    .map_err(|e| self.fail(RemoteResolveError::Alloc(e)))?;
                ls_refs(&[tag_ref.as_str(), head_ref.as_str()], &mut req_body)
            }
            RemoteRev::Commit(_) => {
                return Err(self.fail(RemoteResolveError::UnexpectedEvent));
            }
        };
        if let Err(why) = encode_res {
            let mapped = match why {
                PktWhy::Alloc(e) => RemoteResolveError::Alloc(e),
                other => RemoteResolveError::GitProtocol(other),
            };
            return Err(self.fail(mapped));
        }

        self.state = RemoteState::LsRefs;
        Ok(RemoteEffect::HttpPost {
            url,
            headers: GIT_UPLOAD_HEADERS,
            body: req_body,
            max_bytes: MAX_LS_REFS_BYTES,
        })
    }

    fn on_ls_refs(
        &mut self,
        status: u16,
        body: &[u8],
    ) -> Result<RemoteEffect<'a>, RemoteResolveError> {
        if status != 200 {
            return Err(self.fail(RemoteResolveError::HttpStatus { status }));
        }
        let got = body.len() as u64;
        if got > MAX_LS_REFS_BYTES {
            return Err(self.fail(RemoteResolveError::TooBig {
                max_bytes: MAX_LS_REFS_BYTES,
                got,
            }));
        }

        let resolved = match self.spec.rev {
            RemoteRev::DefaultBranch => find_ref(body, "HEAD")
                .map_err(|why| self.fail(RemoteResolveError::GitProtocol(why)))?,
            RemoteRev::Ref(r) if r.starts_with("refs/") || r == "HEAD" => find_ref(body, r)
                .map_err(|why| self.fail(RemoteResolveError::GitProtocol(why)))?,
            RemoteRev::Ref(r) => {
                let tag_ref = push_parts(&["refs/tags/", r], self.alloc)
                    .map_err(|e| self.fail(RemoteResolveError::Alloc(e)))?;
                if let Some(oid) = find_ref(body, tag_ref.as_str())
                    .map_err(|why| self.fail(RemoteResolveError::GitProtocol(why)))?
                {
                    Some(oid)
                } else {
                    let head_ref = push_parts(&["refs/heads/", r], self.alloc)
                        .map_err(|e| self.fail(RemoteResolveError::Alloc(e)))?;
                    find_ref(body, head_ref.as_str())
                        .map_err(|why| self.fail(RemoteResolveError::GitProtocol(why)))?
                }
            }
            RemoteRev::Commit(_) => {
                return Err(self.fail(RemoteResolveError::UnexpectedEvent));
            }
        };

        let Some(oid) = resolved else {
            return Err(self.fail(RemoteResolveError::RefNotFound));
        };
        self.state = RemoteState::CheckCas(oid);
        Ok(RemoteEffect::CheckCas { sha: oid })
    }

    fn on_cas_result(
        &mut self,
        oid: Oid,
        hit: bool,
    ) -> Result<RemoteEffect<'a>, RemoteResolveError> {
        if hit {
            self.state = RemoteState::Done(oid);
            return Ok(RemoteEffect::Done { sha: oid, tarball: None });
        }
        let url = tarball_url(self.spec, oid, self.alloc)
            .map_err(|e| self.fail(RemoteResolveError::Alloc(e)))?;
        self.state = RemoteState::DownloadTarball(oid);
        Ok(RemoteEffect::HttpGet {
            url,
            headers: TARBALL_HEADERS,
            max_bytes: MAX_TARBALL_BYTES,
        })
    }

    fn on_tarball(
        &mut self,
        oid: Oid,
        status: u16,
        body: Vec<u8, Alloc<'a>>,
    ) -> Result<RemoteEffect<'a>, RemoteResolveError> {
        if status != 200 {
            return Err(self.fail(RemoteResolveError::HttpStatus { status }));
        }
        let got = body.len() as u64;
        if got > MAX_TARBALL_BYTES {
            return Err(self.fail(RemoteResolveError::TooBig {
                max_bytes: MAX_TARBALL_BYTES,
                got,
            }));
        }
        if body.is_empty() {
            return Err(self.fail(RemoteResolveError::EmptyTarball));
        }
        self.state = RemoteState::Done(oid);
        Ok(RemoteEffect::Done { sha: oid, tarball: Some(body) })
    }
}

/// Builds the immutable GitHub codeload `.tar.gz` URL for `spec` at commit `sha`.
pub fn tarball_url<'a>(
    spec: RemoteSpec<'_>,
    sha: Oid,
    alloc: Alloc<'a>,
) -> Result<String<Alloc<'a>>, AllocFailure> {
    let hex_bytes = sha.hex();
    let hex_str = core::str::from_utf8(&hex_bytes).unwrap_or("");
    push_parts(
        &["https://codeload.github.com/", spec.owner, "/", spec.repo, "/tar.gz/", hex_str],
        alloc,
    )
}

fn push_parts<'a>(parts: &[&str], alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, AllocFailure> {
    let cap: usize = parts.iter().map(|p| p.len()).sum();
    let mut out = String::try_with_capacity_in(cap, alloc)?;
    for part in parts {
        out.try_push_str(part)?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use blaze_git_fetch::{Oid, PktWhy, pkt, protocol::ls_refs};
    use blaze_own::{Alloc, Vec, format_in};

    use super::{
        GIT_ADVERT_HEADERS, GIT_UPLOAD_HEADERS, MAX_ADVERT_BYTES, MAX_LS_REFS_BYTES,
        RemoteEffect, RemoteEvent, RemoteResolveError, RemoteResolveMachine, RemoteRev,
        RemoteSpec, RemoteSpecError, RemoteState, TARBALL_HEADERS, is_remote_spec,
        parse_remote_spec,
    };
    use crate::fetch::NetFailure;

    const SHA_A: &str = "0123456789abcdef0123456789abcdef01234567";
    const SHA_B: &str = "fedcba9876543210fedcba9876543210fedcba98";
    const SHA_TAG_OBJ: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

    fn oid(hex: &str) -> Oid {
        Oid::parse_hex(hex.as_bytes()).expect("valid 40-hex test oid")
    }

    fn bytes_in<'a>(alloc: Alloc<'a>, slice: &[u8]) -> Vec<u8, Alloc<'a>> {
        let mut out = Vec::with_capacity_in(slice.len(), alloc);
        out.extend_from_slice(slice);
        out
    }

    fn v2_advert_body<'a>(alloc: Alloc<'a>) -> Vec<u8, Alloc<'a>> {
        let mut out = Vec::new_in(alloc);
        pkt::data(b"# service=git-upload-pack\n", &mut out).unwrap();
        pkt::flush(&mut out).unwrap();
        pkt::data(b"version 2\n", &mut out).unwrap();
        pkt::data(b"agent=git/github-g12345\n", &mut out).unwrap();
        pkt::data(b"ls-refs=unborn\n", &mut out).unwrap();
        pkt::data(b"fetch=shallow wait-for-done filter\n", &mut out).unwrap();
        pkt::data(b"object-format=sha1\n", &mut out).unwrap();
        pkt::flush(&mut out).unwrap();
        out
    }

    fn ls_refs_body<'a>(alloc: Alloc<'a>, lines: &[&[u8]]) -> Vec<u8, Alloc<'a>> {
        let mut out = Vec::new_in(alloc);
        for line in lines {
            pkt::data(line, &mut out).unwrap();
        }
        pkt::flush(&mut out).unwrap();
        out
    }

    #[test]
    fn is_remote_spec_recognizes_github_prefixes_only() {
        assert!(is_remote_spec("github:owner/repo"));
        assert!(is_remote_spec("https://github.com/owner/repo"));
        assert!(is_remote_spec("http://github.com/owner/repo"));
        assert!(!is_remote_spec("https://gitlab.com/owner/repo"));
        assert!(!is_remote_spec("./local/path"));
        assert!(!is_remote_spec("crates/blaze-fetch"));
        assert!(!is_remote_spec("github"));
    }

    #[test]
    fn parse_all_valid_url_forms() {
        let s1 = parse_remote_spec("github:tokio-rs/tokio").unwrap();
        assert_eq!(
            s1,
            RemoteSpec { owner: "tokio-rs", repo: "tokio", rev: RemoteRev::DefaultBranch }
        );

        let s2 = parse_remote_spec("https://github.com/tokio-rs/tokio").unwrap();
        assert_eq!(s2, s1);

        let s3 = parse_remote_spec("https://github.com/tokio-rs/tokio/").unwrap();
        assert_eq!(s3, s1);

        let s4 = parse_remote_spec("https://github.com/tokio-rs/tokio.git").unwrap();
        assert_eq!(s4, s1);

        let s5 = parse_remote_spec("github:serde-rs/serde.git@v1.0.210").unwrap();
        assert_eq!(
            s5,
            RemoteSpec { owner: "serde-rs", repo: "serde", rev: RemoteRev::Ref("v1.0.210") }
        );

        let s6 = parse_remote_spec("github:org/repo@feat/new-parser").unwrap();
        assert_eq!(
            s6,
            RemoteSpec { owner: "org", repo: "repo", rev: RemoteRev::Ref("feat/new-parser") }
        );

        let s7 = parse_remote_spec("https://github.com/org/repo/tree/feat/new-parser").unwrap();
        assert_eq!(s7, s6);

        let s8 = parse_remote_spec("https://github.com/org/repo/tree/v2.0.0").unwrap();
        assert_eq!(
            s8,
            RemoteSpec { owner: "org", repo: "repo", rev: RemoteRev::Ref("v2.0.0") }
        );

        let sha_upper = "0123456789ABCDEF0123456789ABCDEF01234567";
        let at_sha = format_in!(blaze_own::testing::heap().alloc(), "github:org/repo@{sha_upper}");
        let s9 = parse_remote_spec(at_sha.as_str()).unwrap();
        assert_eq!(
            s9,
            RemoteSpec { owner: "org", repo: "repo", rev: RemoteRev::Commit(oid(SHA_A)) }
        );

        let commit_url = format_in!(
            blaze_own::testing::heap().alloc(),
            "https://github.com/org/repo/commit/{SHA_A}"
        );
        let s10 = parse_remote_spec(commit_url.as_str()).unwrap();
        assert_eq!(s10, s9);

        let s11 = parse_remote_spec("github:a.b_c-1/x.y_z-2@refs/heads/main").unwrap();
        assert_eq!(
            s11,
            RemoteSpec {
                owner: "a.b_c-1",
                repo: "x.y_z-2",
                rev: RemoteRev::Ref("refs/heads/main"),
            }
        );
    }

    #[test]
    fn parse_rejects_hash_fragment_with_cli_hint() {
        let alloc = blaze_own::testing::heap().alloc();
        for bad in [
            "github:owner/repo#mybin",
            "https://github.com/owner/repo#readme",
            "https://github.com/owner/repo/tree/main#section",
            "http://github.com/owner/repo#frag",
        ] {
            let err = parse_remote_spec(bad).unwrap_err();
            assert_eq!(err, RemoteSpecError::HashFragment(bad));
            let rendered = format_in!(alloc, "{err}");
            assert!(
                rendered.contains("-p <pkg>") && rendered.contains("--bin <name>"),
                "HashFragment Display must suggest -p <pkg> and --bin <name>: {rendered}"
            );
        }
    }

    #[test]
    fn parse_rejects_plain_http() {
        let alloc = blaze_own::testing::heap().alloc();
        let err = parse_remote_spec("http://github.com/owner/repo").unwrap_err();
        assert_eq!(err, RemoteSpecError::PlainHttp("http://github.com/owner/repo"));
        let rendered = format_in!(alloc, "{err}");
        assert!(rendered.contains("https://github.com/"));
    }

    #[test]
    fn parse_rejects_missing_and_invalid_owner_and_repo() {
        let alloc = blaze_own::testing::heap().alloc();
        assert!(matches!(parse_remote_spec("github:onlyowner"), Err(RemoteSpecError::MissingRepo(_))));
        assert!(matches!(parse_remote_spec("github:owner/"), Err(RemoteSpecError::MissingRepo(_))));

        let a101 = core::str::from_utf8(&[b'a'; 101]).unwrap();
        let a100 = core::str::from_utf8(&[b'a'; 100]).unwrap();
        let b100 = core::str::from_utf8(&[b'b'; 100]).unwrap();
        let r101 = core::str::from_utf8(&[b'r'; 101]).unwrap();

        let too_long = format_in!(alloc, "github:{a101}/repo");
        assert!(matches!(parse_remote_spec(too_long.as_str()), Err(RemoteSpecError::InvalidOwner(_))));

        let max_ok = format_in!(alloc, "github:{a100}/{b100}");
        assert!(parse_remote_spec(max_ok.as_str()).is_ok());

        for bad_owner in [
            "github:/repo",
            "github:./repo",
            "github:../repo",
            "github:.hidden/repo",
            "github:trail./repo",
            "github:bad$char/repo",
            "github:has space/repo",
        ] {
            assert!(
                matches!(parse_remote_spec(bad_owner), Err(RemoteSpecError::InvalidOwner(_))),
                "expected InvalidOwner for {bad_owner:?}"
            );
        }

        let long_repo = format_in!(alloc, "github:owner/{r101}");
        assert!(matches!(parse_remote_spec(long_repo.as_str()), Err(RemoteSpecError::InvalidRepo(_))));

        for bad_repo in [
            "github:owner/.",
            "github:owner/..",
            "github:owner/.git",
            "github:owner/.hidden",
            "github:owner/trail.",
            "github:owner/foo..git",
            "github:owner/bad$repo",
            "github:owner/bad repo",
        ] {
            assert!(
                matches!(parse_remote_spec(bad_repo), Err(RemoteSpecError::InvalidRepo(_))),
                "expected InvalidRepo for {bad_repo:?}"
            );
        }
    }

    #[test]
    fn parse_rejects_invalid_revs_and_unsupported_paths() {
        for bad_rev in [
            "github:owner/repo@",
            "github:owner/repo@-leading-dash",
            "github:owner/repo@a..b",
            "github:owner/repo@main@{0}",
            "github:owner/repo@main~1",
            "github:owner/repo@HEAD^",
            "github:owner/repo@a:b",
            "github:owner/repo@a?b",
            "github:owner/repo@v*",
            "github:owner/repo@a[0]",
            "github:owner/repo@a\\b",
            "github:owner/repo@has space",
            "github:owner/repo@has\nnewline",
            "github:owner/repo@has\x7fdel",
            "https://github.com/owner/repo/tree/",
            "https://github.com/owner/repo/tree/a//b",
            "https://github.com/owner/repo/tree/main/",
            "https://github.com/owner/repo/commit/deadbeef",
            "https://github.com/owner/repo/commit/not-a-sha",
        ] {
            assert!(
                matches!(parse_remote_spec(bad_rev), Err(RemoteSpecError::InvalidRev(_))),
                "expected InvalidRev for {bad_rev:?}"
            );
        }

        for bad_path in [
            "https://github.com/owner/repo/blob/main/Cargo.toml",
            "https://github.com/owner/repo/pull/42",
            "https://github.com/owner/repo/issues/7",
            "https://github.com/owner/repo?tab=readme-ov-file",
            "https://github.com/owner/repo/?tab=1",
            "https://github.com/owner/repo/tree/main?tab=1",
            "https://github.com/owner/repo/commit/0123456789abcdef0123456789abcdef01234567/extra",
            "https://gitlab.com/owner/repo",
        ] {
            assert!(
                matches!(parse_remote_spec(bad_path), Err(RemoteSpecError::UnsupportedPath(_))),
                "expected UnsupportedPath for {bad_path:?}"
            );
        }
    }

    #[test]
    fn commit_spec_skips_git_protocol_and_short_circuits_on_cas_hit() {
        let alloc = blaze_own::testing::heap().alloc();
        let target = oid(SHA_A);
        let spec = RemoteSpec { owner: "org", repo: "pkg", rev: RemoteRev::Commit(target) };
        let mut m = RemoteResolveMachine::new(spec, alloc);
        assert_eq!(m.state(), RemoteState::Init);

        // Skips Advert and LsRefs straight to CheckCas.
        let eff1 = m.start().unwrap();
        assert!(matches!(eff1, RemoteEffect::CheckCas { sha } if sha == target));
        assert_eq!(m.state(), RemoteState::CheckCas(target));

        // CAS hit -> immediate Done with no tarball download.
        let eff2 = m.step(RemoteEvent::CasResult { hit: true }).unwrap();
        assert!(matches!(eff2, RemoteEffect::Done { sha, tarball: None } if sha == target));
        assert_eq!(m.state(), RemoteState::Done(target));

        // Further events after Done are rejected without corrupting terminal state.
        assert_eq!(m.step(RemoteEvent::Start).unwrap_err(), RemoteResolveError::UnexpectedEvent);
        assert_eq!(m.state(), RemoteState::Done(target));
    }

    #[test]
    fn default_branch_resolves_head_symref_and_downloads_tarball_on_cas_miss() {
        let alloc = blaze_own::testing::heap().alloc();
        let head_oid = oid(SHA_A);
        let spec = parse_remote_spec("github:tokio-rs/tokio").unwrap();
        let mut m = RemoteResolveMachine::new(spec, alloc);

        let eff1 = m.start().unwrap();
        match eff1 {
            RemoteEffect::HttpGet { url, headers, max_bytes } => {
                assert_eq!(
                    url.as_str(),
                    "https://github.com/tokio-rs/tokio.git/info/refs?service=git-upload-pack"
                );
                assert_eq!(headers, GIT_ADVERT_HEADERS);
                assert_eq!(max_bytes, MAX_ADVERT_BYTES);
            }
            other => panic!("expected HttpGet for advert, got {other:?}"),
        }
        assert_eq!(m.state(), RemoteState::Advert);

        let eff2 = m
            .step(RemoteEvent::HttpResponse { status: 200, body: v2_advert_body(alloc) })
            .unwrap();
        match eff2 {
            RemoteEffect::HttpPost { url, headers, body, max_bytes } => {
                assert_eq!(url.as_str(), "https://github.com/tokio-rs/tokio.git/git-upload-pack");
                assert_eq!(headers, GIT_UPLOAD_HEADERS);
                assert_eq!(max_bytes, MAX_LS_REFS_BYTES);
                let mut expected = Vec::new_in(alloc);
                ls_refs(&["HEAD"], &mut expected).unwrap();
                assert_eq!(body.as_slice(), expected.as_slice());
            }
            other => panic!("expected HttpPost for ls-refs, got {other:?}"),
        }
        assert_eq!(m.state(), RemoteState::LsRefs);

        let head_line = format_in!(alloc, "{SHA_A} HEAD symref-target:refs/heads/main\n");
        let eff3 = m
            .step(RemoteEvent::HttpResponse {
                status: 200,
                body: ls_refs_body(alloc, &[head_line.as_bytes()]),
            })
            .unwrap();
        assert!(matches!(eff3, RemoteEffect::CheckCas { sha } if sha == head_oid));
        assert_eq!(m.state(), RemoteState::CheckCas(head_oid));

        // CAS miss triggers codeload tarball GET with 256 MiB cap.
        let eff4 = m.step(RemoteEvent::CasResult { hit: false }).unwrap();
        match eff4 {
            RemoteEffect::HttpGet { url, headers, max_bytes } => {
                let expected_url =
                    format_in!(alloc, "https://codeload.github.com/tokio-rs/tokio/tar.gz/{SHA_A}");
                assert_eq!(url.as_str(), expected_url.as_str());
                assert_eq!(headers, TARBALL_HEADERS);
                assert_eq!(max_bytes, 256 * 1024 * 1024);
            }
            other => panic!("expected HttpGet for codeload tarball, got {other:?}"),
        }
        assert_eq!(m.state(), RemoteState::DownloadTarball(head_oid));

        let fake_tgz = bytes_in(alloc, b"\x1f\x8b\x08\x00fake-tar-gz");
        let eff5 = m
            .step(RemoteEvent::HttpResponse { status: 200, body: fake_tgz })
            .unwrap();
        match eff5 {
            RemoteEffect::Done { sha, tarball: Some(bytes) } => {
                assert_eq!(sha, head_oid);
                assert_eq!(bytes.as_slice(), b"\x1f\x8b\x08\x00fake-tar-gz");
            }
            other => panic!("expected Done with tarball, got {other:?}"),
        }
        assert_eq!(m.state(), RemoteState::Done(head_oid));
    }

    #[test]
    fn ref_prefers_peeled_annotated_tag_over_same_named_branch() {
        let alloc = blaze_own::testing::heap().alloc();
        let peeled_commit = oid(SHA_A);
        let spec = parse_remote_spec("github:org/repo@v1.0").unwrap();
        let mut m = RemoteResolveMachine::new(spec, alloc);

        let _ = m.start().unwrap();
        let eff_ls = m
            .step(RemoteEvent::HttpResponse { status: 200, body: v2_advert_body(alloc) })
            .unwrap();
        match eff_ls {
            RemoteEffect::HttpPost { body, .. } => {
                let mut expected = Vec::new_in(alloc);
                ls_refs(&["refs/tags/v1.0", "refs/heads/v1.0"], &mut expected).unwrap();
                assert_eq!(body.as_slice(), expected.as_slice());
            }
            other => panic!("expected HttpPost, got {other:?}"),
        }

        // Branch appears first, annotated tag appears second with `peeled:`.
        // The machine must prefer the peeled tag commit over the branch OID.
        let branch_line = format_in!(alloc, "{SHA_B} refs/heads/v1.0\n");
        let tag_line = format_in!(alloc, "{SHA_TAG_OBJ} refs/tags/v1.0 peeled:{SHA_A}\n");
        let eff_cas = m
            .step(RemoteEvent::HttpResponse {
                status: 200,
                body: ls_refs_body(alloc, &[branch_line.as_bytes(), tag_line.as_bytes()]),
            })
            .unwrap();
        assert!(matches!(eff_cas, RemoteEffect::CheckCas { sha } if sha == peeled_commit));
    }

    #[test]
    fn ref_falls_back_to_branch_and_ignores_prefix_only_matches() {
        let alloc = blaze_own::testing::heap().alloc();
        let branch_oid = oid(SHA_B);
        let spec = parse_remote_spec("https://github.com/org/repo/tree/feat/new-parser").unwrap();
        let mut m = RemoteResolveMachine::new(spec, alloc);

        let _ = m.start().unwrap();
        let _ = m
            .step(RemoteEvent::HttpResponse { status: 200, body: v2_advert_body(alloc) })
            .unwrap();

        let prefix_only = format_in!(alloc, "{SHA_A} refs/heads/feat/new-parser-v2\n");
        let exact_branch = format_in!(alloc, "{SHA_B} refs/heads/feat/new-parser\n");
        let eff = m
            .step(RemoteEvent::HttpResponse {
                status: 200,
                body: ls_refs_body(alloc, &[prefix_only.as_bytes(), exact_branch.as_bytes()]),
            })
            .unwrap();
        assert!(matches!(eff, RemoteEffect::CheckCas { sha } if sha == branch_oid));
    }

    #[test]
    fn explicit_full_ref_queries_exact_prefix() {
        let alloc = blaze_own::testing::heap().alloc();
        let target = oid(SHA_A);
        let spec = parse_remote_spec("github:org/repo@refs/tags/v3.0").unwrap();
        let mut m = RemoteResolveMachine::new(spec, alloc);

        let _ = m.start().unwrap();
        let eff_ls = m
            .step(RemoteEvent::HttpResponse { status: 200, body: v2_advert_body(alloc) })
            .unwrap();
        match eff_ls {
            RemoteEffect::HttpPost { body, .. } => {
                let mut expected = Vec::new_in(alloc);
                ls_refs(&["refs/tags/v3.0"], &mut expected).unwrap();
                assert_eq!(body.as_slice(), expected.as_slice());
            }
            other => panic!("expected HttpPost, got {other:?}"),
        }

        let tag_line = format_in!(alloc, "{SHA_A} refs/tags/v3.0\n");
        let eff_cas = m
            .step(RemoteEvent::HttpResponse {
                status: 200,
                body: ls_refs_body(alloc, &[tag_line.as_bytes()]),
            })
            .unwrap();
        assert!(matches!(eff_cas, RemoteEffect::CheckCas { sha } if sha == target));
    }

    #[test]
    fn http_and_protocol_errors_transition_to_failed() {
        let alloc = blaze_own::testing::heap().alloc();

        // 1. 404 on advert.
        let spec = parse_remote_spec("github:org/missing").unwrap();
        {
            let mut m = RemoteResolveMachine::new(spec, alloc);
            let _ = m.start().unwrap();
            let err = m
                .step(RemoteEvent::HttpResponse { status: 404, body: Vec::new_in(alloc) })
                .unwrap_err();
            assert_eq!(err, RemoteResolveError::HttpStatus { status: 404 });
            assert_eq!(
                m.state(),
                RemoteState::Failed(RemoteResolveError::HttpStatus { status: 404 })
            );
        }

        // 2. Transport error on advert.
        {
            let mut m = RemoteResolveMachine::new(spec, alloc);
            let _ = m.start().unwrap();
            let err = m.step(RemoteEvent::HttpError(NetFailure::Timeout)).unwrap_err();
            assert_eq!(err, RemoteResolveError::HttpNet(NetFailure::Timeout));
            assert_eq!(
                m.state(),
                RemoteState::Failed(RemoteResolveError::HttpNet(NetFailure::Timeout))
            );
        }

        // 3. Non-v2 advertisement refused.
        {
            let mut m = RemoteResolveMachine::new(spec, alloc);
            let _ = m.start().unwrap();
            let bad_advert = bytes_in(alloc, b"000eversion 1\n0000");
            let err = m
                .step(RemoteEvent::HttpResponse { status: 200, body: bad_advert })
                .unwrap_err();
            assert_eq!(err, RemoteResolveError::GitProtocol(PktWhy::Unexpected));
            assert_eq!(
                m.state(),
                RemoteState::Failed(RemoteResolveError::GitProtocol(PktWhy::Unexpected))
            );
        }

        // 4. Missing ref in ls-refs.
        let ref_spec = parse_remote_spec("github:org/repo@nonexistent").unwrap();
        {
            let mut m = RemoteResolveMachine::new(ref_spec, alloc);
            let _ = m.start().unwrap();
            let _ = m
                .step(RemoteEvent::HttpResponse { status: 200, body: v2_advert_body(alloc) })
                .unwrap();
            let err = m
                .step(RemoteEvent::HttpResponse { status: 200, body: ls_refs_body(alloc, &[]) })
                .unwrap_err();
            assert_eq!(err, RemoteResolveError::RefNotFound);
            assert_eq!(m.state(), RemoteState::Failed(RemoteResolveError::RefNotFound));
        }

        // 5. HTTP 500 on ls-refs.
        {
            let mut m = RemoteResolveMachine::new(ref_spec, alloc);
            let _ = m.start().unwrap();
            let _ = m
                .step(RemoteEvent::HttpResponse { status: 200, body: v2_advert_body(alloc) })
                .unwrap();
            let err = m
                .step(RemoteEvent::HttpResponse { status: 500, body: Vec::new_in(alloc) })
                .unwrap_err();
            assert_eq!(err, RemoteResolveError::HttpStatus { status: 500 });
        }

        // 6. HTTP 404 and empty body on tarball download.
        let commit_spec =
            RemoteSpec { owner: "org", repo: "repo", rev: RemoteRev::Commit(oid(SHA_A)) };
        {
            let mut m = RemoteResolveMachine::new(commit_spec, alloc);
            let _ = m.start().unwrap();
            let _ = m.step(RemoteEvent::CasResult { hit: false }).unwrap();
            let err = m
                .step(RemoteEvent::HttpResponse { status: 404, body: Vec::new_in(alloc) })
                .unwrap_err();
            assert_eq!(err, RemoteResolveError::HttpStatus { status: 404 });
        }
        {
            let mut m = RemoteResolveMachine::new(commit_spec, alloc);
            let _ = m.start().unwrap();
            let _ = m.step(RemoteEvent::CasResult { hit: false }).unwrap();
            let err = m
                .step(RemoteEvent::HttpResponse { status: 200, body: Vec::new_in(alloc) })
                .unwrap_err();
            assert_eq!(err, RemoteResolveError::EmptyTarball);
            assert_eq!(m.state(), RemoteState::Failed(RemoteResolveError::EmptyTarball));
        }
    }
}
