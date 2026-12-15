//! `blaze deploy [PATH] [--app <name>] [--server <url>] [--domain <app.ix.dev>] [--token <token>] [--dry-run]`:
//! content-addressed code-DB sync client for proof-carrying native serverless deployments.
//!
//! Architecture (rules 11, 14, 18, 25, 73, 75):
//! - **Sans-IO core** (`AppName`, `DeployDomain`, `ServerUrl`, `DeployToken`, `FileDigest`, `ManifestDigest`,
//!   `DeploySnapshot`, `DeployProtocol`, JSON codecs, formatters): zero sockets, zero files, zero
//!   clocks, zero ambient environment reads.
//! - **Thin driver** (`command`, `read_snapshot`, `drive_deploy`): parses CLI args through
//!   `bstd::cli::parse_in(&BLAZE_APP, ...)`, reads `BLAZE_DEPLOY_URL` and `BLAZE_DEPLOY_TOKEN`
//!   only from the explicit `env: Option<&bstd::env::Env>` capability, walks the project via
//!   bounded `bstd::fs::Dir::walk`, and drives the 3-step HTTP protocol (`/_deploy/negotiate` ->
//!   optional `/_deploy/upload` -> `/_deploy/build`) over `bstd::requests::Http::over` (plain
//!   `http://<ip>:<port>`) or `blaze-http` (`https://` / DNS hostnames under `feature = "fetch"`),
//!   chosen once up front with explicit timeouts and zero fallbacks (rule 3).

use core::fmt;
use core::time::Duration;

use blaze_cli_spec::blaze_app::BLAZE_APP;
#[cfg(feature = "fetch")]
use blaze_http::driver::Fetched;
#[cfg(feature = "fetch")]
use blaze_http::{Kind, Request, mailbox};
use blaze_own::fixed::FixedString;
use blaze_own::{Alloc, String as OwnString, Vec as OwnVec};
use blaze_own::cap::String as CapString;
use crate::guarded::{Guarded, Scratch, format_scratch, guard};
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::data::Value;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Dir, EntryKind, Fs, FsError, ReadWrite, WalkError, WalkLimits};
use bstd::json::{Event, Limits as JsonLimits, Str as JsonStr, Writer as JsonWriter, read_in as read_json_in};
use bstd::mem::{Bytes, Frame, Tag};
use bstd::net::Net;
use bstd::out::Out;
use bstd::path::{Path, PathError};
use bstd::requests::{Header as HttpHeader, Http, HttpError, HttpKind, Method as HttpMethod, NO_REDIRECTS, Request as HttpRequest, Wire};
use bstd::roots::Roots;
use bstd::url::Url;

use crate::CliError;

/// Environment variable overriding the default deploy server URL (read explicitly via `env`, rule 75).
pub(crate) const BLAZE_DEPLOY_URL: &str = "BLAZE_DEPLOY_URL";
/// Environment variable supplying the bearer deploy auth token (read explicitly via `env`, rule 75).
pub(crate) const BLAZE_DEPLOY_TOKEN: &str = "BLAZE_DEPLOY_TOKEN";
/// Default deploy server base URL when neither `--server` nor `BLAZE_DEPLOY_URL` is provided.
pub(crate) const DEFAULT_SERVER_URL: &str = "http://127.0.0.1:8080";
/// Default target deployment base domain (`https://<app>.<domain>`).
pub(crate) const DEFAULT_DOMAIN: &str = "app.ix.dev";
/// User-Agent sent on deploy protocol requests.
const USER_AGENT: &str = "blaze-deploy/0.1";

/// Maximum DNS label length (RFC 1035 / RFC 1123).
const APP_NAME_MAX_LEN: usize = 63;
/// Maximum DNS domain suffix length.
const DOMAIN_MAX_LEN: usize = 253;

/// Bounded directory walk limits for snapshotting a project (rule 18).
const WALK_LIMITS: WalkLimits = WalkLimits { folders: 8_192, entries: 131_072, depth: 64 };
/// Maximum number of source files admitted in one deploy snapshot (rule 18).
const MAX_DEPLOY_FILES: usize = 16_384;
/// Maximum byte length of one file in a deploy snapshot (16 MiB, rule 18).
const MAX_DEPLOY_FILE_BYTES: u64 = 16 << 20;
/// Maximum total source bytes across a deploy snapshot (128 MiB, rule 18).
const MAX_DEPLOY_TOTAL_BYTES: u64 = 128 << 20;
/// Maximum byte length of a server HTTP response body (4 MiB, rule 18).
const MAX_RESPONSE_BYTES: usize = 4 << 20;
/// Maximum number of HTTP exchanges in one deploy session: negotiate + upload + build (rule 18).
const MAX_PROTOCOL_STEPS: usize = 3;
/// Per-request network deadline (rule 18).
const DEPLOY_REQUEST_WAIT: Duration = Duration::from_secs(60);
/// Extra slack on the `blaze-http` mailbox wait beyond `DEPLOY_REQUEST_WAIT`.
#[cfg(feature = "fetch")]
const DEPLOY_MAILBOX_SLACK: Duration = Duration::from_secs(5);
/// Per-connection wire bounds for plain HTTP/1.1 deploy requests over `bstd::net::Net` (rule 18).
const DEPLOY_WIRE: Wire = Wire {
    user_agent: USER_AGENT,
    body_most: MAX_RESPONSE_BYTES,
    reads_most: 512,
    wait_most: DEPLOY_REQUEST_WAIT,
    redirects: NO_REDIRECTS,
};

/// Directory names excluded at every depth of a deploy snapshot.
const EXCLUDED_DIRS: &[&str] = &[".git", "target", ".blaze", "node_modules"];
/// Domain separation prefix for the deterministic aggregate manifest BLAKE3 digest.
const MANIFEST_DIGEST_DOMAIN: &[u8] = b"blaze-deploy-manifest-v1\0";

// ===========================================================================
// Proof / Newtypes (Rules 73, 74)
// ===========================================================================

/// Validated, normalized DNS label for an application (`[a-z0-9-]`, 1..=63 chars,
/// no leading or trailing `-`, no `.`/`..`), protecting `https://<app>.<domain>`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct AppName {
    inner: FixedString<64>,
}

/// Why an application name cannot be normalized to a valid DNS label (rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AppNameError {
    Empty,
    TooLong { len: usize, max: usize },
    DotTraversal,
    DotNotAllowed,
    LeadingOrTrailingHyphen,
    InvalidChar { at: usize, byte: u8 },
}

impl fmt::Display for AppNameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            AppNameError::Empty => f.write_str("app name cannot be empty"),
            AppNameError::TooLong { len, max } => {
                write!(f, "app name is {len} bytes, exceeding DNS label limit of {max}")
            }
            AppNameError::DotTraversal => {
                f.write_str("app name contains `..`, which is forbidden in a DNS label")
            }
            AppNameError::DotNotAllowed => {
                f.write_str("app name must be a single DNS label and cannot contain `.`")
            }
            AppNameError::LeadingOrTrailingHyphen => {
                f.write_str("app name cannot start or end with `-` (or `_`)")
            }
            AppNameError::InvalidChar { at, byte } => {
                write!(
                    f,
                    "app name contains invalid byte 0x{byte:02x} at offset {at} (only ASCII `[a-z0-9_-]` is allowed)"
                )
            }
        }
    }
}

impl AppName {
    /// Validates and normalizes `raw` (lowercasing ASCII letters and mapping `_` to `-`)
    /// into a verified single DNS label (`[a-z0-9-]`, 1..=63 chars, no leading/trailing `-`).
    pub(crate) fn parse_normalized(raw: &str) -> Result<Self, AppNameError> {
        if raw.is_empty() {
            return Err(AppNameError::Empty);
        }
        if raw.contains("..") {
            return Err(AppNameError::DotTraversal);
        }
        if raw.len() > APP_NAME_MAX_LEN {
            return Err(AppNameError::TooLong { len: raw.len(), max: APP_NAME_MAX_LEN });
        }
        let mut normalized = FixedString::<64>::new();
        for (at, &byte) in raw.as_bytes().iter().enumerate() {
            let mapped = match byte {
                b'a'..=b'z' | b'0'..=b'9' | b'-' => byte,
                b'A'..=b'Z' => byte.to_ascii_lowercase(),
                b'_' => b'-',
                b'.' => return Err(AppNameError::DotNotAllowed),
                _ => return Err(AppNameError::InvalidChar { at, byte }),
            };
            if normalized.try_push(mapped as char).is_err() {
                return Err(AppNameError::TooLong { len: raw.len(), max: APP_NAME_MAX_LEN });
            }
        }
        let text = normalized.as_str();
        if text.starts_with('-') || text.ends_with('-') {
            return Err(AppNameError::LeadingOrTrailingHyphen);
        }
        Ok(Self { inner: normalized })
    }

    pub(crate) fn as_str(&self) -> &str {
        self.inner.as_str()
    }
}

impl fmt::Display for AppName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Validated DNS base domain suffix (e.g. `app.ix.dev`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct DeployDomain {
    inner: FixedString<256>,
}

/// Why a `--domain` value is not a valid DNS domain suffix (rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DomainError {
    Empty,
    TooLong { len: usize, max: usize },
    EmptyLabel,
    LabelInvalid(AppNameError),
}

impl fmt::Display for DomainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DomainError::Empty => f.write_str("deploy domain cannot be empty"),
            DomainError::TooLong { len, max } => {
                write!(f, "deploy domain is {len} bytes, exceeding DNS limit of {max}")
            }
            DomainError::EmptyLabel => {
                f.write_str("deploy domain contains an empty label (leading/trailing `.` or `..`)")
            }
            DomainError::LabelInvalid(err) => write!(f, "deploy domain label invalid: {err}"),
        }
    }
}

impl DeployDomain {
    /// Validates `raw` as a lowercase dot-separated DNS domain suffix (e.g. `app.ix.dev`).
    pub(crate) fn parse(raw: &str) -> Result<Self, DomainError> {
        if raw.is_empty() {
            return Err(DomainError::Empty);
        }
        if raw.len() > DOMAIN_MAX_LEN {
            return Err(DomainError::TooLong { len: raw.len(), max: DOMAIN_MAX_LEN });
        }
        let mut normalized = FixedString::<256>::new();
        for (idx, label) in raw.split('.').enumerate() {
            if label.is_empty() {
                return Err(DomainError::EmptyLabel);
            }
            // Domain labels must strictly be `[A-Za-z0-9-]` (no underscores in DNS host labels).
            if let Some(at) = label.as_bytes().iter().position(|&b| b == b'_') {
                return Err(DomainError::LabelInvalid(AppNameError::InvalidChar { at, byte: b'_' }));
            }
            let checked = AppName::parse_normalized(label).map_err(DomainError::LabelInvalid)?;
            if idx > 0 && normalized.try_push('.').is_err() {
                return Err(DomainError::TooLong { len: raw.len(), max: DOMAIN_MAX_LEN });
            }
            if normalized.try_push_str(checked.as_str()).is_err() {
                return Err(DomainError::TooLong { len: raw.len(), max: DOMAIN_MAX_LEN });
            }
        }
        Ok(Self { inner: normalized })
    }

    pub(crate) fn as_str(&self) -> &str {
        self.inner.as_str()
    }
}

impl fmt::Display for DeployDomain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Content-addressed BLAKE3 digest of a single source file (32 bytes).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct FileDigest(pub(crate) [u8; 32]);

impl FileDigest {
    pub(crate) fn hash_bytes(bytes: &[u8]) -> Self {
        Self(blaze_blake3::hash(bytes))
    }

    pub(crate) fn to_hex_array(self) -> [u8; 64] {
        blaze_hex::encode_array(&self.0)
    }

    pub(crate) fn from_lower_hex(hex: &str) -> Result<Self, blaze_hex::DecodeError> {
        blaze_hex::decode_lower_array::<32>(hex.as_bytes()).map(Self)
    }
}

impl fmt::Display for FileDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", blaze_hex::Hex(&self.0))
    }
}

/// Deterministic aggregate BLAKE3 digest of an entire sorted [`DeploySnapshot`] (32 bytes).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ManifestDigest(pub(crate) [u8; 32]);

impl fmt::Display for ManifestDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", blaze_hex::Hex(&self.0))
    }
}

/// HTTP scheme of a deploy server base URL.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ServerScheme {
    Http,
    Https,
}

/// Validated deploy server base URL (trailing `/` trimmed).
#[derive(PartialEq, Eq, Debug)]
pub(crate) struct ServerUrl<'a> {
    base: Guarded<'a, CapString>,
    scheme: ServerScheme,
    is_ip_host: bool,
}

impl<'a> ServerUrl<'a> {
    pub(crate) fn parse_in(raw: &str, alloc: Alloc<'a>) -> Result<Self, DeployError> {
        let trimmed = raw.trim().trim_end_matches('/');
        if trimmed.is_empty() {
            return Err(DeployError::InvalidServerUrl {
                url: owned_heap(raw),
                why: "deploy server URL cannot be empty",
            });
        }
        let parsed = Url::parse(trimmed).map_err(|_| DeployError::InvalidServerUrl {
            url: owned_heap(raw),
            why: "not a valid URL (expected `http://host[:port]` or `https://host[:port]`)",
        })?;
        let Some(origin) = parsed.origin() else {
            return Err(DeployError::InvalidServerUrl {
                url: owned_heap(raw),
                why: "deploy server URL must include a host origin",
            });
        };
        let scheme = match origin.scheme().as_str() {
            "http" => ServerScheme::Http,
            "https" => ServerScheme::Https,
            _ => {
                return Err(DeployError::InvalidServerUrl {
                    url: owned_heap(raw),
                    why: "deploy server URL scheme must be `http` or `https`",
                });
            }
        };
        let is_ip_host = origin.at().socket_addr().is_some();
        Ok(Self {
            base: with alloc = alloc { guard(CapString::from_str(trimmed), alloc) },
            scheme,
            is_ip_host,
        })
    }

    pub(crate) fn as_str(&self) -> &str {
        self.base.as_str()
    }

    pub(crate) fn scheme(&self) -> ServerScheme {
        self.scheme
    }

    pub(crate) fn is_ip_host(&self) -> bool {
        self.is_ip_host
    }

    pub(crate) fn endpoint_url_in<'b>(&self, endpoint: DeployEndpoint, alloc: Alloc<'b>) -> Guarded<'b, CapString> {
        format_scratch(alloc, format_args!("{}{}", self.base.as_str(), endpoint.path()))
    }
}

/// Validated, opaque bearer authentication token for the deploy server.
///
/// Intentionally implements neither `Debug` nor `Display` (rule 73) so the raw secret can never
/// be logged, formatted, or leaked into diagnostics.
#[derive(PartialEq, Eq)]
pub(crate) struct DeployToken<'a> {
    inner: Guarded<'a, CapString>,
}

impl<'a> DeployToken<'a> {
    /// Validates `raw` as an HTTP Bearer token (non-empty, visible ASCII without whitespace or
    /// control characters so HTTP header injection is impossible).
    pub(crate) fn parse_in(raw: &str, alloc: Alloc<'a>) -> Result<Self, DeployError> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(DeployError::InvalidToken { why: "deploy auth token cannot be empty" });
        }
        if trimmed.bytes().any(|b| b <= 0x20 || b >= 0x7f) {
            return Err(DeployError::InvalidToken {
                why: "deploy auth token must contain only visible ASCII characters (no whitespace or control bytes)",
            });
        }
        let inner = with alloc = alloc { guard(CapString::from_str(trimmed), alloc) };
        Ok(Self { inner })
    }

    /// Formats the `Authorization` header value (`Bearer <token>`) in `alloc`.
    pub(crate) fn bearer_header_value_in<'b>(&self, alloc: Alloc<'b>) -> Guarded<'b, CapString> {
        format_scratch(alloc, format_args!("Bearer {}", self.inner.as_str()))
    }
}

/// The 3 HTTP endpoints of Blaze's content-addressed deploy protocol.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeployEndpoint {
    Negotiate,
    Upload,
    Build,
}

impl DeployEndpoint {
    pub(crate) const fn path(self) -> &'static str {
        match self {
            DeployEndpoint::Negotiate => "/_deploy/negotiate",
            DeployEndpoint::Upload => "/_deploy/upload",
            DeployEndpoint::Build => "/_deploy/build",
        }
    }
}

impl fmt::Display for DeployEndpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.path())
    }
}

// ===========================================================================
// Typed Errors (Rules 3, 19)
// ===========================================================================

/// Loud, typed refusal for `blaze deploy` (rules 3 & 19).
#[derive(Debug)]
pub enum DeployError {
    Usage(&'static str),
    InvalidAppName { raw: std::string::String, err: AppNameError },
    InvalidDomain { raw: std::string::String, err: DomainError },
    InvalidServerUrl { url: std::string::String, why: &'static str },
    InvalidToken { why: &'static str },
    MissingManifest { project: std::string::String },
    InvalidManifestToml { why: std::string::String },
    MissingPackageName,
    DuplicatePath { path: std::string::String },
    InvalidSnapshotPath { path: std::string::String },
    TooManyFiles { count: usize, max: usize },
    FileTooLarge { path: std::string::String, size: u64, max: u64 },
    SnapshotTooLarge { total: u64, max: u64 },
    WalkLimit { why: std::string::String },
    Fs(FsError),
    Path(PathError),
    NoNet,
    #[cfg_attr(feature = "fetch", allow(dead_code, reason = "constructed when built without the `fetch` feature"))]
    UnsupportedTransport { url: std::string::String, why: &'static str },
    NetworkTimeout { endpoint: DeployEndpoint, waited: Duration },
    Network { endpoint: DeployEndpoint, detail: std::string::String },
    Protocol { endpoint: DeployEndpoint, detail: std::string::String },
    ServerRefused { endpoint: DeployEndpoint, status: u16, app: AppName, reason: std::string::String },
    BuildRefused { app: AppName, status: u16, reason: std::string::String },
}

fn owned_heap(s: &str) -> std::string::String {
    std::string::String::from(s)
}

impl fmt::Display for DeployError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DeployError::Usage(msg) => write!(f, "blaze deploy: {msg}"),
            DeployError::InvalidAppName { raw, err } => {
                write!(f, "blaze deploy: invalid app name `{raw}`: {err}")
            }
            DeployError::InvalidDomain { raw, err } => {
                write!(f, "blaze deploy: invalid domain `{raw}`: {err}")
            }
            DeployError::InvalidServerUrl { url, why } => {
                write!(f, "blaze deploy: invalid server URL `{url}`: {why}")
            }
            DeployError::InvalidToken { why } => {
                f.write_str("blaze deploy: invalid auth token: ")?;
                f.write_str(why)
            }
            DeployError::MissingManifest { project } => {
                write!(f, "blaze deploy: `{project}` has no `Cargo.toml` at its root")
            }
            DeployError::InvalidManifestToml { why } => {
                write!(f, "blaze deploy: failed to parse `Cargo.toml`: {why}")
            }
            DeployError::MissingPackageName => {
                f.write_str("blaze deploy: `Cargo.toml` has no `[package] name`; pass `--app <name>` explicitly")
            }
            DeployError::DuplicatePath { path } => {
                write!(f, "blaze deploy: duplicate relative file path `{path}` in snapshot")
            }
            DeployError::InvalidSnapshotPath { path } => {
                write!(f, "blaze deploy: non-relative or invalid POSIX path `{path}` refused in snapshot")
            }
            DeployError::TooManyFiles { count, max } => {
                write!(f, "blaze deploy: snapshot reached {count} files (limit {max})")
            }
            DeployError::FileTooLarge { path, size, max } => {
                write!(f, "blaze deploy: `{path}` is {size} bytes, exceeding per-file limit of {max} bytes")
            }
            DeployError::SnapshotTooLarge { total, max } => {
                write!(f, "blaze deploy: total source size {total} bytes exceeds snapshot limit of {max} bytes")
            }
            DeployError::WalkLimit { why } => write!(f, "blaze deploy: directory walk stopped: {why}"),
            DeployError::Fs(err) => write!(f, "blaze deploy: filesystem error: {err}"),
            DeployError::Path(err) => write!(f, "blaze deploy: invalid path: {err}"),
            DeployError::NoNet => f.write_str("blaze deploy: network capability is unavailable"),
            DeployError::UnsupportedTransport { url, why } => {
                write!(f, "blaze deploy: cannot reach `{url}`: {why}")
            }
            DeployError::NetworkTimeout { endpoint, waited } => {
                write!(f, "blaze deploy: `{endpoint}` timed out after {waited:?} (rule bounded-progress)")
            }
            DeployError::Network { endpoint, detail } => {
                write!(f, "blaze deploy: `{endpoint}` transport failed: {detail}")
            }
            DeployError::Protocol { endpoint, detail } => {
                write!(f, "blaze deploy: `{endpoint}` protocol error: {detail}")
            }
            DeployError::ServerRefused { endpoint, status, app, reason } => {
                write!(f, "blaze deploy: `{endpoint}` refused `{app}` (HTTP {status}): {reason}")
            }
            DeployError::BuildRefused { app, status, reason } => {
                write!(f, "blaze deploy: server refused build for `{app}` (HTTP {status}): {reason}")
            }
        }
    }
}

impl core::error::Error for DeployError {}

fn box_err(err: DeployError, heap: &'static blaze_own::Heap) -> CliError {
    CliError::Deploy(blaze_own::Box::new_in(err, heap.alloc()))
}

// ===========================================================================
// Sans-IO Code-DB Snapshot & Inclusion/Exclusion Rules
// ===========================================================================

/// Returns `true` when `name` is an excluded directory at any depth.
pub(crate) fn is_excluded_dir(name: &str) -> bool {
    EXCLUDED_DIRS.contains(&name)
}

/// Validates that `rel_path` is a strictly relative POSIX path (no leading/trailing `/`,
/// no `\`, no empty `//`, no `.` or `..` components).
pub(crate) fn is_valid_relative_posix_path(rel_path: &str) -> bool {
    if rel_path.is_empty()
        || rel_path.starts_with('/')
        || rel_path.ends_with('/')
        || rel_path.contains('\\')
    {
        return false;
    }
    for segment in rel_path.split('/') {
        if segment.is_empty() || segment == "." || segment == ".." {
            return false;
        }
    }
    true
}

/// Pure inclusion predicate for source files belonging to a deploy snapshot:
/// - Must be a valid relative POSIX path with zero excluded directory components
///   (`.git`, `target`, `.blaze`, `node_modules`).
/// - Includes top-level `Cargo.toml`, `Cargo.lock`, `build.rs`, and all regular files under
///   `src/**` and `crates/**`.
pub(crate) fn should_include_path(rel_path: &str) -> bool {
    if !is_valid_relative_posix_path(rel_path) {
        return false;
    }
    let mut parts = rel_path.split('/');
    let Some(first) = parts.next() else {
        return false;
    };
    if is_excluded_dir(first) {
        return false;
    }
    match parts.next() {
        None => matches!(first, "Cargo.toml" | "Cargo.lock" | "build.rs"),
        Some(second) => {
            if !matches!(first, "src" | "crates") {
                return false;
            }
            if is_excluded_dir(second) {
                return false;
            }
            for seg in parts {
                if is_excluded_dir(seg) {
                    return false;
                }
            }
            true
        }
    }
}

/// One content-addressed file in a [`DeploySnapshot`].
pub(crate) struct SnapshotFile<'a> {
    pub(crate) path: Guarded<'a, CapString>,
    pub(crate) digest: FileDigest,
    pub(crate) size: u64,
    pub(crate) bytes: Scratch<'a, u8>,
}

/// Deterministic, sorted, content-addressed source snapshot of a Rust/Blaze project.
pub(crate) struct DeploySnapshot<'a> {
    pub(crate) files: Scratch<'a, SnapshotFile<'a>>,
    pub(crate) total_bytes: u64,
    pub(crate) manifest_digest: ManifestDigest,
}

impl<'a> DeploySnapshot<'a> {
    /// Builds a deterministic sorted [`DeploySnapshot`] from `(relative_posix_path, bytes)` items.
    ///
    /// - Validates every path is strictly relative POSIX (never host absolute).
    /// - Computes each file's BLAKE3 digest and sorts strictly by POSIX path byte order.
    /// - Refuses duplicate paths and enforces file-count / byte caps.
    /// - Computes the aggregate domain-separated BLAKE3 [`ManifestDigest`].
    pub(crate) fn from_entries_in(
        mut raw_entries: Scratch<'a, (Guarded<'a, CapString>, Scratch<'a, u8>)>,
        alloc: Alloc<'a>,
    ) -> Result<Self, DeployError> {
        if raw_entries.len() > MAX_DEPLOY_FILES {
            return Err(DeployError::TooManyFiles { count: raw_entries.len(), max: MAX_DEPLOY_FILES });
        }
        let mut files = with alloc = alloc { Scratch::with_capacity(raw_entries.len()) };
        let mut total_bytes: u64 = 0;
        raw_entries.reverse();
        while let Some((path, bytes)) = raw_entries.pop() {
            if !is_valid_relative_posix_path(path.0.as_str()) {
                return Err(DeployError::InvalidSnapshotPath { path: owned_heap(path.0.as_str()) });
            }
            let size = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
            if size > MAX_DEPLOY_FILE_BYTES {
                return Err(DeployError::FileTooLarge {
                    path: owned_heap(path.0.as_str()),
                    size,
                    max: MAX_DEPLOY_FILE_BYTES,
                });
            }
            total_bytes = total_bytes.saturating_add(size);
            if total_bytes > MAX_DEPLOY_TOTAL_BYTES {
                return Err(DeployError::SnapshotTooLarge {
                    total: total_bytes,
                    max: MAX_DEPLOY_TOTAL_BYTES,
                });
            }
            let digest = FileDigest::hash_bytes(bytes.as_slice());
            with alloc = alloc { files.push(SnapshotFile { path, digest, size, bytes }); }
        }

        files.sort_unstable_by(|a, b| a.path.0.as_str().as_bytes().cmp(b.path.0.as_str().as_bytes()));

        for pair in files.as_slice().windows(2) {
            if pair[0].path.0.as_str() == pair[1].path.0.as_str() {
                return Err(DeployError::DuplicatePath { path: owned_heap(pair[0].path.0.as_str()) });
            }
        }

        let manifest_digest = compute_manifest_digest(files.as_slice());
        Ok(Self { files, total_bytes, manifest_digest })
    }

    /// Returns the raw bytes of `Cargo.toml` at the snapshot root, if present.
    pub(crate) fn root_cargo_toml(&self) -> Option<&[u8]> {
        self.files
            .iter()
            .find(|f| f.path.0.as_str() == "Cargo.toml")
            .map(|f| f.bytes.as_slice())
    }

    /// Finds the first file in the snapshot matching `digest`.
    pub(crate) fn find_by_digest(&self, digest: FileDigest) -> Option<&SnapshotFile<'a>> {
        self.files.iter().find(|f| f.digest == digest)
    }
}

/// Computes the deterministic domain-separated BLAKE3 digest of a sorted file manifest.
fn compute_manifest_digest(sorted_files: &[SnapshotFile<'_>]) -> ManifestDigest {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(MANIFEST_DIGEST_DOMAIN);
    let count = u64::try_from(sorted_files.len()).unwrap_or(u64::MAX);
    hasher.update(&count.to_le_bytes());
    for file in sorted_files {
        let path_bytes = file.path.0.as_str().as_bytes();
        let path_len = u64::try_from(path_bytes.len()).unwrap_or(u64::MAX);
        hasher.update(&path_len.to_le_bytes());
        hasher.update(path_bytes);
        hasher.update(&file.digest.0);
        hasher.update(&file.size.to_le_bytes());
    }
    ManifestDigest(hasher.finalize())
}

/// Extracts `[package] name` from `Cargo.toml` bytes using `blaze-toml` (zero fallback).
pub(crate) fn parse_package_name_from_cargo_toml<'a>(
    toml_bytes: &[u8],
    alloc: Alloc<'a>,
) -> Result<Guarded<'a, CapString>, DeployError> {
    let text = core::str::from_utf8(toml_bytes).map_err(|_| DeployError::InvalidManifestToml {
        why: owned_heap("Cargo.toml is not valid UTF-8"),
    })?;
    let parsed = blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, alloc, |doc| {
        doc.root()
            .get("package")
            .and_then(|pkg| pkg.get("name"))
            .and_then(|name| name.as_str())
            .map(|name| with alloc = alloc { guard(CapString::from_str(name), alloc) })
    })
    .map_err(|err| DeployError::InvalidManifestToml {
        why: std::format!("{err}"),
    })?;
    parsed.ok_or(DeployError::MissingPackageName)
}

/// Resolves the deploy server URL with explicit precedence (zero ambient env reads, rule 75):
/// 1. `--server <url>` flag
/// 2. `BLAZE_DEPLOY_URL` from explicit `env`
/// 3. `DEFAULT_SERVER_URL` (`http://127.0.0.1:8080`)
pub(crate) fn resolve_server_url_raw<'a>(
    flag: Option<&'a str>,
    env_url: Option<&'a str>,
) -> &'a str {
    if let Some(url) = flag {
        return url;
    }
    if let Some(url) = env_url.filter(|v| !v.trim().is_empty()) {
        return url;
    }
    DEFAULT_SERVER_URL
}

/// Resolves the optional deploy bearer token with explicit precedence (zero ambient env reads,
/// rule 75):
/// 1. `--token <token>` flag (validated strictly; empty or invalid value is refused loudly)
/// 2. `BLAZE_DEPLOY_TOKEN` from explicit `env` (blank treated as unset; invalid chars refused)
/// 3. `None` (no `Authorization` header sent)
pub(crate) fn resolve_deploy_token_in<'a>(
    flag: Option<&str>,
    env_token: Option<&str>,
    alloc: Alloc<'a>,
) -> Result<Option<DeployToken<'a>>, DeployError> {
    if let Some(raw) = flag {
        return DeployToken::parse_in(raw, alloc).map(Some);
    }
    if let Some(raw) = env_token.filter(|v| !v.trim().is_empty()) {
        return DeployToken::parse_in(raw, alloc).map(Some);
    }
    Ok(None)
}

// ===========================================================================
// Sans-IO Protocol Codecs & State Machine (`DeployProtocol`)
// ===========================================================================

/// One deduplicated blob scheduled for upload after `/_deploy/negotiate`.
pub(crate) struct UploadPlan<'a, 's, 'data> {
    pub(crate) unique_blobs: Scratch<'a, &'s SnapshotFile<'data>>,
    pub(crate) synced_files: usize,
    pub(crate) synced_bytes: u64,
}

/// Plans the minimal upload set from the server's `missing` BLAKE3 list.
///
/// Refuses any digest not present in `snapshot` loudly (rule 3) and deduplicates repeated
/// digests so identical files are uploaded once in deterministic snapshot order.
pub(crate) fn plan_upload_delta<'a, 's, 'data>(
    snapshot: &'s DeploySnapshot<'data>,
    missing: &[FileDigest],
    alloc: Alloc<'a>,
) -> Result<UploadPlan<'a, 's, 'data>, DeployError> {
    // Verify every digest the server requested actually exists in our snapshot.
    for &digest in missing {
        if snapshot.find_by_digest(digest).is_none() {
            return Err(DeployError::Protocol {
                endpoint: DeployEndpoint::Negotiate,
                detail: std::format!(
                    "server requested unknown blob digest `{digest}` not present in local snapshot"
                ),
            });
        }
    }

    let mut unique_blobs: crate::guarded::Scratch<'_, &SnapshotFile<'_>> =
        with alloc = alloc { crate::guarded::Scratch::new() };
    let mut synced_files: usize = 0;
    let mut synced_bytes: u64 = 0;

    // Walk snapshot in deterministic sorted order; count every snapshot file whose digest is missing,
    // while adding each distinct missing blob at most once.
    for file in snapshot.files.iter() {
        if !missing.contains(&file.digest) {
            continue;
        }
        synced_files += 1;
        if !unique_blobs.iter().any(|existing| (*existing).digest == file.digest) {
            synced_bytes = synced_bytes.saturating_add(file.size);
            with alloc = alloc { unique_blobs.push(file); }
        }
    }

    Ok(UploadPlan { unique_blobs, synced_files, synced_bytes })
}

fn copy_bytes<'a>(bytes: &[u8]) -> Scratch<'a, u8> using alloc: Alloc<'a> {
    let mut copy = Scratch::with_capacity(bytes.len());
    copy.extend_from_slice(bytes);
    copy
}

/// Encodes Step 1 (`POST /_deploy/negotiate`) JSON payload deterministically:
/// `{"app":"<app>","files":[{"path":"...","blake3":"...","size":N},...]}`.
pub(crate) fn encode_negotiate_request_in<'a>(
    app: &AppName,
    snapshot: &DeploySnapshot<'_>,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, u8>, DeployError> {
    let mut out = OwnString::new_in(alloc);
    let mut w = JsonWriter::new_in(&mut out, alloc);
    let map_err = |err: bstd::json::StreamError| DeployError::Protocol {
        endpoint: DeployEndpoint::Negotiate,
        detail: std::format!("failed to encode negotiate JSON: {err:?}"),
    };
    w.event(&Event::StartMap).map_err(map_err)?;
    w.event(&Event::Key(JsonStr::plain("app"))).map_err(map_err)?;
    w.event(&Event::Text(JsonStr::plain(app.as_str()))).map_err(map_err)?;
    w.event(&Event::Key(JsonStr::plain("files"))).map_err(map_err)?;
    w.event(&Event::StartList).map_err(map_err)?;
    for file in snapshot.files.iter() {
        let hex_arr = file.digest.to_hex_array();
        let hex_str = core::str::from_utf8(&hex_arr).expect("hex digits are ASCII");
        w.event(&Event::StartMap).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("path"))).map_err(map_err)?;
        w.event(&Event::Text(JsonStr::plain(file.path.0.as_str()))).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("blake3"))).map_err(map_err)?;
        w.event(&Event::Text(JsonStr::plain(hex_str))).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("size"))).map_err(map_err)?;
        w.event(&Event::Int(bstd::data::Int::from(file.size))).map_err(map_err)?;
        w.event(&Event::EndMap).map_err(map_err)?;
    }
    w.event(&Event::EndList).map_err(map_err)?;
    w.event(&Event::EndMap).map_err(map_err)?;
    w.finish().map_err(map_err)?;

    Ok(with alloc = alloc { copy_bytes(out.as_bytes()) })
}

/// Encodes Step 2 (`POST /_deploy/upload`) JSON payload deterministically:
/// `{"app":"<app>","blobs":[{"blake3":"...","size":N,"content_base64":"..."},...]}`.
pub(crate) fn encode_upload_request_in<'a>(
    app: &AppName,
    blobs: &[&SnapshotFile<'_>],
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, u8>, DeployError> {
    let mut out = OwnString::new_in(alloc);
    let mut w = JsonWriter::new_in(&mut out, alloc);
    let map_err = |err: bstd::json::StreamError| DeployError::Protocol {
        endpoint: DeployEndpoint::Upload,
        detail: std::format!("failed to encode upload JSON: {err:?}"),
    };
    w.event(&Event::StartMap).map_err(map_err)?;
    w.event(&Event::Key(JsonStr::plain("app"))).map_err(map_err)?;
    w.event(&Event::Text(JsonStr::plain(app.as_str()))).map_err(map_err)?;
    w.event(&Event::Key(JsonStr::plain("blobs"))).map_err(map_err)?;
    w.event(&Event::StartList).map_err(map_err)?;
    for file in blobs {
        let hex_arr = file.digest.to_hex_array();
        let hex_str = core::str::from_utf8(&hex_arr).expect("hex digits are ASCII");
        let encoded = bstd::base64::STANDARD.encode_in(file.bytes.as_slice(), alloc);
        w.event(&Event::StartMap).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("blake3"))).map_err(map_err)?;
        w.event(&Event::Text(JsonStr::plain(hex_str))).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("size"))).map_err(map_err)?;
        w.event(&Event::Int(bstd::data::Int::from(file.size))).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("content_base64"))).map_err(map_err)?;
        w.event(&Event::Text(JsonStr::plain(encoded.as_str()))).map_err(map_err)?;
        w.event(&Event::EndMap).map_err(map_err)?;
    }
    w.event(&Event::EndList).map_err(map_err)?;
    w.event(&Event::EndMap).map_err(map_err)?;
    w.finish().map_err(map_err)?;

    Ok(with alloc = alloc { copy_bytes(out.as_bytes()) })
}

/// Encodes Step 3 (`POST /_deploy/build`) JSON payload deterministically:
/// `{"app":"<app>","domain":"<domain>","manifest_digest":"<hex>","files":[...]}`.
pub(crate) fn encode_build_request_in<'a>(
    app: &AppName,
    domain: &DeployDomain,
    snapshot: &DeploySnapshot<'_>,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, u8>, DeployError> {
    let mut out = OwnString::new_in(alloc);
    let mut w = JsonWriter::new_in(&mut out, alloc);
    let map_err = |err: bstd::json::StreamError| DeployError::Protocol {
        endpoint: DeployEndpoint::Build,
        detail: std::format!("failed to encode build JSON: {err:?}"),
    };
    let manifest_hex_arr: [u8; 64] = blaze_hex::encode_array(&snapshot.manifest_digest.0);
    let manifest_hex = core::str::from_utf8(&manifest_hex_arr).expect("hex digits are ASCII");

    w.event(&Event::StartMap).map_err(map_err)?;
    w.event(&Event::Key(JsonStr::plain("app"))).map_err(map_err)?;
    w.event(&Event::Text(JsonStr::plain(app.as_str()))).map_err(map_err)?;
    w.event(&Event::Key(JsonStr::plain("domain"))).map_err(map_err)?;
    w.event(&Event::Text(JsonStr::plain(domain.as_str()))).map_err(map_err)?;
    w.event(&Event::Key(JsonStr::plain("manifest_digest"))).map_err(map_err)?;
    w.event(&Event::Text(JsonStr::plain(manifest_hex))).map_err(map_err)?;
    w.event(&Event::Key(JsonStr::plain("files"))).map_err(map_err)?;
    w.event(&Event::StartList).map_err(map_err)?;
    for file in snapshot.files.iter() {
        let hex_arr = file.digest.to_hex_array();
        let hex_str = core::str::from_utf8(&hex_arr).expect("hex digits are ASCII");
        w.event(&Event::StartMap).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("path"))).map_err(map_err)?;
        w.event(&Event::Text(JsonStr::plain(file.path.0.as_str()))).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("blake3"))).map_err(map_err)?;
        w.event(&Event::Text(JsonStr::plain(hex_str))).map_err(map_err)?;
        w.event(&Event::Key(JsonStr::plain("size"))).map_err(map_err)?;
        w.event(&Event::Int(bstd::data::Int::from(file.size))).map_err(map_err)?;
        w.event(&Event::EndMap).map_err(map_err)?;
    }
    w.event(&Event::EndList).map_err(map_err)?;
    w.event(&Event::EndMap).map_err(map_err)?;
    w.finish().map_err(map_err)?;

    Ok(with alloc = alloc { copy_bytes(out.as_bytes()) })
}

/// Extracts an `"error"` string field from a JSON error body, or falls back to trimmed UTF-8 text.
fn extract_error_reason(body: &[u8], alloc: Alloc<'_>) -> std::string::String {
    if let Ok(Value::Map(ref map)) = read_json_in(body, JsonLimits::SHIPPED, alloc) {
        if let Some(Value::Text(err)) = map.get("error") {
            let message = err.as_str().trim();
            if !message.is_empty() {
                return owned_heap(message);
            }
        }
    }
    match core::str::from_utf8(body) {
        Ok(text) if !text.trim().is_empty() => owned_heap(text.trim()),
        _ => owned_heap("server returned empty or non-UTF-8 error body"),
    }
}

/// Decodes Step 1 response: `{"missing": ["<64-hex>", ...]}`.
pub(crate) fn decode_negotiate_response_in<'a>(
    body: &[u8],
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, FileDigest>, DeployError> {
    let val = read_json_in(body, JsonLimits::SHIPPED, alloc).map_err(|err| DeployError::Protocol {
        endpoint: DeployEndpoint::Negotiate,
        detail: std::format!("invalid JSON in negotiate response: {err}"),
    })?;
    let Value::Map(ref map) = val else {
        return Err(DeployError::Protocol {
            endpoint: DeployEndpoint::Negotiate,
            detail: owned_heap("expected JSON object in negotiate response"),
        });
    };
    let Some(Value::List(items)) = map.get("missing") else {
        return Err(DeployError::Protocol {
            endpoint: DeployEndpoint::Negotiate,
            detail: owned_heap("negotiate response missing required `missing` array"),
        });
    };
    let mut out = with alloc = alloc { Scratch::with_capacity(items.len()) };
    for (idx, item) in items.iter().enumerate() {
        let Value::Text(hex) = item else {
            return Err(DeployError::Protocol {
                endpoint: DeployEndpoint::Negotiate,
                detail: std::format!("negotiate `missing[{idx}]` is not a hex string"),
            });
        };
        let digest = FileDigest::from_lower_hex(hex.as_str()).map_err(|err| DeployError::Protocol {
            endpoint: DeployEndpoint::Negotiate,
            detail: std::format!("negotiate `missing[{idx}]` is not a valid 64-char lowercase BLAKE3 hex digest: {err}"),
        })?;
        with alloc = alloc { out.push(digest); }
    }
    Ok(out)
}

/// Decodes Step 2 response: `{"ok": true, ...}`.
pub(crate) fn decode_upload_response(
    app: &AppName,
    status: u16,
    body: &[u8],
    alloc: Alloc<'_>,
) -> Result<(), DeployError> {
    if status != 200 {
        return Err(DeployError::ServerRefused {
            endpoint: DeployEndpoint::Upload,
            status,
            app: app.clone(),
            reason: extract_error_reason(body, alloc),
        });
    }
    let val = read_json_in(body, JsonLimits::SHIPPED, alloc).map_err(|err| DeployError::Protocol {
        endpoint: DeployEndpoint::Upload,
        detail: std::format!("invalid JSON in upload response: {err}"),
    })?;
    let Value::Map(ref map) = val else {
        return Err(DeployError::Protocol {
            endpoint: DeployEndpoint::Upload,
            detail: owned_heap("expected JSON object in upload response"),
        });
    };
    match map.get("ok") {
        Some(Value::Bool(true)) => Ok(()),
        Some(Value::Bool(false)) => Err(DeployError::ServerRefused {
            endpoint: DeployEndpoint::Upload,
            status,
            app: app.clone(),
            reason: extract_error_reason(body, alloc),
        }),
        _ => Err(DeployError::Protocol {
            endpoint: DeployEndpoint::Upload,
            detail: owned_heap("upload response missing required boolean `ok` field"),
        }),
    }
}

/// Decoded Step 3 (`/_deploy/build`) server response on success.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct BuildResponse<'a> {
    pub(crate) app: Guarded<'a, CapString>,
    pub(crate) url: Guarded<'a, CapString>,
    pub(crate) code_digest: Guarded<'a, CapString>,
    pub(crate) generation: u64,
    pub(crate) migrated_instances: u64,
}

/// Decodes Step 3 response: `{ ok, app, url, code_digest, generation, migrated_instances, error? }`.
pub(crate) fn decode_build_response_in<'a>(
    expected_app: &AppName,
    status: u16,
    body: &[u8],
    alloc: Alloc<'a>,
) -> Result<BuildResponse<'a>, DeployError> {
    let parsed = read_json_in(body, JsonLimits::SHIPPED, alloc);
    let val = match parsed {
        Ok(val) => val,
        Err(err) => {
            if status != 200 {
                return Err(DeployError::BuildRefused {
                    app: expected_app.clone(),
                    status,
                    reason: extract_error_reason(body, alloc),
                });
            }
            return Err(DeployError::Protocol {
                endpoint: DeployEndpoint::Build,
                detail: std::format!("invalid JSON in build response: {err}"),
            });
        }
    };
    let Value::Map(ref map) = val else {
        if status != 200 {
            return Err(DeployError::BuildRefused {
                app: expected_app.clone(),
                status,
                reason: extract_error_reason(body, alloc),
            });
        }
        return Err(DeployError::Protocol {
            endpoint: DeployEndpoint::Build,
            detail: owned_heap("expected JSON object in build response"),
        });
    };

    let ok = match map.get("ok") {
        Some(Value::Bool(b)) => *b,
        _ if status != 200 => false,
        _ => {
            return Err(DeployError::Protocol {
                endpoint: DeployEndpoint::Build,
                detail: owned_heap("build response missing required boolean `ok` field"),
            });
        }
    };

    if status != 200 || !ok {
        let reason = match map.get("error") {
            Some(Value::Text(err)) if !err.as_str().trim().is_empty() => owned_heap(err.as_str().trim()),
            _ => extract_error_reason(body, alloc),
        };
        return Err(DeployError::BuildRefused {
            app: expected_app.clone(),
            status,
            reason,
        });
    }

    let req_str = |key: &str| -> Result<Guarded<'a, CapString>, DeployError> {
        match map.get(key) {
            Some(Value::Text(s)) if !s.as_str().is_empty() => {
                Ok(with alloc = alloc { guard(CapString::from_str(s.as_str()), alloc) })
            }
            _ => Err(DeployError::Protocol {
                endpoint: DeployEndpoint::Build,
                detail: std::format!("build response missing required non-empty string `{key}`"),
            }),
        }
    };
    let req_u64 = |key: &str| -> Result<u64, DeployError> {
        match map.get(key) {
            Some(Value::Int(n)) => n.as_u64().ok_or_else(|| DeployError::Protocol {
                endpoint: DeployEndpoint::Build,
                detail: std::format!("build response field `{key}` must be a non-negative integer"),
            }),
            _ => Err(DeployError::Protocol {
                endpoint: DeployEndpoint::Build,
                detail: std::format!("build response missing required integer `{key}`"),
            }),
        }
    };

    let app = req_str("app")?;
    if app.as_str() != expected_app.as_str() {
        return Err(DeployError::Protocol {
            endpoint: DeployEndpoint::Build,
            detail: std::format!(
                "build response app mismatch: expected `{}`, server answered `{}`",
                expected_app.as_str(),
                app.as_str()
            ),
        });
    }
    let url = req_str("url")?;
    let code_digest = req_str("code_digest")?;
    let generation = req_u64("generation")?;
    let migrated_instances = req_u64("migrated_instances")?;

    Ok(BuildResponse { app, url, code_digest, generation, migrated_instances })
}

/// Final outcome of a completed [`DeployProtocol`] session.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct DeployOutcome<'a> {
    pub(crate) app: AppName,
    pub(crate) url: Guarded<'a, CapString>,
    pub(crate) code_digest: Guarded<'a, CapString>,
    pub(crate) generation: u64,
    pub(crate) migrated_instances: u64,
    pub(crate) synced_files: usize,
    pub(crate) total_files: usize,
    pub(crate) synced_bytes: u64,
    pub(crate) uploaded_blobs: usize,
}

/// Next action emitted by [`DeployProtocol`].
pub(crate) enum DeployStep<'a> {
    /// Driver must POST `body` (`application/json`) to `endpoint` and feed the HTTP `(status, body)`
    /// back into [`DeployProtocol::on_response`].
    Post { endpoint: DeployEndpoint, body: Scratch<'a, u8> },
    /// Protocol completed cleanly.
    Done(DeployOutcome<'a>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ProtocolPhase {
    Init,
    AwaitingNegotiate,
    AwaitingUpload,
    AwaitingBuild,
    Finished,
}

/// Pure sans-IO state machine for the 3-step content-addressed deploy sync protocol.
pub(crate) struct DeployProtocol<'a, 's, 'data> {
    app: AppName,
    domain: DeployDomain,
    snapshot: &'s DeploySnapshot<'data>,
    alloc: Alloc<'a>,
    phase: ProtocolPhase,
    synced_files: usize,
    synced_bytes: u64,
    uploaded_blobs: usize,
}

impl<'a, 's, 'data> DeployProtocol<'a, 's, 'data> {
    pub(crate) fn new(
        app: AppName,
        domain: DeployDomain,
        snapshot: &'s DeploySnapshot<'data>,
        alloc: Alloc<'a>,
    ) -> Self {
        Self {
            app,
            domain,
            snapshot,
            alloc,
            phase: ProtocolPhase::Init,
            synced_files: 0,
            synced_bytes: 0,
            uploaded_blobs: 0,
        }
    }

    /// Emits Step 1 (`POST /_deploy/negotiate`).
    pub(crate) fn start(&mut self) -> Result<DeployStep<'a>, DeployError> {
        if self.phase != ProtocolPhase::Init {
            return Err(DeployError::Protocol {
                endpoint: DeployEndpoint::Negotiate,
                detail: owned_heap("DeployProtocol::start called more than once"),
            });
        }
        let body = encode_negotiate_request_in(&self.app, self.snapshot, self.alloc)?;
        self.phase = ProtocolPhase::AwaitingNegotiate;
        Ok(DeployStep::Post { endpoint: DeployEndpoint::Negotiate, body })
    }

    /// Advances the state machine with the HTTP `(status, body)` reply to the last emitted step.
    pub(crate) fn on_response(&mut self, status: u16, body: &[u8]) -> Result<DeployStep<'a>, DeployError> {
        match self.phase {
            ProtocolPhase::AwaitingNegotiate => {
                if status != 200 {
                    return Err(DeployError::ServerRefused {
                        endpoint: DeployEndpoint::Negotiate,
                        status,
                        app: self.app.clone(),
                        reason: extract_error_reason(body, self.alloc),
                    });
                }
                let missing = decode_negotiate_response_in(body, self.alloc)?;
                let plan = plan_upload_delta(self.snapshot, missing.as_slice(), self.alloc)?;
                self.synced_files = plan.synced_files;
                self.synced_bytes = plan.synced_bytes;
                self.uploaded_blobs = plan.unique_blobs.len();

                if plan.unique_blobs.is_empty() {
                    // Zero missing blobs: skip `/_deploy/upload` completely!
                    let build_body = encode_build_request_in(&self.app, &self.domain, self.snapshot, self.alloc)?;
                    self.phase = ProtocolPhase::AwaitingBuild;
                    Ok(DeployStep::Post { endpoint: DeployEndpoint::Build, body: build_body })
                } else {
                    let upload_body = encode_upload_request_in(&self.app, plan.unique_blobs.as_slice(), self.alloc)?;
                    self.phase = ProtocolPhase::AwaitingUpload;
                    Ok(DeployStep::Post { endpoint: DeployEndpoint::Upload, body: upload_body })
                }
            }
            ProtocolPhase::AwaitingUpload => {
                decode_upload_response(&self.app, status, body, self.alloc)?;
                let build_body = encode_build_request_in(&self.app, &self.domain, self.snapshot, self.alloc)?;
                self.phase = ProtocolPhase::AwaitingBuild;
                Ok(DeployStep::Post { endpoint: DeployEndpoint::Build, body: build_body })
            }
            ProtocolPhase::AwaitingBuild => {
                let built = decode_build_response_in(&self.app, status, body, self.alloc)?;
                self.phase = ProtocolPhase::Finished;
                Ok(DeployStep::Done(DeployOutcome {
                    app: self.app.clone(),
                    url: built.url,
                    code_digest: built.code_digest,
                    generation: built.generation,
                    migrated_instances: built.migrated_instances,
                    synced_files: self.synced_files,
                    total_files: self.snapshot.files.len(),
                    synced_bytes: self.synced_bytes,
                    uploaded_blobs: self.uploaded_blobs,
                }))
            }
            ProtocolPhase::Init | ProtocolPhase::Finished => Err(DeployError::Protocol {
                endpoint: DeployEndpoint::Build,
                detail: owned_heap("DeployProtocol::on_response called in invalid state"),
            }),
        }
    }
}

// ===========================================================================
// Output Formatters (Pure Sans-IO)
// ===========================================================================

/// Formats a byte count cleanly (`0 B`, `512 B`, `3.1 KiB`, `2.4 MiB`, `1.2 GiB`).
pub(crate) fn format_bytes_human_in<'a>(bytes: u64, alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * 1024;
    const GIB: u64 = 1024 * 1024 * 1024;
    if bytes < KIB {
        format_scratch(alloc, format_args!("{bytes} B"))
    } else if bytes < MIB {
        let tenths = (bytes * 10 + (KIB / 2)) / KIB;
        format_scratch(alloc, format_args!("{}.{} KiB", tenths / 10, tenths % 10))
    } else if bytes < GIB {
        let tenths = (bytes * 10 + (MIB / 2)) / MIB;
        format_scratch(alloc, format_args!("{}.{} MiB", tenths / 10, tenths % 10))
    } else {
        let tenths = (bytes * 10 + (GIB / 2)) / GIB;
        format_scratch(alloc, format_args!("{}.{} GiB", tenths / 10, tenths % 10))
    }
}

/// Formats the concise live deploy summary line.
pub(crate) fn format_deploy_summary_in<'a>(outcome: &DeployOutcome<'_>, alloc: Alloc<'a>) -> Guarded<'a, CapString> {
    let human = format_bytes_human_in(outcome.synced_bytes, alloc);
    format_scratch(alloc, format_args!(
        "synced {}/{} files ({}) -> compiled & verified server-side -> live at {} [gen #{}, {} migrated]",
        outcome.synced_files,
        outcome.total_files,
        human.0.as_str(),
        outcome.url.as_str(),
        outcome.generation,
        outcome.migrated_instances,
    ))
}

/// Formats the `--dry-run` summary line (no network calls).
pub(crate) fn format_dry_run_in<'a>(
    app: &AppName,
    domain: &DeployDomain,
    server: &ServerUrl<'_>,
    snapshot: &DeploySnapshot<'_>,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapString> {
    let human = format_bytes_human_in(snapshot.total_bytes, alloc);
    format_scratch(alloc, format_args!(
        "dry-run: https://{}.{} | {} files ({}, {} B) | manifest {} | server {}",
        app.as_str(),
        domain.as_str(),
        snapshot.files.len(),
        human.0.as_str(),
        snapshot.total_bytes,
        snapshot.manifest_digest,
        server.as_str(),
    ))
}

// ===========================================================================
// Thin IO Driver (Filesystem Walk + Transport Dispatch)
// ===========================================================================

/// Opens the project root directory through `bstd::fs::Fs` (supports `.`, relative paths, and
/// absolute paths).
fn open_project_dir(
    cx: &Cx,
    fs: &Fs,
    path_arg: Option<&str>,
    frame: &Frame,
) -> Result<Dir<ReadWrite>, DeployError> {
    if let Some(raw) = path_arg.filter(|raw| raw.starts_with('/')) {
        let trimmed = raw.trim_end_matches('/');
        let rel_str = trimmed.strip_prefix('/').unwrap_or("");
        if rel_str.is_empty() {
            return Err(DeployError::Usage("cannot deploy `/` directly; pass a project directory"));
        }
        let rel = Path::new(rel_str).map_err(DeployError::Path)?;
        return fs.home(cx, "/", &rel).map_err(|err| DeployError::WalkLimit {
            why: std::format!("cannot open `{raw}`: {err}"),
        });
    }
    match crate::checkout::checkout(path_arg, frame).map_err(DeployError::Path)? {
        crate::checkout::Checkout::Here => Ok(fs.root()),
        crate::checkout::Checkout::Under(rel) => fs.open_dir(cx, &rel).map_err(DeployError::Fs),
    }
}

/// Reads an entire regular file beneath `dir` up to `MAX_DEPLOY_FILE_BYTES`.
fn read_file_bounded<'a>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel: &Path,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, u8>, DeployError> {
    let file = dir.open_read(cx, rel).map_err(DeployError::Fs)?;
    let len_u64 = file.len(cx).map_err(DeployError::Fs)?;
    if len_u64 > MAX_DEPLOY_FILE_BYTES {
        return Err(DeployError::FileTooLarge {
            path: owned_heap(rel.as_str()),
            size: len_u64,
            max: MAX_DEPLOY_FILE_BYTES,
        });
    }
    let len = usize::try_from(len_u64).unwrap_or(usize::MAX);
    let mut buf = with alloc = alloc {
        let mut buf = Scratch::with_capacity(len);
        buf.resize(len, 0u8);
        buf
    };
    let mut filled = 0usize;
    while filled < len {
        let off = u64::try_from(filled).unwrap_or(u64::MAX);
        let Some(dst) = buf.as_mut_slice().get_mut(filled..) else {
            break;
        };
        let n = file.read_into(dst, off).wait(cx).map_err(DeployError::Fs)?;
        if n == 0 {
            break;
        }
        filled += n;
    }
    buf.truncate(filled);
    Ok(buf)
}

/// Walks the project directory deterministically using bounded `Dir::walk` and builds a
/// [`DeploySnapshot`].
fn read_project_snapshot<'a>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    project_label: &str,
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Result<DeploySnapshot<'a>, DeployError> {
    let mut paths = with alloc = alloc { crate::guarded::Scratch::new() };

    let walk_res = dir.walk(cx, None, WALK_LIMITS, frame, |entries, enter| -> Result<(), DeployError> {
        let is_root = entries.folder().is_none();
        for i in 0..entries.len() {
            let name = entries.name(i);
            match entries.kind(i) {
                EntryKind::Dir => {
                    if is_excluded_dir(name) {
                        continue;
                    }
                    if is_root {
                        if matches!(name, "src" | "crates") {
                            enter.enter(i);
                        }
                    } else {
                        enter.enter(i);
                    }
                }
                EntryKind::File => {
                    let path = entries.path(i).map_err(DeployError::Path)?;
                    if !should_include_path(path.as_str()) {
                        continue;
                    }
                    if paths.len() >= MAX_DEPLOY_FILES {
                        return Err(DeployError::TooManyFiles {
                            count: paths.len() + 1,
                            max: MAX_DEPLOY_FILES,
                        });
                    }
                    if entries.len_of(i) > MAX_DEPLOY_FILE_BYTES {
                        return Err(DeployError::FileTooLarge {
                            path: owned_heap(path.as_str()),
                            size: entries.len_of(i),
                            max: MAX_DEPLOY_FILE_BYTES,
                        });
                    }
                    with alloc = alloc { paths.push(path); }
                }
                EntryKind::Link
                | EntryKind::Other
                | EntryKind::Gone
                | EntryKind::Unknown => {}
            }
        }
        Ok(())
    });

    match walk_res {
        Ok(_) => {}
        Err(WalkError::Fs(err)) => return Err(DeployError::Fs(err)),
        Err(WalkError::Name(err)) => return Err(DeployError::Path(err)),
        Err(WalkError::Visit(err)) => return Err(err),
        Err(other @ (WalkError::Limit { .. } | WalkError::NotAFolder { .. } | WalkError::NoSuchEntry { .. })) => {
            return Err(DeployError::WalkLimit { why: std::format!("{other}") });
        }
    }

    let mut raw_entries = with alloc = alloc { Scratch::with_capacity(paths.len()) };
    let mut running_total: u64 = 0;
    for rel in paths.iter() {
        let bytes = read_file_bounded(cx, dir, rel, alloc)?;
        running_total = running_total.saturating_add(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
        if running_total > MAX_DEPLOY_TOTAL_BYTES {
            return Err(DeployError::SnapshotTooLarge {
                total: running_total,
                max: MAX_DEPLOY_TOTAL_BYTES,
            });
        }
        with alloc = alloc {
            raw_entries.push((guard(CapString::from_str(rel.as_str()), alloc), bytes));
        }
    }

    let snapshot = DeploySnapshot::from_entries_in(raw_entries, alloc)?;
    if snapshot.root_cargo_toml().is_none() {
        return Err(DeployError::MissingManifest { project: owned_heap(project_label) });
    }
    Ok(snapshot)
}

/// HTTP reply from a single deploy endpoint exchange.
struct HttpReply<'a> {
    status: u16,
    body: Scratch<'a, u8>,
}

/// Transport abstraction chosen ONCE up front from [`ServerUrl`] (rule 3: no fallback).
enum DeployTransport<'a, 'data> {
    /// Plain `http://<ip>:<port>` directly over `bstd::requests::Http::over` + `bstd::net::Net`.
    BstdHttp {
        cx: &'a Cx,
        http: Http,
        server: &'a ServerUrl<'data>,
        token: Option<&'a DeployToken<'data>>,
    },
    /// `https://...` or DNS hostname over `blaze-http` (`feature = "fetch"`).
    #[cfg(feature = "fetch")]
    BlazeHttp {
        handle: blaze_http::driver::Handle,
        shared: blaze_own::SharedAlloc<'static>,
        server: &'a ServerUrl<'data>,
        token: Option<&'a DeployToken<'data>>,
        next_key: u64,
    },
}

impl<'a, 'data> DeployTransport<'a, 'data> {
    fn open(
        cx: &'a Cx,
        net: Option<&Net>,
        clock: &Clock,
        server: &'a ServerUrl<'data>,
        token: Option<&'a DeployToken<'data>>,
        heap: &'static blaze_own::Heap,
    ) -> Result<Self, DeployError> {
        // Choose transport ONCE up front from stated facts (rule 3).
        if server.scheme() == ServerScheme::Http && server.is_ip_host() {
            let net = net.ok_or(DeployError::NoNet)?;
            let http = Http::over(net, clock, &Roots::none(), DEPLOY_WIRE);
            return Ok(DeployTransport::BstdHttp { cx, http, server, token });
        }

        #[cfg(feature = "fetch")]
        {
            let tls = if server.scheme() == ServerScheme::Https {
                let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
                blaze_http::roots::system(places, heap.alloc()).map_err(|err| {
                    DeployError::Network {
                        endpoint: DeployEndpoint::Negotiate,
                        detail: std::format!("HTTPS TLS root setup failed: {err}"),
                    }
                })?
            } else {
                blaze_http::roots::with_roots(blaze_http::roots::empty_roots()).map_err(|err| {
                    DeployError::Network {
                        endpoint: DeployEndpoint::Negotiate,
                        detail: std::format!("HTTP TLS config setup failed: {err}"),
                    }
                })?
            };
            let shared = heap.shared();
            let config = blaze_http::Config {
                redirects: 0,
                ..blaze_http::Config::new(blaze_http::ConfigOpts {
                    tls,
                    user_agent: USER_AGENT,
                    timeout: DEPLOY_REQUEST_WAIT,
                    alloc: shared,
                })
            };
            let handle = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 2)
                .map_err(|err| DeployError::Network {
                    endpoint: DeployEndpoint::Negotiate,
                    detail: std::format!("blaze-http driver failed to start: {err}"),
                })?;
            Ok(DeployTransport::BlazeHttp { handle, shared, server, token, next_key: 1 })
        }

        #[cfg(not(feature = "fetch"))]
        {
            let _ = (cx, net, clock, token, heap);
            Err(DeployError::UnsupportedTransport {
                url: owned_heap(server.as_str()),
                why: "HTTPS or DNS-hostname deploy targets require `blaze-cli` built with the `fetch` feature; use an `http://<ip>:<port>` URL or rebuild with `fetch`",
            })
        }
    }

    fn post_json<'b>(
        &mut self,
        endpoint: DeployEndpoint,
        body: &[u8],
        alloc: Alloc<'b>,
    ) -> Result<HttpReply<'b>, DeployError> {
        match self {
            DeployTransport::BstdHttp { cx, http, server, token } => {
                let url_str = server.endpoint_url_in(endpoint, alloc);
                let url = Url::parse(url_str.0.as_str()).map_err(|_| DeployError::InvalidServerUrl {
                    url: owned_heap(url_str.0.as_str()),
                    why: "could not form endpoint URL",
                })?;
                let content_type = HttpHeader::new("content-type", "application/json").map_err(|err| {
                    DeployError::Protocol {
                        endpoint,
                        detail: std::format!("invalid content-type header: {err}"),
                    }
                })?;
                let accept = HttpHeader::new("accept", "application/json").map_err(|err| {
                    DeployError::Protocol {
                        endpoint,
                        detail: std::format!("invalid accept header: {err}"),
                    }
                })?;
                let bearer_val = token.map(|t| t.bearer_header_value_in(alloc));
                let auth_header = match bearer_val.as_ref() {
                    Some(val) => Some(HttpHeader::new("authorization", val.0.as_str()).map_err(|_| {
                        DeployError::Protocol {
                            endpoint,
                            detail: owned_heap("invalid authorization header"),
                        }
                    })?),
                    None => None,
                };
                let headers_two = [content_type, accept];
                let headers_three;
                let headers: &[HttpHeader<'_>] = match auth_header {
                    Some(auth) => {
                        headers_three = [content_type, accept, auth];
                        &headers_three
                    }
                    None => &headers_two,
                };
                let req = HttpRequest {
                    method: HttpMethod::Post,
                    url: &url,
                    headers,
                    body,
                    range: None,
                };
                let scratch = Frame::with_reserve(MAX_RESPONSE_BYTES.min(4 << 20), Tag::Other).map_err(|err| {
                    DeployError::Network {
                        endpoint,
                        detail: std::format!("failed to reserve HTTP response frame: {err}"),
                    }
                })?;
                let mut resp_bytes = Bytes::new_in(&scratch, "blaze deploy HTTP response");
                let response = http.request(cx, &req, &mut resp_bytes).map_err(|err| map_bstd_http_err(endpoint, err))?;
                let out = with alloc = alloc { copy_bytes(resp_bytes.as_slice()) };
                Ok(HttpReply { status: response.status, body: out })
            }
            #[cfg(feature = "fetch")]
            DeployTransport::BlazeHttp { handle, shared, server, token, next_key } => {
                let url_str = server.endpoint_url_in(endpoint, alloc);
                let key = *next_key;
                *next_key = next_key.wrapping_add(1);
                let (to, answers) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
                let header_cap = if token.is_some() { 3 } else { 2 };
                let mut req_headers = OwnVec::with_capacity_in(header_cap, *shared);
                req_headers.push((
                    OwnString::from_str_in("content-type", *shared),
                    OwnString::from_str_in("application/json", *shared),
                ));
                req_headers.push((
                    OwnString::from_str_in("accept", *shared),
                    OwnString::from_str_in("application/json", *shared),
                ));
                if let Some(t) = *token {
                    let bearer = t.bearer_header_value_in(alloc);
                    req_headers.push((
                        OwnString::from_str_in("authorization", *shared),
                        OwnString::from_str_in(bearer.0.as_str(), *shared),
                    ));
                }
                let request = Request {
                    method: blaze_http::Method::Post,
                    url: OwnString::from_str_in(url_str.0.as_str(), *shared),
                    range: None,
                    headers: req_headers,
                    body: OwnVec::from_slice_in(body, *shared),
                    gzip: false,
                    most: u64::try_from(MAX_RESPONSE_BYTES).unwrap_or(u64::MAX),
                    https_only: server.scheme() == ServerScheme::Https,
                };
                handle.fetch(request, DEPLOY_REQUEST_WAIT, key, &to);
                drop(to);

                let wait = DEPLOY_REQUEST_WAIT.saturating_add(DEPLOY_MAILBOX_SLACK);
                match mailbox::answer("blaze deploy HTTP response", &answers, wait) {
                    Ok(Some((got_key, fetched))) if got_key == key => match fetched {
                        Fetched::Answered { status, body, .. } => {
                            let out = with alloc = alloc { copy_bytes(body.as_slice()) };
                            Ok(HttpReply { status, body: out })
                        }
                        Fetched::TimedOut => Err(DeployError::NetworkTimeout {
                            endpoint,
                            waited: DEPLOY_REQUEST_WAIT,
                        }),
                        Fetched::Failed(err) => match &err.kind {
                            Kind::NoAnswer { .. } | Kind::Stalled { .. } => {
                                Err(DeployError::NetworkTimeout { endpoint, waited: DEPLOY_REQUEST_WAIT })
                            }
                            _ => Err(DeployError::Network {
                                endpoint,
                                detail: std::format!("{err}"),
                            }),
                        },
                    },
                    Ok(_) => Err(DeployError::Network {
                        endpoint,
                        detail: owned_heap("HTTP driver channel closed without response"),
                    }),
                    Err(_) => Err(DeployError::NetworkTimeout {
                        endpoint,
                        waited: wait,
                    }),
                }
            }
        }
    }
}

fn map_bstd_http_err(endpoint: DeployEndpoint, err: HttpError) -> DeployError {
    match err.kind {
        HttpKind::Silent { waited } => DeployError::NetworkTimeout { endpoint, waited },
        HttpKind::Stopped(bstd::Stopped::Deadline { .. }) => {
            DeployError::NetworkTimeout { endpoint, waited: DEPLOY_REQUEST_WAIT }
        }
        _ => DeployError::Network { endpoint, detail: std::format!("{err}") },
    }
}

/// Drives [`DeployProtocol`] over `transport` in at most [`MAX_PROTOCOL_STEPS`] exchanges.
fn drive_deploy<'a>(
    protocol: &mut DeployProtocol<'a, '_, '_>,
    transport: &mut DeployTransport<'_, '_>,
    alloc: Alloc<'a>,
) -> Result<DeployOutcome<'a>, DeployError> {
    let mut step = protocol.start()?;
    for _ in 0..MAX_PROTOCOL_STEPS {
        match step {
            DeployStep::Done(outcome) => return Ok(outcome),
            DeployStep::Post { endpoint, body } => {
                if let Some(by) = bstd::procs::CancelToken::active().reason() {
                    return Err(DeployError::Network {
                        endpoint,
                        detail: std::format!("interrupted by {}", by.name()),
                    });
                }
                let reply = transport.post_json(endpoint, body.as_slice(), alloc)?;
                step = protocol.on_response(reply.status, reply.body.as_slice())?;
            }
        }
    }
    match step {
        DeployStep::Done(outcome) => Ok(outcome),
        DeployStep::Post { endpoint, .. } => Err(DeployError::Protocol {
            endpoint,
            detail: std::format!("protocol exceeded bound of {MAX_PROTOCOL_STEPS} HTTP steps"),
        }),
    }
}

/// Top-level `blaze deploy` entrypoint dispatched from `main.rs`.
#[expect(clippy::too_many_arguments, reason = "top-level command entrypoint taking explicit capabilities")]
pub(crate) fn command(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&Net>,
    clock: &Clock,
    out: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();

    let mut argv: OwnVec<&str, &Frame> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let spec = BLAZE_APP;
    let parsed = match parse_in(&spec, argv.as_slice().get(1..).unwrap_or(&[]), alloc) {
        Ok(ParseOutcome::Matched(parsed)) => parsed,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(error) => return Err(crate::parse_error_to_cli(error)),
    };

    let positionals = parsed.pre_passthrough_positionals();
    if positionals.len() > 1 {
        return Err(box_err(
            DeployError::Usage("takes at most one project path positional (`blaze deploy [PATH] ...`)"),
            heap,
        ));
    }
    let path_arg = positionals.first().copied();
    let app_flag = parsed.opt("app");
    let server_flag = parsed.opt("server");
    let domain_flag = parsed.opt("domain");
    let token_flag = parsed.opt("token");
    let dry_run = parsed.flag("dry-run");

    // Read `BLAZE_DEPLOY_URL` and `BLAZE_DEPLOY_TOKEN` strictly from explicit `env` capability
    // (rule 75, never `std::env::var`, and never log/print the token).
    let env_server = crate::env_var(env, BLAZE_DEPLOY_URL)?;
    let raw_server = resolve_server_url_raw(server_flag, env_server);
    let server = ServerUrl::parse_in(raw_server, alloc).map_err(|e| box_err(e, heap))?;

    let env_token = crate::env_var(env, BLAZE_DEPLOY_TOKEN)?;
    let token = resolve_deploy_token_in(token_flag, env_token, alloc).map_err(|e| box_err(e, heap))?;

    let raw_domain = domain_flag.unwrap_or(DEFAULT_DOMAIN);
    let domain = DeployDomain::parse(raw_domain).map_err(|err| {
        box_err(DeployError::InvalidDomain { raw: owned_heap(raw_domain), err }, heap)
    })?;

    // Open project root & build deterministic BLAKE3 snapshot.
    let project_label = path_arg.unwrap_or(".");
    let project_dir = open_project_dir(cx, fs, path_arg, frame).map_err(|e| box_err(e, heap))?;
    let snapshot =
        read_project_snapshot(cx, &project_dir, project_label, frame, alloc).map_err(|e| box_err(e, heap))?;

    // Resolve and validate DNS-safe app name (`--app` flag or `[package] name` in `Cargo.toml`).
    let inferred_name = match app_flag {
        Some(_) => None,
        None => {
            let toml_bytes = snapshot.root_cargo_toml().ok_or_else(|| {
                box_err(DeployError::MissingManifest { project: owned_heap(project_label) }, heap)
            })?;
            Some(parse_package_name_from_cargo_toml(toml_bytes, alloc).map_err(|e| box_err(e, heap))?)
        }
    };
    let raw_app = app_flag
        .or_else(|| inferred_name.as_ref().map(|name| name.0.as_str()))
        .ok_or_else(|| box_err(DeployError::MissingPackageName, heap))?;
    let app = AppName::parse_normalized(raw_app).map_err(|err| {
        box_err(DeployError::InvalidAppName { raw: owned_heap(raw_app), err }, heap)
    })?;

    if dry_run {
        let line = format_dry_run_in(&app, &domain, &server, &snapshot, alloc);
        let written = out.line(cx, line.0.as_str());
        drop(line);
        written?;
        return Ok(Status::OK);
    }

    let outcome = {
        let mut transport =
            DeployTransport::open(cx, net, clock, &server, token.as_ref(), heap).map_err(|e| box_err(e, heap))?;
        let mut protocol = DeployProtocol::new(app, domain, &snapshot, alloc);
        drive_deploy(&mut protocol, &mut transport, alloc).map_err(|e| box_err(e, heap))?
    };

    let summary = format_deploy_summary_in(&outcome, alloc);
    let written = out.line(cx, summary.0.as_str());
    drop(summary);
    written?;
    Ok(Status::OK)
}

// ===========================================================================
// Tests: Pure Sans-IO Unit Tests + Localhost Ephemeral Mock Server E2E Tests
// ===========================================================================

#[cfg(test)]
mod tests {
    use core::fmt::Write as _;
    use std::collections::BTreeMap;
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream};
    use std::sync::{Arc, Mutex};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::thread;

    use bstd::args::{ArgList, Args};
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Offers, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::out::{Out, OutSink, Stream};
    use bstd::term::Tty;
    use bstd::test::BUDGET;

    use super::*;

    struct CaptureSink {
        buf: Arc<Mutex<std::vec::Vec<u8>>>,
    }

    impl OutSink for CaptureSink {
        fn write_chunk(&self, _cx: &Cx, bytes: &[u8]) -> Result<(), &'static str> {
            let mut g = self.buf.lock().map_err(|_| "lock poisoned")?;
            g.extend_from_slice(bytes);
            Ok(())
        }
    }

    #[test]
    fn dns_label_validation_and_normalization() {
        // Valid labels and Cargo-name normalization (`A-Z` -> `a-z`, `_` -> `-`).
        assert_eq!(AppName::parse_normalized("my-app").unwrap().as_str(), "my-app");
        assert_eq!(AppName::parse_normalized("My_Cool_App").unwrap().as_str(), "my-cool-app");
        assert_eq!(AppName::parse_normalized("a").unwrap().as_str(), "a");
        assert_eq!(AppName::parse_normalized("app01").unwrap().as_str(), "app01");
        let max_len = "a".repeat(63);
        assert_eq!(AppName::parse_normalized(&max_len).unwrap().as_str(), max_len.as_str());

        // Rejects empty, `..`, `.`, leading/trailing `-` or `_`, >63 chars, and invalid chars.
        assert_eq!(AppName::parse_normalized(""), Err(AppNameError::Empty));
        assert_eq!(AppName::parse_normalized(".."), Err(AppNameError::DotTraversal));
        assert_eq!(AppName::parse_normalized("a..b"), Err(AppNameError::DotTraversal));
        assert_eq!(AppName::parse_normalized("foo.bar"), Err(AppNameError::DotNotAllowed));
        assert_eq!(AppName::parse_normalized("-leading"), Err(AppNameError::LeadingOrTrailingHyphen));
        assert_eq!(AppName::parse_normalized("trailing-"), Err(AppNameError::LeadingOrTrailingHyphen));
        assert_eq!(AppName::parse_normalized("_leading"), Err(AppNameError::LeadingOrTrailingHyphen));
        assert_eq!(AppName::parse_normalized("trailing_"), Err(AppNameError::LeadingOrTrailingHyphen));
        let too_long = "a".repeat(64);
        assert_eq!(
            AppName::parse_normalized(&too_long),
            Err(AppNameError::TooLong { len: 64, max: 63 })
        );
        assert!(matches!(
            AppName::parse_normalized("bad/name"),
            Err(AppNameError::InvalidChar { at: 3, byte: b'/' })
        ));
        assert!(matches!(
            AppName::parse_normalized("bad name"),
            Err(AppNameError::InvalidChar { at: 3, byte: b' ' })
        ));
        assert!(matches!(
            AppName::parse_normalized("bad@host"),
            Err(AppNameError::InvalidChar { at: 3, byte: b'@' })
        ));

        // Domain validation protects `https://<app>.<domain>`.
        assert_eq!(DeployDomain::parse("app.ix.dev").unwrap().as_str(), "app.ix.dev");
        assert_eq!(DeployDomain::parse("Staging.IX.Dev").unwrap().as_str(), "staging.ix.dev");
        assert!(DeployDomain::parse("").is_err());
        assert!(DeployDomain::parse("..").is_err());
        assert!(DeployDomain::parse(".app.ix.dev").is_err());
        assert!(DeployDomain::parse("app..ix.dev").is_err());
        assert!(DeployDomain::parse("https://app.ix.dev").is_err());
        assert!(DeployDomain::parse("bad_label.ix.dev").is_err());
    }

    #[test]
    fn deterministic_blake3_manifest_and_exclusions() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Inclusion & exclusion rules.
        assert!(should_include_path("Cargo.toml"));
        assert!(should_include_path("Cargo.lock"));
        assert!(should_include_path("build.rs"));
        assert!(should_include_path("src/main.rs"));
        assert!(should_include_path("src/nested/mod.rs"));
        assert!(should_include_path("crates/sub/Cargo.toml"));
        assert!(should_include_path("crates/sub/src/lib.rs"));

        assert!(!should_include_path(".git/HEAD"));
        assert!(!should_include_path("target/debug/app"));
        assert!(!should_include_path(".blaze/cache/seg"));
        assert!(!should_include_path("node_modules/pkg/index.js"));
        assert!(!should_include_path("crates/sub/target/debug/lib.rlib"));
        assert!(!should_include_path("src/.git/config"));
        assert!(!should_include_path("/abs/path/src/main.rs"));
        assert!(!should_include_path("../escape/Cargo.toml"));
        assert!(!should_include_path("src/../Cargo.toml"));
        assert!(!should_include_path("README.md"));

        // Order-independent deterministic hashing.
        let manifest = b"[package]\nname = \"demo_app\"\nversion = \"0.1.0\"\n";
        let snap_a = snapshot_fixture(&[
            ("src/main.rs", b"fn main() {}"),
            ("Cargo.toml", manifest),
            ("Cargo.lock", b"version = 4\n"),
        ], alloc);
        let snap_b = snapshot_fixture(&[
            ("Cargo.lock", b"version = 4\n"),
            ("Cargo.toml", manifest),
            ("src/main.rs", b"fn main() {}"),
        ], alloc);

        assert_eq!(snap_a.manifest_digest, snap_b.manifest_digest);
        assert_eq!(snap_a.files.len(), 3);
        assert_eq!(snap_a.files[0].path.0.as_str(), "Cargo.lock");
        assert_eq!(snap_a.files[1].path.0.as_str(), "Cargo.toml");
        assert_eq!(snap_a.files[2].path.0.as_str(), "src/main.rs");
        for (fa, fb) in snap_a.files.iter().zip(snap_b.files.iter()) {
            assert_eq!(fa.path.0.as_str(), fb.path.0.as_str());
            assert_eq!(fa.digest, fb.digest);
            assert_eq!(fa.size, fb.size);
        }

        // Package name extraction from Cargo.toml.
        let pkg = parse_package_name_from_cargo_toml(snap_a.root_cargo_toml().unwrap(), alloc).unwrap();
        assert_eq!(pkg.0.as_str(), "demo_app");
        assert_eq!(AppName::parse_normalized(pkg.0.as_str()).unwrap().as_str(), "demo-app");

        // Changing 1 byte in 1 file changes only that file's digest and the aggregate manifest digest.
        let snap_c = snapshot_fixture(&[
            ("Cargo.lock", b"version = 4\n"),
            ("Cargo.toml", manifest),
            ("src/main.rs", b"fn main() { }"),
        ], alloc);
        assert_ne!(snap_a.manifest_digest, snap_c.manifest_digest);
        assert_eq!(snap_a.files[0].digest, snap_c.files[0].digest);
        assert_eq!(snap_a.files[1].digest, snap_c.files[1].digest);
        assert_ne!(snap_a.files[2].digest, snap_c.files[2].digest);
    }

    fn snapshot_fixture<'a>(entries: &[(&str, &[u8])], alloc: Alloc<'a>) -> DeploySnapshot<'a> {
        let raw_entries = with alloc = alloc {
            let mut raw = Scratch::with_capacity(entries.len());
            for &(path, body) in entries {
                let path = guard(CapString::from_str(path), alloc);
                let mut bytes = Scratch::with_capacity(body.len());
                bytes.extend_from_slice(body);
                raw.push((path, bytes));
            }
            raw
        };
        DeploySnapshot::from_entries_in(raw_entries, alloc).expect("valid deploy snapshot")
    }

    #[test]
    fn protocol_json_codec_and_negotiation_delta() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let snap = snapshot_fixture(&[
            ("Cargo.toml", b"[package]\nname = \"payments\"\n"),
            ("src/a.rs", b"pub const X: u32 = 1;"),
            // Identical content to src/a.rs to verify blob deduplication.
            ("src/b.rs", b"pub const X: u32 = 1;"),
        ], alloc);
        let app = AppName::parse_normalized("payments").unwrap();
        let domain = DeployDomain::parse(DEFAULT_DOMAIN).unwrap();

        // Case 1: Only the duplicate digest is missing -> uploads 1 blob, counts 2 synced files.
        let mut proto = DeployProtocol::new(app.clone(), domain.clone(), &snap, alloc);
        {
            let DeployStep::Post { endpoint, body } = proto.start().unwrap() else {
                panic!("expected negotiate post");
            };
            assert_eq!(endpoint, DeployEndpoint::Negotiate);
            let neg_json = core::str::from_utf8(body.as_slice()).unwrap();
            assert!(neg_json.contains("\"app\":\"payments\""));
            assert!(neg_json.contains("\"path\":\"Cargo.toml\""));
            assert!(neg_json.contains("\"path\":\"src/a.rs\""));
        }

        let shared_digest = snap.files[1].digest;
        let neg_reply = std::format!(r#"{{"missing":["{shared_digest}","{shared_digest}"]}}"#);
        {
            let DeployStep::Post { endpoint, body } = proto.on_response(200, neg_reply.as_bytes()).unwrap() else {
                panic!("expected upload post");
            };
            assert_eq!(endpoint, DeployEndpoint::Upload);
            let up_val = read_json_in(body.as_slice(), JsonLimits::SHIPPED, alloc).unwrap();
            let Value::Map(ref up_map) = up_val else { panic!("expected map") };
            let Some(Value::List(blobs)) = up_map.get("blobs") else { panic!("expected blobs list") };
            assert_eq!(blobs.len(), 1, "identical missing blobs must be deduplicated");
        }

        let DeployStep::Post { endpoint, .. } = proto.on_response(200, br#"{"ok":true,"stored":1}"#).unwrap() else {
            panic!("expected build post");
        };
        assert_eq!(endpoint, DeployEndpoint::Build);

        let build_reply = br#"{"ok":true,"app":"payments","url":"https://payments.app.ix.dev","code_digest":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","generation":2,"migrated_instances":4}"#;
        let DeployStep::Done(outcome) = proto.on_response(200, build_reply).unwrap() else {
            panic!("expected Done");
        };
        assert_eq!(outcome.synced_files, 2);
        assert_eq!(outcome.total_files, 3);
        assert_eq!(outcome.uploaded_blobs, 1);
        assert_eq!(outcome.generation, 2);
        assert_eq!(outcome.migrated_instances, 4);
        let line = format_deploy_summary_in(&outcome, alloc);
        assert_eq!(
            line.0.as_str(),
            "synced 2/3 files (21 B) -> compiled & verified server-side -> live at https://payments.app.ix.dev [gen #2, 4 migrated]"
        );

        // Case 2: 0 missing blobs -> skips upload completely!
        let mut proto2 = DeployProtocol::new(app.clone(), domain.clone(), &snap, alloc);
        let _ = proto2.start().unwrap();
        let DeployStep::Post { endpoint, .. } = proto2.on_response(200, br#"{"missing":[]}"#).unwrap() else {
            panic!("expected direct build post");
        };
        assert_eq!(endpoint, DeployEndpoint::Build, "0 missing blobs must skip /_deploy/upload");

        // Case 3: Server refuses incompatible schema migration loudly.
        let err = proto2
            .on_response(
                422,
                br#"{"ok":false,"app":"payments","error":"incompatible schema migration StateV1 -> StateV2: missing field balance"}"#,
            )
            .err()
            .expect("expected BuildRefused");
        let msg = std::format!("{err}");
        assert!(msg.contains("incompatible schema migration"), "{msg}");

        // Case 4: Server asks for a digest not in our snapshot -> loud Protocol error.
        let mut proto3 = DeployProtocol::new(app, domain, &snap, alloc);
        let _ = proto3.start().unwrap();
        let bad = proto3
            .on_response(
                200,
                br#"{"missing":["ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"]}"#,
            )
            .err()
            .expect("unknown digest must fail loudly");
        assert!(matches!(bad, DeployError::Protocol { endpoint: DeployEndpoint::Negotiate, .. }));
    }

    #[test]
    fn env_var_blaze_deploy_url_resolution_without_ambient_env() {
        assert_eq!(
            resolve_server_url_raw(Some("http://10.0.0.2:7000"), Some("http://127.0.0.1:9999")),
            "http://10.0.0.2:7000"
        );
        assert_eq!(
            resolve_server_url_raw(None, Some("http://127.0.0.1:9999")),
            "http://127.0.0.1:9999"
        );
        assert_eq!(resolve_server_url_raw(None, Some("   ")), DEFAULT_SERVER_URL);
        assert_eq!(resolve_server_url_raw(None, None), DEFAULT_SERVER_URL);
    }

    #[test]
    fn deploy_token_validation_precedence_and_redaction() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Explicit `--token` overrides `BLAZE_DEPLOY_TOKEN`.
        let from_flag = resolve_deploy_token_in(Some("flag-tok-123"), Some("env-tok-456"), alloc)
            .expect("valid flag token")
            .expect("Some token");
        assert!(from_flag.bearer_header_value_in(alloc).0.as_str() == "Bearer flag-tok-123");

        // Explicit `BLAZE_DEPLOY_TOKEN` used when flag is absent; blank env treated as unset.
        let from_env = resolve_deploy_token_in(None, Some("env-tok-456"), alloc)
            .expect("valid env token")
            .expect("Some token");
        assert!(from_env.bearer_header_value_in(alloc).0.as_str() == "Bearer env-tok-456");
        assert!(resolve_deploy_token_in(None, Some("   "), alloc).expect("blank env").is_none());
        assert!(resolve_deploy_token_in(None, None, alloc).expect("unset").is_none());

        // Empty `--token ""` is refused loudly (never silently falls back to env).
        let Err(empty_flag) = resolve_deploy_token_in(Some("   "), Some("env-tok-456"), alloc) else {
            panic!("empty --token must be refused");
        };
        assert!(matches!(empty_flag, DeployError::InvalidToken { .. }));

        // Control chars / CR / LF / whitespace inside token are refused without echoing the secret.
        for bad in ["secret-val\r\nX-Injected: 1", "secret-val\nnext", "secret-val with space", "secret-val\0nul"] {
            let Err(err) = DeployToken::parse_in(bad, alloc) else {
                panic!("invalid token must be refused");
            };
            assert!(matches!(err, DeployError::InvalidToken { .. }));
            let mut rendered = OwnString::new_in(alloc);
            let _ = write!(rendered, "{err}");
            assert!(!rendered.as_str().contains("Injected") && !rendered.as_str().contains("secret-val"), "{}", rendered.as_str());
        }
    }

    #[test]
    fn dry_run_makes_no_network_calls_and_reports_manifest() {
        let mut world = SimWorld::new(7, bstd::io::Limits::USUAL);
        world.offers = Offers { net: false, ..Offers::ALL };
        let io = Io::simulated(world);
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.root();
        root.publish(
            &cx,
            &Path::new("Cargo.toml").unwrap(),
            Content::bytes(b"[package]\nname = \"Dry_Run_App\"\nversion = \"0.1.0\"\n"),
            Durable::No,
        )
        .unwrap();
        root.publish(
            &cx,
            &Path::new("src/main.rs").unwrap(),
            Content::bytes(b"fn main() {}\n"),
            Durable::No,
        )
        .unwrap();
        root.publish(
            &cx,
            &Path::new("target/debug/ignored").unwrap(),
            Content::bytes(b"ignored bytes"),
            Durable::No,
        )
        .unwrap();

        let heap = blaze_own::testing::heap();
        let captured = Arc::new(Mutex::new(std::vec::Vec::new()));
        let out = Out::with_sink_in(
            Stream::Out,
            Tty::NotTerminal,
            CaptureSink { buf: Arc::clone(&captured) },
            heap.shared(),
        );
        let arg_list = ArgList::from_slices_in(&["blaze", "deploy", "--dry-run"], heap.shared());
        let args = Args::from_list(arg_list);
        let clock = io.need_clock().expect("clock");

        let status = match command(&cx, &args, &fs, io.env().as_ref(), None, &clock, &out, heap) {
            Ok(status) => status,
            Err(err) => {
                #[derive(Clone, Copy)]
                struct DryRunObservedError;
                impl bstd::error::Why for DryRunObservedError {
                    fn id(self) -> &'static str {
                        "dry-run-observed-error: deploy dry-run error formatted before test panic"
                    }
                }
                let msg = std::format!("{err}");
                bstd::error::ignored(err, DryRunObservedError);
                panic!("dry-run must succeed without net capability: {msg}");
            }
        };
        assert_eq!(status, Status::OK);

        let text = std::string::String::from_utf8(captured.lock().unwrap().clone()).unwrap();
        assert!(text.contains("dry-run: https://dry-run-app.app.ix.dev"), "{text}");
        assert!(text.contains("2 files"), "{text}");
        assert!(text.contains("manifest "), "{text}");
    }

    // -----------------------------------------------------------------------
    // Localhost Ephemeral Mock Server Integration Test
    // -----------------------------------------------------------------------

    struct MockServerState {
        blobs: BTreeMap<[u8; 32], std::vec::Vec<u8>>,
        negotiate_calls: usize,
        upload_calls: usize,
        upload_blob_counts: std::vec::Vec<usize>,
        build_calls: usize,
        generation: u64,
        seen_paths: std::vec::Vec<std::string::String>,
        required_bearer: Option<&'static str>,
        seen_auth_headers: OwnVec<
            (OwnString<blaze_own::SharedAlloc<'static>>, Option<OwnString<blaze_own::SharedAlloc<'static>>>),
            blaze_own::SharedAlloc<'static>,
        >,
    }

    fn handle_mock_connection(mut stream: TcpStream, state: &Arc<Mutex<MockServerState>>) {
        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();

        // Read HTTP/1.1 request head + exact Content-Length body.
        let mut raw = std::vec::Vec::new();
        let mut chunk = [0u8; 4096];
        let mut header_end = None;
        let mut content_len = 0usize;
        let mut auth_header: Option<OwnString<blaze_own::SharedAlloc<'static>>> = None;

        while header_end.is_none() {
            let Ok(n) = stream.read(&mut chunk) else { return };
            if n == 0 {
                return;
            }
            raw.extend_from_slice(&chunk[..n]);
            if let Some(pos) = raw.windows(4).position(|w| w == b"\r\n\r\n") {
                header_end = Some(pos + 4);
                let head = core::str::from_utf8(&raw[..pos]).unwrap_or("");
                for line in head.lines().skip(1) {
                    if let Some((k, v)) = line.split_once(':') {
                        if k.trim().eq_ignore_ascii_case("content-length") {
                            content_len = v.trim().parse().unwrap_or(0);
                        } else if k.trim().eq_ignore_ascii_case("authorization") {
                            auth_header = Some(OwnString::from_str_in(v.trim(), shared));
                        }
                    }
                }
            }
        }
        let body_start = header_end.unwrap();
        while raw.len() < body_start + content_len {
            let Ok(n) = stream.read(&mut chunk) else { return };
            if n == 0 {
                break;
            }
            raw.extend_from_slice(&chunk[..n]);
        }

        let head = core::str::from_utf8(&raw[..body_start]).unwrap_or("");
        let first_line = head.lines().next().unwrap_or("");
        let path = first_line.split_whitespace().nth(1).unwrap_or("");
        let body = &raw[body_start..raw.len().min(body_start + content_len)];

        let unauthorized = {
            let mut st = state.lock().unwrap();
            let got = auth_header.as_ref().map(OwnString::as_str);
            let bad = match st.required_bearer {
                Some(expected) => got != Some(expected),
                None => false,
            };
            st.seen_auth_headers.push((OwnString::from_str_in(path, shared), auth_header));
            bad
        };

        let (status_line, resp_body) = if unauthorized {
            (
                "401 Unauthorized",
                owned_heap(r#"{"ok":false,"error":"unauthorized: missing or invalid bearer token"}"#),
            )
        } else {
            match path {
            "/_deploy/negotiate" => {
                let val = read_json_in(body, JsonLimits::SHIPPED, alloc).unwrap();
                let Value::Map(ref map) = val else {
                    panic!("negotiate body must be JSON object");
                };
                let Some(Value::List(files)) = map.get("files") else {
                    panic!("negotiate missing files");
                };
                let mut st = state.lock().unwrap();
                st.negotiate_calls += 1;
                let mut missing = std::vec::Vec::new();
                for entry in files.iter() {
                    let Value::Map(fmap) = entry else { continue };
                    let Some(Value::Text(p)) = fmap.get("path") else { continue };
                    let Some(Value::Text(hex)) = fmap.get("blake3") else { continue };
                    st.seen_paths.push(std::string::String::from(p.as_str()));
                    let digest = blaze_hex::decode_lower_array::<32>(hex.as_str().as_bytes()).unwrap();
                    if !st.blobs.contains_key(&digest) {
                        missing.push(std::string::String::from(hex.as_str()));
                    }
                }
                let list = missing
                    .iter()
                    .map(|h| std::format!("\"{h}\""))
                    .collect::<std::vec::Vec<_>>()
                    .join(",");
                ("200 OK", std::format!(r#"{{"missing":[{list}]}}"#))
            }
            "/_deploy/upload" => {
                let val = read_json_in(body, JsonLimits::SHIPPED, alloc).unwrap();
                let Value::Map(ref map) = val else {
                    panic!("upload body must be JSON object");
                };
                let Some(Value::List(blobs)) = map.get("blobs") else {
                    panic!("upload missing blobs");
                };
                let mut st = state.lock().unwrap();
                st.upload_calls += 1;
                st.upload_blob_counts.push(blobs.len());
                for blob in blobs.iter() {
                    let Value::Map(bmap) = blob else { continue };
                    let Some(Value::Text(hex)) = bmap.get("blake3") else { continue };
                    let Some(Value::Text(b64)) = bmap.get("content_base64") else { continue };
                    let expected = blaze_hex::decode_lower_array::<32>(hex.as_str().as_bytes()).unwrap();
                    let decoded = bstd::base64::STANDARD
                        .decode_in(b64.as_str().as_bytes(), alloc)
                        .expect("valid base64 blob");
                    assert_eq!(blaze_blake3::hash(decoded.as_slice()), expected, "uploaded blob digest mismatch");
                    st.blobs.insert(expected, decoded.as_slice().to_vec());
                }
                ("200 OK", std::format!(r#"{{"ok":true,"stored":{}}}"#, blobs.len()))
            }
            "/_deploy/build" => {
                let val = read_json_in(body, JsonLimits::SHIPPED, alloc).unwrap();
                let Value::Map(ref map) = val else {
                    panic!("build body must be JSON object");
                };
                let Some(Value::Text(app)) = map.get("app") else { panic!("build missing app") };
                let Some(Value::Text(domain)) = map.get("domain") else { panic!("build missing domain") };
                let Some(Value::List(files)) = map.get("files") else { panic!("build missing files") };
                let mut st = state.lock().unwrap();
                st.build_calls += 1;

                // Simulate server-side proof-carrying `forbid_unsafe` check over uploaded blobs!
                let mut unsafe_file = None;
                for entry in files.iter() {
                    let Value::Map(fmap) = entry else { continue };
                    let Some(Value::Text(p)) = fmap.get("path") else { continue };
                    let Some(Value::Text(hex)) = fmap.get("blake3") else { continue };
                    let digest = blaze_hex::decode_lower_array::<32>(hex.as_str().as_bytes()).unwrap();
                    let bytes = st.blobs.get(&digest).expect("every manifest file blob must exist in server code-DB");
                    if core::str::from_utf8(bytes).unwrap_or("").contains("unsafe {") {
                        unsafe_file = Some(std::string::String::from(p.as_str()));
                    }
                }
                if let Some(bad_path) = unsafe_file {
                    (
                        "422 Unprocessable Entity",
                        std::format!(
                            r#"{{"ok":false,"app":"{}","error":"unsafe code violation in {bad_path} (forbid_unsafe required)"}}"#,
                            app.as_str()
                        ),
                    )
                } else {
                    let migrated = if st.generation == 0 { 0 } else { 2 };
                    st.generation += 1;
                    let gen_num = st.generation;
                    (
                        "200 OK",
                        std::format!(
                            r#"{{"ok":true,"app":"{}","url":"https://{}.{}","code_digest":"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef","generation":{gen_num},"migrated_instances":{migrated}}}"#,
                            app.as_str(),
                            app.as_str(),
                            domain.as_str(),
                        ),
                    )
                }
            }
            _ => ("404 Not Found", std::format!(r#"{{"error":"unknown endpoint {path}"}}"#)),
            }
        };

        let response = std::format!(
            "HTTP/1.1 {status_line}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
            resp_body.len()
        );
        let _ = stream.write_all(response.as_bytes());
        let _ = stream.flush();
    }

    #[derive(Clone, Copy)]
    struct TestObservedError;

    impl bstd::error::Why for TestObservedError {
        fn id(self) -> &'static str {
            "test-observed-error: deploy CLI error formatted and asserted by localhost mock-server test"
        }
    }

    const MOCK_DEPLOY_TOKEN: &str = "blaze-secret-token-xyz";
    const MOCK_DEPLOY_BEARER: &str = "Bearer blaze-secret-token-xyz";

    #[test]
    fn localhost_mock_server_incremental_three_deploys() {
        // Real loopback TCP listener proves full wire HTTP/1.1 framing + incremental delta upload
        // + server-side refusal handling over `bstd::requests::Http::over` + `bstd::net::Net`.
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind ephemeral localhost port");
        let addr = listener.local_addr().expect("local_addr");

        let heap = blaze_own::testing::heap();
        let state = Arc::new(Mutex::new(MockServerState {
            blobs: BTreeMap::new(),
            negotiate_calls: 0,
            upload_calls: 0,
            upload_blob_counts: std::vec::Vec::new(),
            build_calls: 0,
            generation: 0,
            seen_paths: std::vec::Vec::new(),
            required_bearer: None,
            seen_auth_headers: OwnVec::new_in(heap.shared()),
        }));
        let stop = Arc::new(AtomicBool::new(false));
        let srv_state = Arc::clone(&state);
        let srv_stop = Arc::clone(&stop);

        let server_thread = thread::spawn(move || {
            // Bounded to at most 48 connections (all deploy phases + auth checks + 1 shutdown wakeup).
            for _ in 0..48 {
                match listener.accept() {
                    Ok((stream, _)) => {
                        if srv_stop.load(Ordering::Relaxed) {
                            break;
                        }
                        handle_mock_connection(stream, &srv_state);
                    }
                    Err(_) => break,
                }
            }
        });

        // Create an isolated temp project directory with included & excluded files.
        let pid = std::process::id();
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .subsec_nanos();
        let proj_dir = std::env::temp_dir().join(std::format!("blaze-deploy-test-{pid}-{nanos}"));
        std::fs::create_dir_all(proj_dir.join("src")).unwrap();
        std::fs::create_dir_all(proj_dir.join(".git")).unwrap();
        std::fs::create_dir_all(proj_dir.join("target/debug")).unwrap();
        std::fs::create_dir_all(proj_dir.join(".blaze/cache")).unwrap();
        std::fs::create_dir_all(proj_dir.join("node_modules/pkg")).unwrap();

        std::fs::write(
            proj_dir.join("Cargo.toml"),
            "[package]\nname = \"Demo_App\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        std::fs::write(proj_dir.join("Cargo.lock"), "version = 4\n").unwrap();
        std::fs::write(proj_dir.join("src/main.rs"), "fn main() { println!(\"v1\"); }\n").unwrap();
        std::fs::write(proj_dir.join("src/lib.rs"), "pub fn helper() -> u32 { 42 }\n").unwrap();
        // Excluded files that MUST NEVER be synced:
        std::fs::write(proj_dir.join(".git/HEAD"), "ref: refs/heads/main\n").unwrap();
        std::fs::write(proj_dir.join("target/debug/bin"), "binary artifact").unwrap();
        std::fs::write(proj_dir.join(".blaze/cache/state"), "local cache").unwrap();
        std::fs::write(proj_dir.join("node_modules/pkg/index.js"), "module.exports = 1;").unwrap();

        let server_url = std::format!("http://{addr}");

        let run_deploy_with = |extra_args: &[&str], env_opt: Option<&Env>| -> Result<std::string::String, std::string::String> {
            let io: Io = bstd::test::native(proj_dir.as_path()).expect("native io over temp proj");
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let fs = io.need_fs().expect("fs");
            let net = io.net();
            let clock = io.need_clock().expect("clock");
            let captured = Arc::new(Mutex::new(std::vec::Vec::new()));
            let out = Out::with_sink_in(
                Stream::Out,
                Tty::NotTerminal,
                CaptureSink { buf: Arc::clone(&captured) },
                heap.shared(),
            );
            let alloc = heap.alloc();
            let argv_words = with alloc = alloc {
                let mut words = crate::guarded::Scratch::with_capacity(4 + extra_args.len());
                words.extend_from_slice(&["blaze", "deploy", "--server", server_url.as_str()]);
                words.extend_from_slice(extra_args);
                words
            };
            let arg_list = ArgList::from_slices_in(argv_words.as_slice(), heap.shared());
            let args = Args::from_list(arg_list);
            match command(&cx, &args, &fs, env_opt, net.as_ref(), &clock, &out, heap) {
                Ok(status) => {
                    assert_eq!(status, Status::OK);
                    Ok(std::string::String::from_utf8(captured.lock().unwrap().clone()).unwrap())
                }
                Err(err) => {
                    let msg = std::format!("{err}");
                    bstd::error::ignored(err, TestObservedError);
                    Err(msg)
                }
            }
        };
        let run_deploy = || run_deploy_with(&[], None);

        // Deploy 1: cold sync — all 4 source files missing & uploaded, gen #1.
        let out1 = run_deploy().expect("deploy 1 must succeed");
        assert!(out1.contains("synced 4/4 files"), "{out1}");
        assert!(out1.contains("https://demo-app.app.ix.dev [gen #1, 0 migrated]"), "{out1}");
        {
            let st = state.lock().unwrap();
            assert_eq!(st.negotiate_calls, 1);
            assert_eq!(st.upload_calls, 1);
            assert_eq!(st.upload_blob_counts, std::vec![4]);
            assert_eq!(st.build_calls, 1);
            assert!(st.seen_paths.iter().all(|p| {
                !p.starts_with(".git")
                    && !p.starts_with("target")
                    && !p.starts_with(".blaze")
                    && !p.starts_with("node_modules")
            }));
        }

        // Deploy 2: unchanged — 0 missing blobs, `/_deploy/upload` is SKIPPED completely!
        let out2 = run_deploy().expect("deploy 2 must succeed");
        assert!(out2.contains("synced 0/4 files (0 B)"), "{out2}");
        assert!(out2.contains("https://demo-app.app.ix.dev [gen #2, 2 migrated]"), "{out2}");
        {
            let st = state.lock().unwrap();
            assert_eq!(st.negotiate_calls, 2);
            assert_eq!(st.upload_calls, 1, "unchanged deploy MUST skip /_deploy/upload");
            assert_eq!(st.build_calls, 2);
        }

        // Deploy 3: edit 1 file (`src/main.rs`) — uploads ONLY the 1 changed file!
        let edited_main = "fn main() { println!(\"v2\"); }\n";
        std::fs::write(proj_dir.join("src/main.rs"), edited_main).unwrap();
        let out3 = run_deploy().expect("deploy 3 must succeed");
        assert!(out3.contains("synced 1/4 files"), "{out3}");
        assert!(out3.contains("https://demo-app.app.ix.dev [gen #3, 2 migrated]"), "{out3}");
        {
            let st = state.lock().unwrap();
            assert_eq!(st.negotiate_calls, 3);
            assert_eq!(st.upload_calls, 2);
            assert_eq!(st.upload_blob_counts, std::vec![4, 1]);
            assert_eq!(st.build_calls, 3);
            let edited_digest = blaze_blake3::hash(edited_main.as_bytes());
            assert_eq!(
                st.blobs.get(&edited_digest).map(std::vec::Vec::as_slice),
                Some(edited_main.as_bytes())
            );
        }

        // Deploy 4: introduce `unsafe { }` -> server refuses loudly, CLI returns typed DeployError.
        std::fs::write(proj_dir.join("src/main.rs"), "fn main() { unsafe { } }\n").unwrap();
        let err4 = run_deploy().expect_err("unsafe code must be refused loudly by server");
        let err4_msg = std::format!("{err4}");
        assert!(err4_msg.contains("unsafe code violation"), "{err4_msg}");

        // Deploy 5-9: enforce Bearer token authentication on `/_deploy/{negotiate,upload,build}`!
        {
            let mut st = state.lock().unwrap();
            st.required_bearer = Some(MOCK_DEPLOY_BEARER);
            st.seen_auth_headers.clear();
        }
        // Rewrite `src/main.rs` via `bstd::fs` (zero extra `std::fs`) to a fresh safe body so upload triggers too.
        {
            let io: Io = bstd::test::native(proj_dir.as_path()).expect("native io over temp proj");
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let fs = io.need_fs().expect("fs");
            fs.root()
                .publish(
                    &cx,
                    &Path::new("src/main.rs").unwrap(),
                    Content::bytes(b"fn main() { println!(\"v3-auth\"); }\n"),
                    Durable::No,
                )
                .unwrap();
        }

        // 5. Missing token -> server refuses 401 cleanly on `/_deploy/negotiate`.
        let err5 = run_deploy_with(&[], None).expect_err("missing token must fail with 401");
        assert!(err5.contains("HTTP 401") && err5.contains("unauthorized"), "{err5}");

        // 6. Wrong `--token` -> server refuses 401 cleanly and error NEVER echoes the secret.
        let wrong = "wrong-secret-never-echoed";
        let err6 = run_deploy_with(&["--token", wrong], None).expect_err("wrong token must fail with 401");
        assert!(err6.contains("HTTP 401") && !err6.contains(wrong), "{err6}");

        // 7. Valid `--token` -> sends `Authorization: Bearer <secret>` on negotiate, upload, AND build.
        state.lock().unwrap().seen_auth_headers.clear();
        let out7 = run_deploy_with(&["--token", MOCK_DEPLOY_TOKEN], None).expect("deploy with valid --token must succeed");
        assert!(out7.contains("https://demo-app.app.ix.dev [gen #4, 2 migrated]") && !out7.contains(MOCK_DEPLOY_TOKEN), "{out7}");
        {
            let st = state.lock().unwrap();
            assert!(st.seen_auth_headers.len() == 3, "expected negotiate + upload + build");
            assert!(st.seen_auth_headers[0].0.as_str() == "/_deploy/negotiate");
            assert!(st.seen_auth_headers[0].1.as_ref().map(OwnString::as_str) == Some(MOCK_DEPLOY_BEARER));
            assert!(st.seen_auth_headers[1].0.as_str() == "/_deploy/upload");
            assert!(st.seen_auth_headers[1].1.as_ref().map(OwnString::as_str) == Some(MOCK_DEPLOY_BEARER));
            assert!(st.seen_auth_headers[2].0.as_str() == "/_deploy/build");
            assert!(st.seen_auth_headers[2].1.as_ref().map(OwnString::as_str) == Some(MOCK_DEPLOY_BEARER));
        }

        // 8. Valid explicit `BLAZE_DEPLOY_TOKEN` via `Env` (zero ambient env) -> sends Bearer on negotiate & build.
        state.lock().unwrap().seen_auth_headers.clear();
        let vars = bstd::env::Vars::from_pairs_in(&[(BLAZE_DEPLOY_TOKEN, MOCK_DEPLOY_TOKEN)], heap.shared());
        let env = Env::from_vars(vars);
        let out8 = run_deploy_with(&[], Some(&env)).expect("deploy with explicit BLAZE_DEPLOY_TOKEN must succeed");
        assert!(out8.contains("https://demo-app.app.ix.dev [gen #5, 2 migrated]") && !out8.contains(MOCK_DEPLOY_TOKEN), "{out8}");
        {
            let st = state.lock().unwrap();
            assert!(st.seen_auth_headers.len() == 2, "expected negotiate + build (0 missing blobs)");
            assert!(st.seen_auth_headers[0].0.as_str() == "/_deploy/negotiate");
            assert!(st.seen_auth_headers[0].1.as_ref().map(OwnString::as_str) == Some(MOCK_DEPLOY_BEARER));
            assert!(st.seen_auth_headers[1].0.as_str() == "/_deploy/build");
            assert!(st.seen_auth_headers[1].1.as_ref().map(OwnString::as_str) == Some(MOCK_DEPLOY_BEARER));
        }

        // 9. `--dry-run` with `--token` succeeds without network and NEVER prints the secret.
        let out9 = run_deploy_with(&["--token", MOCK_DEPLOY_TOKEN, "--dry-run"], None).expect("dry-run with token must succeed");
        assert!(out9.contains("dry-run: https://demo-app.app.ix.dev") && !out9.contains(MOCK_DEPLOY_TOKEN), "{out9}");

        // Clean up mock server and temp project directory.
        stop.store(true, Ordering::Relaxed);
        let _ = TcpStream::connect(addr);
        let _ = server_thread.join();
        let _ = std::fs::remove_dir_all(&proj_dir);
    }
}
