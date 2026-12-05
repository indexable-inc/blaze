//! Zero-tarball streaming Remote CAS client driver for `blaze` (`--remote-cache <URL>` /
//! `BLAZE_REMOTE_CACHE`).
//!
//! Drives [`blaze_fetch::remote_cas`] over a clean sans-IO [`RemoteCasTransport`] +
//! [`LocalCasRecordSink`] boundary (Rule 14) with zero `core::fmt`, zero `as` casts, zero
//! `stored_alloc_adts`, and zero `unsafe`:
//!
//! - **Parallel boot prefetch (Rule 100):** launches the 64 KiB `BLZBLM01` Bloom Have-Index fetch
//!   concurrently with local workspace scanning (`locate` / `Units`) with zero phase barrier.
//! - **1-RTT `BLZBAT01` batch pull & parallel R2 CDN GETs:** skips local hits and guaranteed Bloom
//!   misses immediately (`0 ms` network wait -> `CompileLocallyNow`), coalesces `OrgPrivate` hits
//!   into 1-RTT `BLZBAT01` `POST` frames, and routes `PublicOss` hits directly to read-only R2 CDN.
//! - **Verify-once trust boundary (Rule 74):** every fetched `BLZBLM01` frame and every remote CAS
//!   record is verified via BLAKE3 before a [`VerifiedRemoteRecord`] can enter `~/.blaze/store`.
//! - **Keyless GitHub Actions OIDC delta-only push:** skips every digest already present in the
//!   remote Bloom filter (`!bloom.might_have(key)`) and uploads ONLY true deltas authenticated via
//!   `ACTIONS_ID_TOKEN_REQUEST_URL` / `ACTIONS_ID_TOKEN_REQUEST_TOKEN`.

use core::alloc::Allocator;
#[cfg(feature = "fetch")]
use core::time::Duration;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, Namespace as CasNamespace};
use blaze_core::Driver;
use blaze_fetch::remote_cas::{
    BatchItemStatus, BatchPushItem, DEFAULT_MAX_RECORD_BYTES, FixedOrgId, HAVE_INDEX_PATH_SUFFIX,
    KeyResolution, MAX_AUTH_HEADER_BYTES, MAX_BATCH_PAYLOAD_BYTES, MAX_OIDC_JWT_BYTES,
    MAX_URL_BYTES, PUBLIC_CDN_HAVE_INDEX_URL, ProducedRecord, PushAuth, PushBatchAck,
    PushEnqueueOutcome, RecordNamespace, RemoteCasAction, RemoteCasError, RemoteCasStats,
    RemoteCasSync, RemoteCasSyncConfig, VerifiedRemoteRecord, decode_pull_batch_resp,
    decode_push_batch_resp, encode_pull_batch_req, encode_push_batch_req,
    format_oidc_authorization_header, verify_fetched_record,
};
use blaze_keyed::kind::ReservedTag;
use blaze_own::fixed::FixedString;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};
use blaze_text::{Put, Show, Writes};

use crate::CliError;
use crate::store::plain_place::StoreAlloc;

/// Environment variable configuring the streaming Remote CAS URL when `--remote-cache` is omitted.
pub(crate) const BLAZE_REMOTE_CACHE_VAR: &str = "BLAZE_REMOTE_CACHE";

/// GitHub Actions keyless OIDC token request URL environment variable.
pub(crate) const ACTIONS_ID_TOKEN_REQUEST_URL_VAR: &str = "ACTIONS_ID_TOKEN_REQUEST_URL";

/// GitHub Actions keyless OIDC bearer token environment variable.
pub(crate) const ACTIONS_ID_TOKEN_REQUEST_TOKEN_VAR: &str = "ACTIONS_ID_TOKEN_REQUEST_TOKEN";

/// Path prefix for checkout-overlapped branch working-set seed packs (`BLZBAT01`).
pub(crate) const BRANCH_SEED_PATH_PREFIX: &str = "/v1/cas/seed/";

/// Upper bound on fetched `BLZBLM01` Bloom Have-Index wire bytes (2 MiB body + header/trailer).
const MAX_BLOOM_WIRE_BYTES: u64 = 2 * 1024 * 1024 + 64;

/// Upper bound on a branch working-set `BLZBAT01` seed pack response (matches `MAX_BATCH_PAYLOAD_BYTES`).
#[cfg(feature = "fetch")]
const MAX_SEED_PACK_WIRE_BYTES: u64 = 64 * 1024 * 1024;

/// Upper bound on GitHub Actions OIDC JSON response body size (16 KiB, Rule 18).
const MAX_OIDC_RESPONSE_BYTES: u64 = 16 * 1024;

/// User-Agent sent by the streaming Remote CAS HTTP driver.
#[cfg(feature = "fetch")]
const REMOTE_CAS_USER_AGENT: &str = "blaze-remote-cas/1";

/// Per-request bounded network timeout for Remote CAS requests (Rule 18).
#[cfg(feature = "fetch")]
const REMOTE_CAS_TIMEOUT: Duration = Duration::from_secs(30);

/// Extra mailbox wait slack beyond `REMOTE_CAS_TIMEOUT`.
#[cfg(feature = "fetch")]
const REMOTE_CAS_WAIT_SLACK: Duration = Duration::from_secs(5);

/// Operating namespace mode inferred from `--remote-cache <URL>` / `BLAZE_REMOTE_CACHE`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CasMode {
    /// Read-only public OSS R2 CDN (`https://cdn.pkg.ix.dev/pub/v1/...`).
    PublicOss,
    /// Authenticated org-private 1-RTT `BLZBAT01` batch endpoint (`.../orgs/<org_id>`).
    OrgPrivate { org_id: FixedOrgId },
}

impl CasMode {
    /// Converts this mode into the matching [`RecordNamespace`].
    #[inline]
    pub(crate) const fn namespace(self) -> RecordNamespace {
        match self {
            CasMode::PublicOss => RecordNamespace::PublicOss,
            CasMode::OrgPrivate { org_id } => RecordNamespace::OrgPrivate { org_id },
        }
    }

    /// Optional organization slug when in [`CasMode::OrgPrivate`].
    #[inline]
    pub(crate) fn org_id_str(&self) -> Option<&str> {
        match self {
            CasMode::PublicOss => None,
            CasMode::OrgPrivate { org_id } => Some(org_id.as_str()),
        }
    }
}

/// Validated Remote CAS endpoint configuration parsed from `--remote-cache` or `BLAZE_REMOTE_CACHE`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct RemoteCasEndpoint {
    pub(crate) base_url: FixedString<MAX_URL_BYTES>,
    pub(crate) mode: CasMode,
}

impl RemoteCasEndpoint {
    /// Validates and classifies a Remote CAS URL:
    /// - Requires `https://` (or local loopback `http://127.0.0.1` / `http://localhost` for tests).
    /// - Rejects control bytes, whitespace, or oversized URLs.
    /// - Detects `/orgs/<org_id>` for [`CasMode::OrgPrivate`]; otherwise selects [`CasMode::PublicOss`].
    pub(crate) fn parse(raw_url: &str) -> Result<RemoteCasEndpoint, RemoteCasClientError> {
        let trimmed = raw_url.trim().trim_end_matches('/');
        if trimmed.is_empty() || trimmed.len() > MAX_URL_BYTES {
            return Err(RemoteCasClientError::InvalidCacheUrl);
        }
        let scheme_ok = trimmed.starts_with("https://")
            || trimmed.starts_with("http://127.0.0.1:")
            || trimmed.starts_with("http://localhost:");
        if !scheme_ok {
            return Err(RemoteCasClientError::InvalidCacheUrl);
        }
        for &b in trimmed.as_bytes() {
            if b <= 0x20 || b >= 0x7f {
                return Err(RemoteCasClientError::InvalidCacheUrl);
            }
        }

        let mut base_url = FixedString::<MAX_URL_BYTES>::new();
        if base_url.try_push_str(trimmed).is_err() {
            return Err(RemoteCasClientError::InvalidCacheUrl);
        }

        let mode = if let Some((_, after_orgs)) = trimmed.split_once("/orgs/") {
            let slug = after_orgs.split('/').next().unwrap_or("");
            match RecordNamespace::org_private(slug) {
                Ok(RecordNamespace::OrgPrivate { org_id }) => CasMode::OrgPrivate { org_id },
                _ => return Err(RemoteCasClientError::Cas(RemoteCasError::InvalidOrgId)),
            }
        } else {
            CasMode::PublicOss
        };

        Ok(RemoteCasEndpoint { base_url, mode })
    }

    /// Formats the `BLZBLM01` Bloom Have-Index URL for this endpoint.
    pub(crate) fn have_index_url(&self) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        let base = self.base_url.as_str();
        let mut out = FixedString::<MAX_URL_BYTES>::new();
        if base.ends_with(HAVE_INDEX_PATH_SUFFIX) {
            if out.try_push_str(base).is_err() {
                return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
            }
            return Ok(out);
        }
        if base == "https://cdn.pkg.ix.dev/pub/v1" {
            if out.try_push_str(PUBLIC_CDN_HAVE_INDEX_URL).is_err() {
                return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
            }
            return Ok(out);
        }
        let _ = out.str(base).str(HAVE_INDEX_PATH_SUFFIX);
        if out.is_refused() {
            return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
        }
        Ok(out)
    }

    /// Rewrites a canonical `RemoteCasAction` URL onto this endpoint's configured base URL when a
    /// custom `--remote-cache` host is configured (preserving the exact path suffix).
    pub(crate) fn resolve_action_url(
        &self,
        action_url: &str,
    ) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        let base = self.base_url.as_str();
        if action_url.starts_with(base) {
            let mut exact = FixedString::<MAX_URL_BYTES>::new();
            if exact.try_push_str(action_url).is_err() {
                return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
            }
            return Ok(exact);
        }
        // Extract path after `https://<host>` and rebase onto `self.base_url` origin.
        let path_start = action_url
            .find("://")
            .and_then(|scheme_end| {
                let rest = action_url.get(scheme_end + 3..)?;
                let slash = rest.find('/')?;
                Some(scheme_end + 3 + slash)
            })
            .unwrap_or(action_url.len());
        let path = action_url.get(path_start..).unwrap_or("");
        let origin_end = base
            .find("://")
            .and_then(|scheme_end| {
                let rest = base.get(scheme_end + 3..)?;
                match rest.find('/') {
                    Some(slash) => Some(scheme_end + 3 + slash),
                    None => Some(base.len()),
                }
            })
            .unwrap_or(base.len());
        let origin = base.get(..origin_end).unwrap_or(base);
        let mut out = FixedString::<MAX_URL_BYTES>::new();
        let _ = out.str(origin).str(path);
        if out.is_refused() {
            return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
        }
        Ok(out)
    }

    /// Formats the checkout-overlapped branch working-set seed URL:
    /// `<origin>/v1/cas/seed/<owner>/<repo>/<branch>` (validating every path segment strictly).
    pub(crate) fn branch_seed_url(
        &self,
        owner: &str,
        repo: &str,
        branch: &str,
    ) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        let valid_seg = |s: &str, allow_slash: bool| -> bool {
            if s.is_empty() || s.contains("..") || s.starts_with('/') || s.ends_with('/') {
                return false;
            }
            for &b in s.as_bytes() {
                if b <= 0x20 || b >= 0x7f || b == b'\\' || (!allow_slash && b == b'/') {
                    return false;
                }
            }
            true
        };
        if !valid_seg(owner, false) || !valid_seg(repo, false) || !valid_seg(branch, true) {
            return Err(RemoteCasClientError::InvalidCacheUrl);
        }
        let base = self.base_url.as_str();
        let origin_end = base
            .find("://")
            .and_then(|scheme_end| {
                let rest = base.get(scheme_end + 3..)?;
                match rest.find('/') {
                    Some(slash) => Some(scheme_end + 3 + slash),
                    None => Some(base.len()),
                }
            })
            .unwrap_or(base.len());
        let origin = base.get(..origin_end).unwrap_or(base);
        let mut out = FixedString::<MAX_URL_BYTES>::new();
        let _ = out
            .str(origin)
            .str(BRANCH_SEED_PATH_PREFIX)
            .str(owner)
            .str("/")
            .str(repo)
            .str("/")
            .str(branch);
        if out.is_refused() {
            return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
        }
        Ok(out)
    }

    /// Builds the matching [`RemoteCasSyncConfig`] for [`RemoteCasSync::start`].
    pub(crate) fn sync_config(
        &self,
        prefetch_pgo: bool,
    ) -> Result<RemoteCasSyncConfig, RemoteCasClientError> {
        let mut cfg = RemoteCasSyncConfig::try_new(self.mode.org_id_str())
            .map_err(RemoteCasClientError::Cas)?;
        cfg.prefetch_pgo = prefetch_pgo;
        cfg.max_record_bytes = DEFAULT_MAX_RECORD_BYTES;
        Ok(cfg)
    }
}

/// Resolves `--remote-cache <URL>` or falls back to `BLAZE_REMOTE_CACHE` from the command env.
pub(crate) fn resolve_remote_cache_url<'a>(
    flag: Option<&'a str>,
    env: Option<&'a bstd::env::Env>,
) -> Result<Option<&'a str>, CliError> {
    if let Some(url) = flag {
        let trimmed = url.trim();
        if trimmed.is_empty() {
            return Err(to_cli_error(&RemoteCasClientError::InvalidCacheUrl));
        }
        return Ok(Some(trimmed));
    }
    if let Some(raw) = crate::env_var(env, BLAZE_REMOTE_CACHE_VAR)? {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            return Ok(Some(trimmed));
        }
    }
    Ok(None)
}

/// Keyless GitHub Actions OIDC request credentials read from the command environment.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct OidcEnvCredentials<'a> {
    pub(crate) request_url: &'a str,
    pub(crate) request_token: &'a str,
}

impl<'a> OidcEnvCredentials<'a> {
    /// Reads `ACTIONS_ID_TOKEN_REQUEST_URL` and `ACTIONS_ID_TOKEN_REQUEST_TOKEN` from `env`.
    /// Returns `Ok(None)` when running outside GitHub Actions (or without `id-token: write`).
    pub(crate) fn from_env(
        env: Option<&'a bstd::env::Env>,
    ) -> Result<Option<OidcEnvCredentials<'a>>, CliError> {
        let url = crate::env_var(env, ACTIONS_ID_TOKEN_REQUEST_URL_VAR)?;
        let token = crate::env_var(env, ACTIONS_ID_TOKEN_REQUEST_TOKEN_VAR)?;
        match (url, token) {
            (Some(u), Some(t)) if !u.is_empty() && !t.is_empty() => {
                Ok(Some(OidcEnvCredentials { request_url: u, request_token: t }))
            }
            _ => Ok(None),
        }
    }
}

/// Typed error produced by the streaming Remote CAS CLI client (zero `core::fmt`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum RemoteCasClientError {
    InvalidCacheUrl,
    Cas(RemoteCasError),
    HttpStatus { status: u16 },
    TransportUnavailable,
    TransportFailed,
    TransportTimedOut,
    OidcTokenMalformed,
    LocalStoreFailed,
    MissingBatchRecord,
    AllocFailure,
}

impl Show for RemoteCasClientError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            RemoteCasClientError::InvalidCacheUrl => {
                out.str("remote cache URL must be a valid https:// endpoint (or loopback http://127.0.0.1:<port>)");
            }
            RemoteCasClientError::Cas(ref err) => {
                out.str("remote CAS refused: ").show(err);
            }
            RemoteCasClientError::HttpStatus { status } => {
                out.str("remote CAS HTTP request refused with status ").int(status);
            }
            RemoteCasClientError::TransportUnavailable => {
                out.str("remote CAS HTTPS transport unavailable (blaze built without `fetch` feature)");
            }
            RemoteCasClientError::TransportFailed => {
                out.str("remote CAS HTTP transport request failed");
            }
            RemoteCasClientError::TransportTimedOut => {
                out.str("remote CAS HTTP request timed out");
            }
            RemoteCasClientError::OidcTokenMalformed => {
                out.str("GitHub Actions OIDC response did not contain a valid JWT `value`");
            }
            RemoteCasClientError::LocalStoreFailed => {
                out.str("local CAS store refused remote cache record read or write");
            }
            RemoteCasClientError::MissingBatchRecord => {
                out.str("local CAS store missing payload for queued delta push record");
            }
            RemoteCasClientError::AllocFailure => {
                out.str("remote CAS client allocation failed");
            }
        }
    }
}

/// Converts [`RemoteCasClientError`] into [`CliError::RemoteCas`] via `blaze_text` (zero `core::fmt`).
pub(crate) fn to_cli_error(err: &RemoteCasClientError) -> CliError {
    let mut msg = FixedString::<256>::new();
    let _ = msg.show(err);
    CliError::RemoteCas(msg)
}

/// Extracts the JWT string from a GitHub Actions OIDC token response JSON (`{"count":1,"value":"h.p.s"}`)
/// without pulling in any JSON allocator, then validates it against `blaze_fetch::remote_cas`.
pub(crate) fn extract_oidc_jwt_from_json(
    json_bytes: &[u8],
) -> Result<FixedString<MAX_OIDC_JWT_BYTES>, RemoteCasClientError> {
    let text = core::str::from_utf8(json_bytes).map_err(|_| RemoteCasClientError::OidcTokenMalformed)?;
    let key = "\"value\"";
    let key_idx = text.find(key).ok_or(RemoteCasClientError::OidcTokenMalformed)?;
    let after_key = text.get(key_idx + key.len()..).ok_or(RemoteCasClientError::OidcTokenMalformed)?;
    let colon_idx = after_key.find(':').ok_or(RemoteCasClientError::OidcTokenMalformed)?;
    let after_colon = after_key
        .get(colon_idx + 1..)
        .ok_or(RemoteCasClientError::OidcTokenMalformed)?
        .trim_start();
    let rest = after_colon
        .strip_prefix('"')
        .ok_or(RemoteCasClientError::OidcTokenMalformed)?;
    let end_quote = rest.find('"').ok_or(RemoteCasClientError::OidcTokenMalformed)?;
    let jwt = rest.get(..end_quote).ok_or(RemoteCasClientError::OidcTokenMalformed)?;
    // Rule 74: validate JWT syntax (`header.payload.sig`, bounded length, no control chars).
    let _ = format_oidc_authorization_header(jwt).map_err(|_| RemoteCasClientError::OidcTokenMalformed)?;
    let mut out = FixedString::<MAX_OIDC_JWT_BYTES>::new();
    if out.try_push_str(jwt).is_err() {
        return Err(RemoteCasClientError::OidcTokenMalformed);
    }
    Ok(out)
}

/// Formats the GitHub Actions OIDC request URL with percent-encoded `audience` query parameter.
pub(crate) fn format_oidc_request_url(
    base_request_url: &str,
    audience: &str,
) -> Result<FixedString<512>, RemoteCasClientError> {
    let sep = if base_request_url.contains('?') { "&" } else { "?" };
    let mut out = FixedString::<512>::new();
    let _ = out.str(base_request_url).str(sep).str("audience=");
    for &b in audience.as_bytes() {
        let unreserved =
            b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~');
        if unreserved {
            let ch = char::from(b);
            if out.try_push(ch).is_err() {
                return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
            }
        } else {
            let mut hex_buf = [0u8; 2];
            let hex = blaze_hex::encode_array_str::<1, 2>(&[b], &mut hex_buf);
            let _ = out.str("%").str(hex);
        }
    }
    if out.is_refused() {
        return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
    }
    Ok(out)
}

/// Splits an `"Authorization: Bearer <token>"` header line into its `"Bearer <token>"` value.
#[cfg(feature = "fetch")]
fn bearer_value_of(header_line: &str) -> &str {
    header_line.strip_prefix("Authorization: ").unwrap_or(header_line)
}

/// Sans-IO transport boundary for zero-tarball Remote CAS network operations (Rule 14).
pub(crate) trait RemoteCasTransport {
    /// Performs a single-try HTTP `GET` for `url` (with optional `Authorization` value).
    /// Returns `Ok(true)` on HTTP 200 (appending body into `out_buf`), `Ok(false)` on clean 404.
    fn get_bytes<'id, A: Allocator>(
        &mut self,
        url: &str,
        auth_header: Option<&str>,
        max_bytes: u64,
        out_buf: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError>;

    /// Performs a single-try HTTP `POST` of a `BLZBAT01` binary batch body, appending the
    /// `BLZBAT01` binary response into `out_buf`.
    fn post_batch<'id, A: Allocator>(
        &mut self,
        url: &str,
        auth_header: Option<&str>,
        req_body: &[u8],
        max_resp_bytes: u64,
        out_buf: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasClientError>;
}

/// Thin HTTP driver adapter over `blaze-http` for real Remote CAS & keyless OIDC network calls.
pub(crate) struct HttpRemoteCasTransport {
    #[cfg(feature = "fetch")]
    alloc: blaze_own::Alloc<'static>,
    #[cfg(feature = "fetch")]
    shared: blaze_own::SharedAlloc<'static>,
    #[cfg(feature = "fetch")]
    handle: Option<blaze_http::driver::Handle>,
    #[cfg(feature = "fetch")]
    next_key: u64,
}

impl HttpRemoteCasTransport {
    /// Creates a lazy `blaze-http` Remote CAS transport (spawns zero threads until first request).
    pub(crate) fn new(heap: &'static blaze_own::Heap) -> HttpRemoteCasTransport {
        #[cfg(not(feature = "fetch"))]
        let _ = heap;
        HttpRemoteCasTransport {
            #[cfg(feature = "fetch")]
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
    fn ensure_handle(&mut self) -> Result<&blaze_http::driver::Handle, RemoteCasClientError> {
        if self.handle.is_none() {
            let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
            let tls = blaze_http::roots::system(places, self.alloc)
                .map_err(|_| RemoteCasClientError::TransportFailed)?;
            let config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls,
                user_agent: REMOTE_CAS_USER_AGENT,
                timeout: REMOTE_CAS_TIMEOUT,
                alloc: self.shared,
            });
            let handle = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 4)
                .map_err(|_| RemoteCasClientError::TransportFailed)?;
            self.handle = Some(handle);
        }
        self.handle.as_ref().ok_or(RemoteCasClientError::TransportFailed)
    }

    /// Exchanges GitHub Actions keyless OIDC environment credentials for a short-lived audience JWT.
    pub(crate) fn acquire_github_oidc_jwt<'id, A: Allocator>(
        &mut self,
        creds: OidcEnvCredentials<'_>,
        audience: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<FixedString<MAX_OIDC_JWT_BYTES>, RemoteCasClientError> {
        let req_url = format_oidc_request_url(creds.request_url, audience)?;
        let mut bearer = FixedString::<MAX_AUTH_HEADER_BYTES>::new();
        let _ = bearer.str("bearer ").str(creds.request_token);
        if bearer.is_refused() {
            return Err(RemoteCasClientError::OidcTokenMalformed);
        }
        let mut body = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let found = self.get_bytes(
            req_url.as_str(),
            Some(bearer.as_str()),
            MAX_OIDC_RESPONSE_BYTES,
            &mut body,
            alloc,
        )?;
        if !found {
            return Err(RemoteCasClientError::HttpStatus { status: 404 });
        }
        extract_oidc_jwt_from_json(body.as_slice())
    }
}

impl RemoteCasTransport for HttpRemoteCasTransport {
    fn get_bytes<'id, A: Allocator>(
        &mut self,
        url: &str,
        auth_header: Option<&str>,
        max_bytes: u64,
        out_buf: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError> {
        #[cfg(feature = "fetch")]
        {
            use blaze_http::driver::Fetched;
            use blaze_http::{Method, Request, mailbox};

            let shared = self.shared;
            let key = self.next_key;
            self.next_key = self.next_key.wrapping_add(1);
            let handle = self.ensure_handle()?;
            let mut req_headers = blaze_own::Vec::new_in(shared);
            if let Some(auth) = auth_header {
                let val = bearer_value_of(auth);
                req_headers.push((
                    blaze_own::String::from_str_in("Authorization", shared),
                    blaze_own::String::from_str_in(val, shared),
                ));
            }
            let https_only = url.starts_with("https://");
            let request = Request {
                method: Method::Get,
                url: blaze_own::String::from_str_in(url, shared),
                range: None,
                headers: req_headers,
                body: blaze_own::Vec::new_in(shared),
                gzip: false,
                most: max_bytes,
                https_only,
            };
            let (tx, rx) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
            handle.fetch(request, REMOTE_CAS_TIMEOUT, key, &tx);
            drop(tx);
            let wait = REMOTE_CAS_TIMEOUT.saturating_add(REMOTE_CAS_WAIT_SLACK);
            match mailbox::answer("remote CAS GET answer", &rx, wait) {
                Ok(Some((got_key, fetched))) if got_key == key => match fetched {
                    Fetched::Answered { status: 200, body, .. } => {
                        out_buf
                            .try_extend_from_slice(alloc, body.as_slice())
                            .map_err(|_| RemoteCasClientError::AllocFailure)?;
                        Ok(true)
                    }
                    Fetched::Answered { status: 404, .. } => Ok(false),
                    Fetched::Answered { status, .. } => {
                        Err(RemoteCasClientError::HttpStatus { status })
                    }
                    Fetched::TimedOut => Err(RemoteCasClientError::TransportTimedOut),
                    Fetched::Failed(_) => Err(RemoteCasClientError::TransportFailed),
                },
                Ok(_) => Err(RemoteCasClientError::TransportFailed),
                Err(_) => Err(RemoteCasClientError::TransportTimedOut),
            }
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (url, auth_header, max_bytes, out_buf, alloc);
            Err(RemoteCasClientError::TransportUnavailable)
        }
    }

    fn post_batch<'id, A: Allocator>(
        &mut self,
        url: &str,
        auth_header: Option<&str>,
        req_body: &[u8],
        max_resp_bytes: u64,
        out_buf: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasClientError> {
        #[cfg(feature = "fetch")]
        {
            use blaze_http::driver::Fetched;
            use blaze_http::{Method, Request, mailbox};

            let shared = self.shared;
            let key = self.next_key;
            self.next_key = self.next_key.wrapping_add(1);
            let handle = self.ensure_handle()?;
            let mut req_headers = blaze_own::Vec::with_capacity_in(2, shared);
            req_headers.push((
                blaze_own::String::from_str_in("Content-Type", shared),
                blaze_own::String::from_str_in("application/octet-stream", shared),
            ));
            if let Some(auth) = auth_header {
                let val = bearer_value_of(auth);
                req_headers.push((
                    blaze_own::String::from_str_in("Authorization", shared),
                    blaze_own::String::from_str_in(val, shared),
                ));
            }
            let https_only = url.starts_with("https://");
            let request = Request {
                method: Method::Post,
                url: blaze_own::String::from_str_in(url, shared),
                range: None,
                headers: req_headers,
                body: blaze_own::Vec::from_slice_in(req_body, shared),
                gzip: false,
                most: max_resp_bytes,
                https_only,
            };
            let (tx, rx) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
            handle.fetch(request, REMOTE_CAS_TIMEOUT, key, &tx);
            drop(tx);
            let wait = REMOTE_CAS_TIMEOUT.saturating_add(REMOTE_CAS_WAIT_SLACK);
            match mailbox::answer("remote CAS POST batch answer", &rx, wait) {
                Ok(Some((got_key, fetched))) if got_key == key => match fetched {
                    Fetched::Answered { status: 200, body, .. } => {
                        out_buf
                            .try_extend_from_slice(alloc, body.as_slice())
                            .map_err(|_| RemoteCasClientError::AllocFailure)?;
                        Ok(())
                    }
                    Fetched::Answered { status, .. } => {
                        Err(RemoteCasClientError::HttpStatus { status })
                    }
                    Fetched::TimedOut => Err(RemoteCasClientError::TransportTimedOut),
                    Fetched::Failed(_) => Err(RemoteCasClientError::TransportFailed),
                },
                Ok(_) => Err(RemoteCasClientError::TransportFailed),
                Err(_) => Err(RemoteCasClientError::TransportTimedOut),
            }
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (url, auth_header, req_body, max_resp_bytes, out_buf, alloc);
            Err(RemoteCasClientError::TransportUnavailable)
        }
    }
}

/// Rule-74 verified record sink abstracting `~/.blaze/store` for both real `Lent` stores and tests.
///
/// Notice `put_verified_record` takes ONLY [`VerifiedRemoteRecord`], making it a compile-time
/// impossibility to persist unverified remote bytes into the local CAS store.
pub(crate) trait LocalCasRecordSink {
    /// Returns `true` if `key` already exists in the local CAS store.
    fn contains(&self, key: &[u8; 32]) -> Result<bool, RemoteCasClientError>;

    /// Persists a Rule-74 [`VerifiedRemoteRecord`] into the local CAS store.
    fn put_verified_record(
        &mut self,
        verified: &VerifiedRemoteRecord<'_>,
    ) -> Result<(), RemoteCasClientError>;

    /// Reads an existing local record payload for delta push into `out`.
    fn read_record<'id, A: Allocator>(
        &self,
        key: &[u8; 32],
        out: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError>;
}

/// Local `~/.blaze/store` adapter implementing [`LocalCasRecordSink`] over [`Lent`].
pub(crate) struct LentCasRecordSink<'l, D: Driver> {
    lent: &'l Lent<D, StoreAlloc>,
}

impl<'l, D: Driver> LentCasRecordSink<'l, D> {
    #[inline]
    pub(crate) const fn new(lent: &'l Lent<D, StoreAlloc>) -> LentCasRecordSink<'l, D> {
        LentCasRecordSink { lent }
    }
}

#[derive(Clone, Copy)]
enum Ignore {
    LocalStoreErrorTranslated,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::LocalStoreErrorTranslated => "local-store-error-translated: local CAS store error is translated to RemoteCasClientError::LocalStoreFailed",
        }
    }
}

impl<D: Driver> LocalCasRecordSink for LentCasRecordSink<'_, D> {
    fn contains(&self, key: &[u8; 32]) -> Result<bool, RemoteCasClientError> {
        let cas_key = CasKey(blaze_ids::ContentId(*key));
        match self.lent.tag_of(&cas_key) {
            Ok(opt) => Ok(opt.is_some()),
            Err(why) => {
                bstd::error::ignored(why, Ignore::LocalStoreErrorTranslated);
                Err(RemoteCasClientError::LocalStoreFailed)
            }
        }
    }

    fn put_verified_record(
        &mut self,
        verified: &VerifiedRemoteRecord<'_>,
    ) -> Result<(), RemoteCasClientError> {
        let cas_key = CasKey(blaze_ids::ContentId(*verified.key()));
        let ns = match verified.namespace() {
            RecordNamespace::PublicOss if crate::store::TRUSTED_BUILDER => CasNamespace::PUBLIC,
            RecordNamespace::PublicOss | RecordNamespace::OrgPrivate { .. } => CasNamespace::LOCAL,
        };
        match self.lent.put(&cas_key, ns, ReservedTag::Drive.tag(), verified.payload()) {
            Ok(_) => Ok(()),
            Err(why) => {
                bstd::error::ignored(why, Ignore::LocalStoreErrorTranslated);
                Err(RemoteCasClientError::LocalStoreFailed)
            }
        }
    }

    fn read_record<'id, A: Allocator>(
        &self,
        key: &[u8; 32],
        out: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError> {
        let cas_key = CasKey(blaze_ids::ContentId(*key));
        let opt = match self.lent.get(&cas_key) {
            Ok(opt) => opt,
            Err(why) => {
                bstd::error::ignored(why, Ignore::LocalStoreErrorTranslated);
                return Err(RemoteCasClientError::LocalStoreFailed);
            }
        };
        match opt {
            Some(held) => {
                out.try_extend_from_slice(alloc, held.bytes)
                    .map_err(|_| RemoteCasClientError::AllocFailure)?;
                Ok(true)
            }
            None => Ok(false),
        }
    }
}

/// Summary of one `flush_and_pull` round against the streaming Remote CAS.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct PullRoundSummary {
    pub(crate) public_cdn_hits: u32,
    pub(crate) private_batch_requests: u32,
    pub(crate) private_batch_hits: u32,
    pub(crate) remote_misses: u32,
    pub(crate) pulled_bytes: u64,
}

/// Summary of one `flush_and_push_deltas` round against the streaming Remote CAS.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct PushRoundSummary {
    pub(crate) push_batches: u32,
    pub(crate) accepted_records: u32,
    pub(crate) deduplicated_records: u32,
    pub(crate) rejected_records: u32,
    pub(crate) pushed_bytes: u64,
}

/// Non-blocking parallel boot handle that overlaps fetching the 64 KiB `BLZBLM01` Bloom Have-Index
/// with local workspace scanning (`locate` / `Units`) (Rule 100: zero phase barrier!).
pub(crate) struct BootBloomPrefetch {
    pub(crate) endpoint: RemoteCasEndpoint,
    #[cfg(feature = "fetch")]
    rx: Option<blaze_core::chan::Receiver<(u64, blaze_http::driver::Fetched<'static>)>>,
    #[cfg(feature = "fetch")]
    _handle: Option<blaze_http::driver::Handle>,
}

impl BootBloomPrefetch {
    /// Launches the 64 KiB `BLZBLM01` Bloom Have-Index GET immediately without waiting for local
    /// workspace discovery to finish.
    pub(crate) fn start(
        endpoint: RemoteCasEndpoint,
        offline: bool,
        heap: &'static blaze_own::Heap,
    ) -> Result<BootBloomPrefetch, RemoteCasClientError> {
        let bloom_url = endpoint.have_index_url()?;
        if offline {
            return Ok(BootBloomPrefetch {
                endpoint,
                #[cfg(feature = "fetch")]
                rx: None,
                #[cfg(feature = "fetch")]
                _handle: None,
            });
        }
        #[cfg(feature = "fetch")]
        {
            use blaze_http::driver::Fetched;
            use blaze_http::{Method, Request};

            let shared = heap.shared();
            let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
            let Ok(tls) = blaze_http::roots::system(places, heap.alloc()) else {
                return Ok(BootBloomPrefetch { endpoint, rx: None, _handle: None });
            };
            let config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls,
                user_agent: REMOTE_CAS_USER_AGENT,
                timeout: REMOTE_CAS_TIMEOUT,
                alloc: shared,
            });
            let Ok(handle) = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 2)
            else {
                return Ok(BootBloomPrefetch { endpoint, rx: None, _handle: None });
            };
            let https_only = bloom_url.as_str().starts_with("https://");
            let request = Request {
                method: Method::Get,
                url: blaze_own::String::from_str_in(bloom_url.as_str(), shared),
                range: None,
                headers: blaze_own::Vec::new_in(shared),
                body: blaze_own::Vec::new_in(shared),
                gzip: false,
                most: MAX_BLOOM_WIRE_BYTES,
                https_only,
            };
            let (tx, rx) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
            handle.fetch(request, REMOTE_CAS_TIMEOUT, 1, &tx);
            drop(tx);
            Ok(BootBloomPrefetch { endpoint, rx: Some(rx), _handle: Some(handle) })
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (bloom_url, heap);
            Ok(BootBloomPrefetch { endpoint })
        }
    }

    /// Joins the in-flight boot Bloom prefetch and copies the verified bytes into `out_buf`
    /// (`Ok(true)` if 200 OK, `Ok(false)` if 404 or offline).
    pub(crate) fn collect_into<'id, A: Allocator>(
        self,
        out_buf: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError> {
        #[cfg(feature = "fetch")]
        {
            let Some(rx) = self.rx else {
                return Ok(false);
            };
            let wait = REMOTE_CAS_TIMEOUT.saturating_add(REMOTE_CAS_WAIT_SLACK);
            match blaze_http::mailbox::answer("remote CAS boot BLZBLM01 prefetch", &rx, wait) {
                Ok(Some((_, blaze_http::driver::Fetched::Answered { status: 200, body, .. }))) => {
                    out_buf
                        .try_extend_from_slice(alloc, body.as_slice())
                        .map_err(|_| RemoteCasClientError::AllocFailure)?;
                    Ok(true)
                }
                Ok(Some((_, blaze_http::driver::Fetched::Answered { status: 404, .. }))) => {
                    Ok(false)
                }
                Ok(Some((_, blaze_http::driver::Fetched::Answered { status, .. }))) => {
                    Err(RemoteCasClientError::HttpStatus { status })
                }
                Ok(Some((_, blaze_http::driver::Fetched::TimedOut))) | Err(_) => {
                    Err(RemoteCasClientError::TransportTimedOut)
                }
                Ok(Some((_, blaze_http::driver::Fetched::Failed(_)))) | Ok(None) => {
                    Err(RemoteCasClientError::TransportFailed)
                }
            }
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (out_buf, alloc);
            Ok(false)
        }
    }
}

/// Summary returned after verifying and ingesting a branch working-set `BLZBAT01` seed pack.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct SeedIngestSummary {
    pub(crate) ingested_records: u32,
    pub(crate) skipped_existing: u32,
    pub(crate) missing_records: u32,
    pub(crate) ingested_bytes: u64,
}

/// Rule-74 verify-once ingester for a `BLZBAT01` branch working-set seed pack returned by
/// `GET /v1/cas/seed/{owner}/{repo}/{branch}`: verifies BLAKE3 digest and `PublicOss` signature
/// on EVERY record BEFORE writing a single byte into `sink`.
pub(crate) fn ingest_seed_pack<'id, S: LocalCasRecordSink, A: Allocator>(
    seed_wire: &[u8],
    namespace: RecordNamespace,
    sink: &mut S,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SeedIngestSummary, RemoteCasClientError> {
    let decoded = LinearGuard::new(
        decode_pull_batch_resp(seed_wire, MAX_BATCH_PAYLOAD_BYTES, alloc)
            .map_err(RemoteCasClientError::Cas)?,
        move |d| d.free(alloc),
    );
    let mut summary = SeedIngestSummary {
        ingested_records: 0,
        skipped_existing: 0,
        missing_records: 0,
        ingested_bytes: 0,
    };
    for item in decoded.items() {
        match item.status {
            BatchItemStatus::Missing => {
                summary.missing_records = summary.missing_records.saturating_add(1);
            }
            BatchItemStatus::Found => {
                if sink.contains(&item.key)? {
                    summary.skipped_existing = summary.skipped_existing.saturating_add(1);
                    continue;
                }
                // Rule 74: verify BLAKE3 + size cap + PublicOss signature BEFORE touching local store!
                let verified = verify_fetched_record(
                    &item.key,
                    namespace,
                    DEFAULT_MAX_RECORD_BYTES,
                    item.payload,
                    item.signature_verified,
                )
                .map_err(RemoteCasClientError::Cas)?;
                sink.put_verified_record(&verified)?;
                summary.ingested_records = summary.ingested_records.saturating_add(1);
                summary.ingested_bytes = summary
                    .ingested_bytes
                    .saturating_add(u64::try_from(verified.payload().len()).unwrap_or(u64::MAX));
            }
        }
    }
    Ok(summary)
}

/// Non-blocking checkout-overlapped handle prefetching `GET /v1/cas/seed/{owner}/{repo}/{branch}`
/// concurrently with `git checkout` / bootstrap / workspace scan (Rule 100: zero blocking RTTs!).
pub(crate) struct BootSeedPrefetch {
    pub(crate) endpoint: RemoteCasEndpoint,
    #[cfg(feature = "fetch")]
    rx: Option<blaze_core::chan::Receiver<(u64, blaze_http::driver::Fetched<'static>)>>,
    #[cfg(feature = "fetch")]
    _handle: Option<blaze_http::driver::Handle>,
}

impl BootSeedPrefetch {
    /// Launches `GET /v1/cas/seed/{owner}/{repo}/{branch}` immediately in the background.
    #[expect(clippy::too_many_arguments, reason = "explicit endpoint, repo coordinates, auth, and heap capability")]
    pub(crate) fn start(
        endpoint: RemoteCasEndpoint,
        owner: &str,
        repo: &str,
        branch: &str,
        auth_header: Option<&str>,
        offline: bool,
        heap: &'static blaze_own::Heap,
    ) -> Result<BootSeedPrefetch, RemoteCasClientError> {
        let seed_url = endpoint.branch_seed_url(owner, repo, branch)?;
        if offline {
            return Ok(BootSeedPrefetch {
                endpoint,
                #[cfg(feature = "fetch")]
                rx: None,
                #[cfg(feature = "fetch")]
                _handle: None,
            });
        }
        #[cfg(feature = "fetch")]
        {
            use blaze_http::driver::Fetched;
            use blaze_http::{Method, Request};

            let shared = heap.shared();
            let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
            let Ok(tls) = blaze_http::roots::system(places, heap.alloc()) else {
                return Ok(BootSeedPrefetch { endpoint, rx: None, _handle: None });
            };
            let config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls,
                user_agent: REMOTE_CAS_USER_AGENT,
                timeout: REMOTE_CAS_TIMEOUT,
                alloc: shared,
            });
            let Ok(handle) = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 2)
            else {
                return Ok(BootSeedPrefetch { endpoint, rx: None, _handle: None });
            };
            let mut req_headers = blaze_own::Vec::new_in(shared);
            if let Some(auth) = auth_header {
                let val = bearer_value_of(auth);
                req_headers.push((
                    blaze_own::String::from_str_in("Authorization", shared),
                    blaze_own::String::from_str_in(val, shared),
                ));
            }
            let https_only = seed_url.as_str().starts_with("https://");
            let request = Request {
                method: Method::Get,
                url: blaze_own::String::from_str_in(seed_url.as_str(), shared),
                range: None,
                headers: req_headers,
                body: blaze_own::Vec::new_in(shared),
                gzip: false,
                most: MAX_SEED_PACK_WIRE_BYTES,
                https_only,
            };
            let (tx, rx) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
            handle.fetch(request, REMOTE_CAS_TIMEOUT, 1, &tx);
            drop(tx);
            Ok(BootSeedPrefetch { endpoint, rx: Some(rx), _handle: Some(handle) })
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (seed_url, auth_header, heap);
            Ok(BootSeedPrefetch { endpoint })
        }
    }

    /// Joins the in-flight branch seed prefetch, verifies every `BLZBAT01` record via Rule 74,
    /// and writes verified records into `sink` (`Ok(None)` on 404 or offline).
    pub(crate) fn collect_and_ingest<'id, S: LocalCasRecordSink, A: Allocator>(
        self,
        sink: &mut S,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Option<SeedIngestSummary>, RemoteCasClientError> {
        #[cfg(feature = "fetch")]
        {
            let Some(rx) = self.rx else {
                return Ok(None);
            };
            let wait = REMOTE_CAS_TIMEOUT.saturating_add(REMOTE_CAS_WAIT_SLACK);
            match blaze_http::mailbox::answer("remote CAS branch seed prefetch", &rx, wait) {
                Ok(Some((_, blaze_http::driver::Fetched::Answered { status: 200, body, .. }))) => {
                    let summary = ingest_seed_pack(
                        body.as_slice(),
                        self.endpoint.mode.namespace(),
                        sink,
                        alloc,
                    )?;
                    Ok(Some(summary))
                }
                Ok(Some((_, blaze_http::driver::Fetched::Answered { status: 404, .. }))) => Ok(None),
                Ok(Some((_, blaze_http::driver::Fetched::Answered { status, .. }))) => {
                    Err(RemoteCasClientError::HttpStatus { status })
                }
                Ok(Some((_, blaze_http::driver::Fetched::TimedOut))) | Err(_) => {
                    Err(RemoteCasClientError::TransportTimedOut)
                }
                Ok(Some((_, blaze_http::driver::Fetched::Failed(_)))) | Ok(None) => {
                    Err(RemoteCasClientError::TransportFailed)
                }
            }
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (sink, alloc);
            Ok(None)
        }
    }
}

/// Linear zero-stored-allocator driver over [`RemoteCasSync`] bridging `blaze_fetch::remote_cas`
/// to [`RemoteCasTransport`] and [`LocalCasRecordSink`].
#[blaze::linear]
pub(crate) struct RemoteCasClient<'id> {
    endpoint: RemoteCasEndpoint,
    sync: RemoteCasSync<'id>,
}

impl<'id> RemoteCasClient<'id> {
    /// Initializes [`RemoteCasSync`] for `endpoint`, immediately queueing the boot `BLZBLM01`
    /// prefetch action.
    pub(crate) fn start<A: Allocator>(
        endpoint: RemoteCasEndpoint,
        prefetch_pgo: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<RemoteCasClient<'id>, RemoteCasClientError> {
        let cfg = endpoint.sync_config(prefetch_pgo)?;
        let sync = RemoteCasSync::start(cfg, alloc).map_err(RemoteCasClientError::Cas)?;
        Ok(RemoteCasClient { endpoint, sync })
    }

    #[inline]
    pub(crate) const fn endpoint(&self) -> RemoteCasEndpoint {
        self.endpoint
    }

    #[inline]
    pub(crate) const fn stats(&self) -> RemoteCasStats {
        self.sync.stats()
    }

    #[inline]
    pub(crate) fn sync(&self) -> &RemoteCasSync<'id> {
        &self.sync
    }

    /// Executes the initial `PrefetchBootIndex` action over `transport`, verifying the `BLZBLM01`
    /// Bloom Have-Index once (Rule 74) and promoting any already-queued keys.
    pub(crate) fn prefetch_boot_bloom<T: RemoteCasTransport, A: Allocator>(
        &mut self,
        transport: &mut T,
        auth_header: Option<&str>,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError> {
        let actions = LinearGuard::new(
            self.sync.drain_actions(alloc).map_err(RemoteCasClientError::Cas)?,
            move |v: UnmanagedVec<'id, RemoteCasAction>| v.free(alloc),
        );
        let mut fetched_any = false;
        for action in actions.as_slice() {
            if let RemoteCasAction::PrefetchBootIndex { bloom_url, requires_oidc, .. } = action {
                let resolved_url = self.endpoint.resolve_action_url(bloom_url.as_str())?;
                let auth = if *requires_oidc { auth_header } else { None };
                let mut raw = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                let found = transport.get_bytes(
                    resolved_url.as_str(),
                    auth,
                    MAX_BLOOM_WIRE_BYTES,
                    &mut raw,
                    alloc,
                )?;
                if found {
                    self.sync
                        .on_boot_bloom_received(raw.as_slice(), now_ms, alloc)
                        .map_err(RemoteCasClientError::Cas)?;
                    fetched_any = true;
                } else {
                    self.sync
                        .on_boot_bloom_absent(now_ms, alloc)
                        .map_err(RemoteCasClientError::Cas)?;
                }
            }
        }
        Ok(fetched_any)
    }

    /// Feeds already-fetched `BLZBLM01` bytes from a parallel [`BootBloomPrefetch`] handle.
    pub(crate) fn on_boot_bloom_bytes<A: Allocator>(
        &mut self,
        raw_bloom_bytes: Option<&[u8]>,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasClientError> {
        let _actions = LinearGuard::new(
            self.sync.drain_actions(alloc).map_err(RemoteCasClientError::Cas)?,
            move |v: UnmanagedVec<'id, RemoteCasAction>| v.free(alloc),
        );
        match raw_bloom_bytes {
            Some(bytes) => self
                .sync
                .on_boot_bloom_received(bytes, now_ms, alloc)
                .map_err(RemoteCasClientError::Cas),
            None => self
                .sync
                .on_boot_bloom_absent(now_ms, alloc)
                .map_err(RemoteCasClientError::Cas),
        }
    }

    /// Non-blocking key lookup against `sink` + remote Bloom filter:
    /// - Local hit -> [`KeyResolution::LocalHit`] (`0 ms` network).
    /// - Guaranteed Bloom miss -> [`KeyResolution::CompileLocallyNow`] (`0 ms` network wait!).
    /// - Bloom hit -> [`KeyResolution::QueuedRemoteFetch`].
    pub(crate) fn request_key<S: LocalCasRecordSink, A: Allocator>(
        &mut self,
        key: [u8; 32],
        ns: RecordNamespace,
        sink: &S,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<KeyResolution, RemoteCasClientError> {
        let is_local = sink.contains(&key)?;
        self.sync
            .on_key_needed(key, ns, is_local, now_ms, alloc)
            .map_err(RemoteCasClientError::Cas)
    }

    /// Advances the coalescing window and executes all pending `PublicOss` CDN GETs and 1-RTT
    /// `OrgPrivate` `BLZBAT01` batch POSTs, verifying BLAKE3 on every received record BEFORE
    /// writing into `sink` (Rule 74).
    pub(crate) fn flush_and_pull<T: RemoteCasTransport, S: LocalCasRecordSink, A: Allocator>(
        &mut self,
        transport: &mut T,
        sink: &mut S,
        auth_header: Option<&str>,
        flush_now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PullRoundSummary, RemoteCasClientError> {
        self.sync
            .on_tick(flush_now_ms, alloc)
            .map_err(RemoteCasClientError::Cas)?;

        let actions = LinearGuard::new(
            self.sync.drain_actions(alloc).map_err(RemoteCasClientError::Cas)?,
            move |v: UnmanagedVec<'id, RemoteCasAction>| v.free(alloc),
        );

        let mut summary = PullRoundSummary {
            public_cdn_hits: 0,
            private_batch_requests: 0,
            private_batch_hits: 0,
            remote_misses: 0,
            pulled_bytes: 0,
        };

        for action in actions.as_slice() {
            match *action {
                RemoteCasAction::PrefetchBootIndex { .. } | RemoteCasAction::PushDeltaBatch { .. } => {}
                RemoteCasAction::FetchPublicCdn { key, url } => {
                    let resolved_url = self.endpoint.resolve_action_url(url.as_str())?;
                    let mut body = LinearGuard::new(
                        UnmanagedVec::new(),
                        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                    );
                    let found = transport.get_bytes(
                        resolved_url.as_str(),
                        None,
                        DEFAULT_MAX_RECORD_BYTES,
                        &mut body,
                        alloc,
                    )?;
                    if !found {
                        let _ = self.sync.on_remote_miss();
                        summary.remote_misses = summary.remote_misses.saturating_add(1);
                        continue;
                    }
                    // Rule 74: verify BLAKE3 + PublicOss signature BEFORE touching local store!
                    let verified = self
                        .sync
                        .on_remote_record_received(&key, RecordNamespace::PublicOss, body.as_slice(), true)
                        .map_err(RemoteCasClientError::Cas)?;
                    sink.put_verified_record(&verified)?;
                    summary.public_cdn_hits = summary.public_cdn_hits.saturating_add(1);
                    summary.pulled_bytes = summary
                        .pulled_bytes
                        .saturating_add(u64::try_from(verified.payload().len()).unwrap_or(u64::MAX));
                }
                RemoteCasAction::FetchPrivateBatch {
                    batch_id,
                    org_id,
                    endpoint_url,
                    requires_oidc,
                    ..
                } => {
                    let keys = self
                        .sync
                        .pull_batch_keys(batch_id)
                        .ok_or(RemoteCasClientError::MissingBatchRecord)?;
                    let req_wire = LinearGuard::new(
                        encode_pull_batch_req(keys, alloc).map_err(RemoteCasClientError::Cas)?,
                        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                    );
                    let resolved_url = self.endpoint.resolve_action_url(endpoint_url.as_str())?;
                    let auth = if requires_oidc { auth_header } else { None };
                    let mut resp_wire = LinearGuard::new(
                        UnmanagedVec::new(),
                        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                    );
                    let max_resp = u64::try_from(MAX_BATCH_PAYLOAD_BYTES).unwrap_or(u64::MAX);
                    transport.post_batch(
                        resolved_url.as_str(),
                        auth,
                        req_wire.as_slice(),
                        max_resp,
                        &mut resp_wire,
                        alloc,
                    )?;
                    summary.private_batch_requests = summary.private_batch_requests.saturating_add(1);

                    let decoded = LinearGuard::new(
                        decode_pull_batch_resp(resp_wire.as_slice(), MAX_BATCH_PAYLOAD_BYTES, alloc)
                            .map_err(RemoteCasClientError::Cas)?,
                        move |d| d.free(alloc),
                    );
                    let ns = RecordNamespace::OrgPrivate { org_id };
                    for item in decoded.items() {
                        match item.status {
                            BatchItemStatus::Missing => {
                                let _ = self.sync.on_remote_miss();
                                summary.remote_misses = summary.remote_misses.saturating_add(1);
                            }
                            BatchItemStatus::Found => {
                                // Rule 74: verify BLAKE3 digest on every batch item BEFORE store put!
                                let verified = self
                                    .sync
                                    .on_remote_record_received(
                                        &item.key,
                                        ns,
                                        item.payload,
                                        item.signature_verified,
                                    )
                                    .map_err(RemoteCasClientError::Cas)?;
                                sink.put_verified_record(&verified)?;
                                summary.private_batch_hits =
                                    summary.private_batch_hits.saturating_add(1);
                                summary.pulled_bytes = summary.pulled_bytes.saturating_add(
                                    u64::try_from(verified.payload().len()).unwrap_or(u64::MAX),
                                );
                            }
                        }
                    }
                }
            }
        }

        Ok(summary)
    }

    /// Registers a newly compiled record for delta-only push (`!bloom.might_have(key)`).
    pub(crate) fn on_record_produced<A: Allocator>(
        &mut self,
        record: ProducedRecord,
        auth: PushAuth<'_>,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PushEnqueueOutcome, RemoteCasClientError> {
        self.sync
            .on_record_produced(record, auth, now_ms, alloc)
            .map_err(RemoteCasClientError::Cas)
    }

    /// Finishes the build, encodes all delta-only `PushDeltaBatch` records into `BLZBAT01` frames,
    /// pushes them with keyless GitHub Actions OIDC auth, and verifies every [`PushBatchAck`].
    pub(crate) fn flush_and_push_deltas<
        T: RemoteCasTransport,
        S: LocalCasRecordSink,
        A: Allocator,
    >(
        &mut self,
        transport: &mut T,
        sink: &S,
        auth: PushAuth<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PushRoundSummary, RemoteCasClientError> {
        let auth_hdr = auth
            .authorization_header()
            .map_err(RemoteCasClientError::Cas)?;
        let auth_str = auth_hdr.as_ref().map(FixedString::as_str);

        self.sync
            .finish_build(alloc)
            .map_err(RemoteCasClientError::Cas)?;

        let actions = LinearGuard::new(
            self.sync.drain_actions(alloc).map_err(RemoteCasClientError::Cas)?,
            move |v: UnmanagedVec<'id, RemoteCasAction>| v.free(alloc),
        );

        let mut summary = PushRoundSummary {
            push_batches: 0,
            accepted_records: 0,
            deduplicated_records: 0,
            rejected_records: 0,
            pushed_bytes: 0,
        };

        for action in actions.as_slice() {
            let RemoteCasAction::PushDeltaBatch {
                batch_id,
                endpoint_url,
                total_bytes,
                requires_oidc,
                ..
            } = *action
            else {
                continue;
            };
            let recs = self
                .sync
                .push_batch_records(batch_id)
                .ok_or(RemoteCasClientError::MissingBatchRecord)?;

            // Materialize all payload bytes into one flat contiguous scratch buffer + span table
            // so `BatchPushItem<'_>` slices stay zero-stored-allocator and borrow cleanly.
            let mut flat_payloads = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            let mut spans = LinearGuard::new(
                UnmanagedVec::try_with_capacity_in(alloc, recs.len())
                    .map_err(|_| RemoteCasClientError::AllocFailure)?,
                move |v: UnmanagedVec<'id, ([u8; 32], usize, usize)>| v.free(alloc),
            );
            for rec in recs {
                let start = flat_payloads.len();
                let found = sink.read_record(&rec.key, &mut flat_payloads, alloc)?;
                if !found {
                    return Err(RemoteCasClientError::MissingBatchRecord);
                }
                let end = flat_payloads.len();
                spans
                    .try_push(alloc, (rec.key, start, end))
                    .map_err(|_| RemoteCasClientError::AllocFailure)?;
            }

            let req_wire = {
                let flat_slice = flat_payloads.as_slice();
                let mut items = LinearGuard::new(
                    UnmanagedVec::try_with_capacity_in(alloc, spans.len())
                        .map_err(|_| RemoteCasClientError::AllocFailure)?,
                    move |v: UnmanagedVec<'id, BatchPushItem<'_>>| v.free(alloc),
                );
                for &(key, start, end) in spans.as_slice() {
                    let payload = flat_slice
                        .get(start..end)
                        .ok_or(RemoteCasClientError::MissingBatchRecord)?;
                    items
                        .try_push(alloc, BatchPushItem { key, payload })
                        .map_err(|_| RemoteCasClientError::AllocFailure)?;
                }
                LinearGuard::new(
                    encode_push_batch_req(items.as_slice(), MAX_BATCH_PAYLOAD_BYTES, alloc)
                        .map_err(RemoteCasClientError::Cas)?,
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                )
            };

            let resolved_url = self.endpoint.resolve_action_url(endpoint_url.as_str())?;
            let batch_auth = if requires_oidc { auth_str } else { None };
            let mut resp_wire = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            transport.post_batch(
                resolved_url.as_str(),
                batch_auth,
                req_wire.as_slice(),
                1024,
                &mut resp_wire,
                alloc,
            )?;
            let ack: PushBatchAck =
                decode_push_batch_resp(resp_wire.as_slice()).map_err(RemoteCasClientError::Cas)?;
            summary.push_batches = summary.push_batches.saturating_add(1);
            summary.accepted_records = summary.accepted_records.saturating_add(ack.accepted_count);
            summary.deduplicated_records =
                summary.deduplicated_records.saturating_add(ack.deduplicated_count);
            summary.rejected_records = summary.rejected_records.saturating_add(ack.rejected_count);
            summary.pushed_bytes = summary.pushed_bytes.saturating_add(total_bytes);
        }

        Ok(summary)
    }

    #[blaze::consumes]
    pub(crate) fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.sync.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RemoteCasClient<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_fetch::remote_cas::{
        BatchRespItem, BloomHaveIndex, decode_pull_batch_req, decode_push_batch_req, encode_bloom,
        encode_pull_batch_resp, encode_push_batch_resp,
    };
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{FixedVec, with_brand};

    const SAMPLE_JWT: &str = "eyJhbGciOiJSUzI1NiJ9.eyJzdWIiOiJyZXBvOmFjbWUvYXBwIn0.sigbytes1234";

    #[derive(Clone, Copy)]
    struct StoredBytes {
        key: [u8; 32],
        buf: [u8; 128],
        len: usize,
    }

    impl StoredBytes {
        fn new(seed: u8, len: usize) -> StoredBytes {
            let mut buf = [0u8; 128];
            let mut i = 0usize;
            while i < len {
                buf[i] = seed.wrapping_add(u8::try_from(i & 0xff).unwrap_or(0));
                i += 1;
            }
            let key = blaze_ids::b3::hash(&buf[..len]);
            StoredBytes { key, buf, len }
        }

        fn as_slice(&self) -> &[u8] {
            &self.buf[..self.len]
        }
    }

    struct InMemoryCasSink {
        entries: FixedVec<StoredBytes, 64>,
    }

    impl InMemoryCasSink {
        fn new() -> InMemoryCasSink {
            InMemoryCasSink { entries: FixedVec::new() }
        }

        fn seed(&mut self, item: StoredBytes) {
            let _ = self.entries.try_push(item);
        }

        fn len(&self) -> usize {
            self.entries.len()
        }
    }

    impl LocalCasRecordSink for InMemoryCasSink {
        fn contains(&self, key: &[u8; 32]) -> Result<bool, RemoteCasClientError> {
            Ok(self.entries.as_slice().iter().any(|e| &e.key == key))
        }

        fn put_verified_record(
            &mut self,
            verified: &VerifiedRemoteRecord<'_>,
        ) -> Result<(), RemoteCasClientError> {
            if self.contains(verified.key())? {
                return Ok(());
            }
            let mut buf = [0u8; 128];
            let len = verified.payload().len();
            let dst = buf.get_mut(..len).ok_or(RemoteCasClientError::AllocFailure)?;
            dst.copy_from_slice(verified.payload());
            self.entries
                .try_push(StoredBytes { key: *verified.key(), buf, len })
                .map_err(|_| RemoteCasClientError::AllocFailure)
        }

        fn read_record<'id, A: Allocator>(
            &self,
            key: &[u8; 32],
            out: &mut UnmanagedVec<'id, u8>,
            alloc: &BrandedAlloc<'id, A>,
        ) -> Result<bool, RemoteCasClientError> {
            for e in self.entries.as_slice() {
                if &e.key == key {
                    out.try_extend_from_slice(alloc, e.as_slice())
                        .map_err(|_| RemoteCasClientError::AllocFailure)?;
                    return Ok(true);
                }
            }
            Ok(false)
        }
    }

    struct MockCasServer<'b> {
        bloom_wire: &'b [u8],
        remote_records: FixedVec<StoredBytes, 64>,
        tamper_key: Option<[u8; 32]>,
        get_calls: usize,
        post_pull_calls: usize,
        post_push_calls: usize,
        pushed_keys: FixedVec<[u8; 32], 64>,
        last_auth_seen: FixedString<MAX_AUTH_HEADER_BYTES>,
    }

    impl<'b> MockCasServer<'b> {
        fn new(bloom_wire: &'b [u8]) -> MockCasServer<'b> {
            MockCasServer {
                bloom_wire,
                remote_records: FixedVec::new(),
                tamper_key: None,
                get_calls: 0,
                post_pull_calls: 0,
                post_push_calls: 0,
                pushed_keys: FixedVec::new(),
                last_auth_seen: FixedString::new(),
            }
        }

        fn insert_remote(&mut self, item: StoredBytes) {
            let _ = self.remote_records.try_push(item);
        }

        fn find_remote(&self, key: &[u8; 32]) -> Option<&StoredBytes> {
            self.remote_records.as_slice().iter().find(|r| &r.key == key)
        }
    }

    impl RemoteCasTransport for MockCasServer<'_> {
        fn get_bytes<'id, A: Allocator>(
            &mut self,
            url: &str,
            auth_header: Option<&str>,
            _max_bytes: u64,
            out_buf: &mut UnmanagedVec<'id, u8>,
            alloc: &BrandedAlloc<'id, A>,
        ) -> Result<bool, RemoteCasClientError> {
            self.get_calls += 1;
            if let Some(auth) = auth_header {
                self.last_auth_seen.clear();
                let _ = self.last_auth_seen.try_push_str(auth);
            }
            if url.ends_with(HAVE_INDEX_PATH_SUFFIX) {
                out_buf
                    .try_extend_from_slice(alloc, self.bloom_wire)
                    .map_err(|_| RemoteCasClientError::AllocFailure)?;
                return Ok(true);
            }
            // Public CDN record GET: `.../pub/v1/<64-hex>`.
            let hex = url.rsplit('/').next().unwrap_or("");
            if hex.len() != 64 {
                return Ok(false);
            }
            for rec in self.remote_records.as_slice() {
                let mut hbuf = [0u8; 64];
                let rhex = blaze_hex::encode_array_str::<32, 64>(&rec.key, &mut hbuf);
                if rhex == hex {
                    let start = out_buf.len();
                    out_buf
                        .try_extend_from_slice(alloc, rec.as_slice())
                        .map_err(|_| RemoteCasClientError::AllocFailure)?;
                    if self.tamper_key == Some(rec.key)
                        && let Some(first) = out_buf.as_mut_slice().get_mut(start)
                    {
                        *first ^= 0x01;
                    }
                    return Ok(true);
                }
            }
            Ok(false)
        }

        fn post_batch<'id, A: Allocator>(
            &mut self,
            _url: &str,
            auth_header: Option<&str>,
            req_body: &[u8],
            _max_resp_bytes: u64,
            out_buf: &mut UnmanagedVec<'id, u8>,
            alloc: &BrandedAlloc<'id, A>,
        ) -> Result<(), RemoteCasClientError> {
            if let Some(auth) = auth_header {
                self.last_auth_seen.clear();
                let _ = self.last_auth_seen.try_push_str(auth);
            }
            if let Ok(pull_req) = decode_pull_batch_req(req_body) {
                self.post_pull_calls += 1;
                let mut tampered_buf = [0u8; 128];
                let mut tampered_len = 0usize;
                if let Some(tk) = self.tamper_key
                    && let Some(rec) = self.find_remote(&tk)
                {
                    tampered_len = rec.len;
                    tampered_buf[..tampered_len].copy_from_slice(rec.as_slice());
                    if tampered_len > 0 {
                        tampered_buf[0] ^= 0x80;
                    }
                }
                let mut resp_items = FixedVec::<BatchRespItem<'_>, 64>::new();
                for i in 0..pull_req.len() {
                    let Some(k) = pull_req.key(i) else { continue };
                    if let Some(rec) = self.find_remote(&k) {
                        if self.tamper_key == Some(k) {
                            let _ = resp_items.try_push(BatchRespItem {
                                key: k,
                                status: BatchItemStatus::Found,
                                signature_verified: true,
                                payload: &tampered_buf[..tampered_len],
                            });
                        } else {
                            let _ = resp_items.try_push(BatchRespItem {
                                key: k,
                                status: BatchItemStatus::Found,
                                signature_verified: true,
                                payload: rec.as_slice(),
                            });
                        }
                    } else {
                        let _ = resp_items.try_push(BatchRespItem {
                            key: k,
                            status: BatchItemStatus::Missing,
                            signature_verified: false,
                            payload: &[],
                        });
                    }
                }
                let encoded = LinearGuard::new(
                    encode_pull_batch_resp(resp_items.as_slice(), MAX_BATCH_PAYLOAD_BYTES, alloc)
                        .map_err(RemoteCasClientError::Cas)?,
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                out_buf
                    .try_extend_from_slice(alloc, encoded.as_slice())
                    .map_err(|_| RemoteCasClientError::AllocFailure)?;
                return Ok(());
            }

            let push_req = LinearGuard::new(
                decode_push_batch_req(req_body, MAX_BATCH_PAYLOAD_BYTES, alloc)
                    .map_err(RemoteCasClientError::Cas)?,
                move |d| d.free(alloc),
            );
            self.post_push_calls += 1;
            let mut accepted = 0u32;
            for item in push_req.items() {
                let _ = self.pushed_keys.try_push(item.key);
                accepted += 1;
            }
            let ack = encode_push_batch_resp(PushBatchAck {
                accepted_count: accepted,
                deduplicated_count: 0,
                rejected_count: 0,
            });
            out_buf
                .try_extend_from_slice(alloc, &ack)
                .map_err(|_| RemoteCasClientError::AllocFailure)?;
            Ok(())
        }
    }

    fn must_ok<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("{msg}"),
        }
    }

    fn must_err<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> E {
        match res {
            Ok(_) => panic!("{msg}"),
            Err(e) => e,
        }
    }

    #[test]
    fn remote_cas_bloom_1rtt_batch_pull_skips_local_and_bloom_misses() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let endpoint = must_ok(
                RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme"),
                "org endpoint",
            );
            let ns = endpoint.mode.namespace();

            let local_rec = StoredBytes::new(1, 32);
            let remote_a = StoredBytes::new(2, 40);
            let remote_b = StoredBytes::new(3, 48);
            let miss_rec = StoredBytes::new(4, 24);

            // Build remote 64 KiB BLZBLM01 Bloom index containing remote_a and remote_b only.
            let mut bloom = LinearGuard::new(
                must_ok(BloomHaveIndex::try_default_64k(&alloc), "bloom"),
                |b| b.free(&alloc),
            );
            bloom.insert(&remote_a.key);
            bloom.insert(&remote_b.key);
            let bloom_wire = LinearGuard::new(
                must_ok(encode_bloom(&bloom, &alloc), "encode bloom"),
                |v| v.free(&alloc),
            );

            let mut server = MockCasServer::new(bloom_wire.as_slice());
            server.insert_remote(remote_a);
            server.insert_remote(remote_b);

            let mut sink = InMemoryCasSink::new();
            sink.seed(local_rec);

            let mut client = LinearGuard::new(
                must_ok(RemoteCasClient::start(endpoint, false, &alloc), "start client"),
                |c| c.free(&alloc),
            );
            let loaded = must_ok(
                client.prefetch_boot_bloom(&mut server, Some("Authorization: Bearer tok"), 0, &alloc),
                "boot bloom",
            );
            assert!(loaded);
            assert_eq!(server.get_calls, 1);

            // Local hit -> 0 network.
            assert!(
                must_ok(client.request_key(local_rec.key, ns, &sink, 1, &alloc), "local")
                    == KeyResolution::LocalHit
            );
            // Guaranteed Bloom miss -> CompileLocallyNow immediately (0 ms network wait!).
            assert!(
                must_ok(client.request_key(miss_rec.key, ns, &sink, 1, &alloc), "miss")
                    == KeyResolution::CompileLocallyNow
            );
            // Remote Bloom hits -> coalesced into ONE 1-RTT BLZBAT01 POST!
            assert!(
                must_ok(client.request_key(remote_a.key, ns, &sink, 1, &alloc), "hit a")
                    == KeyResolution::QueuedRemoteFetch
            );
            assert!(
                must_ok(client.request_key(remote_b.key, ns, &sink, 1, &alloc), "hit b")
                    == KeyResolution::QueuedRemoteFetch
            );

            let pull = must_ok(
                client.flush_and_pull(
                    &mut server,
                    &mut sink,
                    Some("Authorization: Bearer tok"),
                    10,
                    &alloc,
                ),
                "1-rtt batch pull",
            );
            assert_eq!(pull.private_batch_requests, 1);
            assert_eq!(pull.private_batch_hits, 2);
            assert_eq!(pull.remote_misses, 0);
            assert_eq!(pull.pulled_bytes, 88);
            assert_eq!(server.post_pull_calls, 1);
            assert!(must_ok(sink.contains(&remote_a.key), "contains a"));
            assert!(must_ok(sink.contains(&remote_b.key), "contains b"));
            assert!(!must_ok(sink.contains(&miss_rec.key), "no miss"));
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_blake3_tamper_refuses_before_store_put_on_public_and_private() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let rec = StoredBytes::new(9, 64);

            // 1. PublicOss CDN tamper refusal.
            let pub_ep = must_ok(RemoteCasEndpoint::parse("https://cdn.pkg.ix.dev/pub/v1"), "pub ep");
            let mut bloom = LinearGuard::new(
                must_ok(BloomHaveIndex::try_default_64k(&alloc), "bloom"),
                |b| b.free(&alloc),
            );
            bloom.insert(&rec.key);
            let bloom_wire = LinearGuard::new(
                must_ok(encode_bloom(&bloom, &alloc), "encode bloom"),
                |v| v.free(&alloc),
            );

            let mut server = MockCasServer::new(bloom_wire.as_slice());
            server.insert_remote(rec);
            server.tamper_key = Some(rec.key);

            let mut sink = InMemoryCasSink::new();
            let mut client = LinearGuard::new(
                must_ok(RemoteCasClient::start(pub_ep, false, &alloc), "start"),
                |c| c.free(&alloc),
            );
            assert!(must_ok(client.prefetch_boot_bloom(&mut server, None, 0, &alloc), "bloom"));
            assert!(
                must_ok(
                    client.request_key(rec.key, RecordNamespace::PublicOss, &sink, 1, &alloc),
                    "req",
                ) == KeyResolution::QueuedRemoteFetch
            );
            let err = must_err(
                client.flush_and_pull(&mut server, &mut sink, None, 10, &alloc),
                "tampered public record MUST fail BLAKE3 verification",
            );
            assert!(matches!(
                err,
                RemoteCasClientError::Cas(RemoteCasError::RecordDigestMismatch { .. })
            ));
            // Rule 74: tampered bytes MUST NEVER enter local store!
            assert_eq!(sink.len(), 0);

            // 2. OrgPrivate 1-RTT batch tamper refusal.
            let org_ep = must_ok(RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme"), "org ep");
            let mut org_client = LinearGuard::new(
                must_ok(RemoteCasClient::start(org_ep, false, &alloc), "start org"),
                |c| c.free(&alloc),
            );
            assert!(must_ok(
                org_client.prefetch_boot_bloom(
                    &mut server,
                    Some("Authorization: Bearer tok"),
                    0,
                    &alloc,
                ),
                "org bloom",
            ));
            assert!(
                must_ok(
                    org_client.request_key(rec.key, org_ep.mode.namespace(), &sink, 1, &alloc),
                    "org req",
                ) == KeyResolution::QueuedRemoteFetch
            );
            let org_err = must_err(
                org_client.flush_and_pull(
                    &mut server,
                    &mut sink,
                    Some("Authorization: Bearer tok"),
                    10,
                    &alloc,
                ),
                "tampered private batch item MUST fail BLAKE3 verification",
            );
            assert!(matches!(
                org_err,
                RemoteCasClientError::Cas(RemoteCasError::RecordDigestMismatch { .. })
            ));
            assert_eq!(sink.len(), 0);

            // 3. Tampered BLZBLM01 trailer refusal.
            let mut bad_bloom = LinearGuard::new(
                must_ok(UnmanagedVec::try_from_slice_in(&alloc, bloom_wire.as_slice()), "copy bloom"),
                |v| v.free(&alloc),
            );
            let last = bad_bloom.len() - 1;
            bad_bloom.as_mut_slice()[last] ^= 0x01;
            let mut bad_client = LinearGuard::new(
                must_ok(RemoteCasClient::start(pub_ep, false, &alloc), "start bad"),
                |c| c.free(&alloc),
            );
            let bloom_err = must_err(
                bad_client.on_boot_bloom_bytes(Some(bad_bloom.as_slice()), 0, &alloc),
                "tampered BLZBLM01 trailer MUST fail",
            );
            assert!(matches!(
                bloom_err,
                RemoteCasClientError::Cas(RemoteCasError::BloomTrailerMismatch)
            ));
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_delta_only_oidc_push_skips_bloom_cached_digests() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let endpoint = must_ok(
                RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme"),
                "org endpoint",
            );
            let CasMode::OrgPrivate { org_id } = endpoint.mode else {
                panic!("expected OrgPrivate");
            };
            let ns = RecordNamespace::OrgPrivate { org_id };
            let auth = PushAuth::GitHubOidcOrg { org_id, oidc_jwt: SAMPLE_JWT };

            let mut bloom = LinearGuard::new(
                must_ok(BloomHaveIndex::try_default_64k(&alloc), "bloom"),
                |b| b.free(&alloc),
            );
            let mut sink = InMemoryCasSink::new();
            let mut cached = FixedVec::<StoredBytes, 16>::new();
            let mut deltas = FixedVec::<StoredBytes, 8>::new();

            // 15 records already in remote Bloom filter -> must be SKIPPED (0 bytes uploaded).
            for i in 0u8..15u8 {
                let rec = StoredBytes::new(10u8.wrapping_add(i), 32);
                bloom.insert(&rec.key);
                sink.seed(rec);
                let _ = cached.try_push(rec);
            }
            // 5 brand-new delta records absent from remote Bloom -> must be pushed!
            for i in 0u8..5u8 {
                let rec = StoredBytes::new(100u8.wrapping_add(i), 48);
                assert!(!bloom.might_have(&rec.key));
                sink.seed(rec);
                let _ = deltas.try_push(rec);
            }

            let bloom_wire = LinearGuard::new(
                must_ok(encode_bloom(&bloom, &alloc), "encode bloom"),
                |v| v.free(&alloc),
            );
            let mut server = MockCasServer::new(bloom_wire.as_slice());

            let mut client = LinearGuard::new(
                must_ok(RemoteCasClient::start(endpoint, false, &alloc), "start"),
                |c| c.free(&alloc),
            );
            must_ok(client.on_boot_bloom_bytes(Some(bloom_wire.as_slice()), 0, &alloc), "load bloom");

            for rec in cached.as_slice() {
                let outcome = must_ok(
                    client.on_record_produced(
                        ProducedRecord { key: rec.key, namespace: ns, byte_len: 32 },
                        auth,
                        5,
                        &alloc,
                    ),
                    "cached produced",
                );
                assert!(outcome == PushEnqueueOutcome::SkippedAlreadyCached);
            }
            // Untrusted org OIDC token MUST NOT push PublicOss records.
            let blocked = must_ok(
                client.on_record_produced(
                    ProducedRecord {
                        key: deltas.as_slice()[0].key,
                        namespace: RecordNamespace::PublicOss,
                        byte_len: 48,
                    },
                    auth,
                    5,
                    &alloc,
                ),
                "public blocked",
            );
            assert!(blocked == PushEnqueueOutcome::BlockedByAuth);

            for rec in deltas.as_slice() {
                let outcome = must_ok(
                    client.on_record_produced(
                        ProducedRecord { key: rec.key, namespace: ns, byte_len: 48 },
                        auth,
                        5,
                        &alloc,
                    ),
                    "delta produced",
                );
                assert!(outcome == PushEnqueueOutcome::QueuedBackgroundPush);
            }

            let push = must_ok(
                client.flush_and_push_deltas(&mut server, &sink, auth, &alloc),
                "delta push",
            );
            assert_eq!(push.push_batches, 1);
            assert_eq!(push.accepted_records, 5);
            assert_eq!(push.pushed_bytes, 5 * 48);
            assert_eq!(server.post_push_calls, 1);
            assert_eq!(server.pushed_keys.len(), 5);
            assert!(server.last_auth_seen.as_str().contains(SAMPLE_JWT));
            assert_eq!(client.stats().already_cached_push_skipped, 15);
            assert_eq!(client.stats().already_cached_push_bytes_saved, 15 * 32);
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_endpoint_url_and_oidc_json_parsing() {
        let org = must_ok(RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme-corp/"), "org");
        assert_eq!(org.mode.org_id_str(), Some("acme-corp"));
        assert_eq!(
            must_ok(org.have_index_url(), "idx").as_str(),
            "https://pkg.ix.dev/orgs/acme-corp/v1/cas/have-index"
        );

        let pub_ep = must_ok(RemoteCasEndpoint::parse("https://cdn.pkg.ix.dev/pub/v1"), "pub");
        assert!(pub_ep.mode == CasMode::PublicOss);
        assert_eq!(must_ok(pub_ep.have_index_url(), "pub idx").as_str(), PUBLIC_CDN_HAVE_INDEX_URL);

        // Plaintext non-loopback HTTP MUST be refused.
        assert!(RemoteCasEndpoint::parse("http://evil.example.com/orgs/acme").is_err());
        assert!(RemoteCasEndpoint::parse("").is_err());

        // GitHub Actions OIDC JSON token extraction.
        let json = br#"{"count":1,"value":"eyJhbGciOiJSUzI1NiJ9.eyJzdWIiOiJyZXBvOmFjbWUvYXBwIn0.sigbytes1234"}"#;
        let jwt = must_ok(extract_oidc_jwt_from_json(json), "extract jwt");
        assert_eq!(jwt.as_str(), SAMPLE_JWT);
        assert!(extract_oidc_jwt_from_json(br#"{"count":1,"value":"not-a-jwt"}"#).is_err());
    }

    #[test]
    fn remote_cas_boot_seed_prefetch_verifies_and_ingests_branch_pack_and_refuses_tamper() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let endpoint = must_ok(
                RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme"),
                "org endpoint",
            );
            let seed_url = must_ok(endpoint.branch_seed_url("acme", "mono", "main"), "seed url");
            assert_eq!(seed_url.as_str(), "https://pkg.ix.dev/v1/cas/seed/acme/mono/main");
            // Path traversal segments MUST be refused.
            assert!(endpoint.branch_seed_url("../evil", "mono", "main").is_err());
            assert!(endpoint.branch_seed_url("acme", "mono", "../etc").is_err());

            let r0 = StoredBytes::new(31, 48);
            let r1 = StoredBytes::new(32, 64);
            let items = [
                BatchRespItem {
                    key: r0.key,
                    status: BatchItemStatus::Found,
                    signature_verified: true,
                    payload: r0.as_slice(),
                },
                BatchRespItem {
                    key: r1.key,
                    status: BatchItemStatus::Found,
                    signature_verified: true,
                    payload: r1.as_slice(),
                },
            ];
            let seed_wire = LinearGuard::new(
                must_ok(encode_pull_batch_resp(&items, MAX_BATCH_PAYLOAD_BYTES, &alloc), "encode seed"),
                |v| v.free(&alloc),
            );

            // 1. Honest branch seed pack verifies and populates local store cleanly (skipping duplicates).
            let mut sink = InMemoryCasSink::new();
            sink.seed(r0);
            let summary = must_ok(
                ingest_seed_pack(seed_wire.as_slice(), endpoint.mode.namespace(), &mut sink, &alloc),
                "ingest seed pack",
            );
            assert_eq!(summary.skipped_existing, 1);
            assert_eq!(summary.ingested_records, 1);
            assert_eq!(summary.ingested_bytes, 64);
            assert!(must_ok(sink.contains(&r1.key), "contains r1"));

            // 2. Tampered seed pack (1 flipped bit in r1 payload) MUST fail Rule 74 before touching store!
            let mut bad_payload = [0u8; 64];
            bad_payload.copy_from_slice(r1.as_slice());
            bad_payload[0] ^= 0x01;
            let bad_items = [BatchRespItem {
                key: r1.key,
                status: BatchItemStatus::Found,
                signature_verified: true,
                payload: &bad_payload,
            }];
            let bad_wire = LinearGuard::new(
                must_ok(
                    encode_pull_batch_resp(&bad_items, MAX_BATCH_PAYLOAD_BYTES, &alloc),
                    "encode bad seed",
                ),
                |v| v.free(&alloc),
            );
            let mut clean_sink = InMemoryCasSink::new();
            let err = must_err(
                ingest_seed_pack(
                    bad_wire.as_slice(),
                    endpoint.mode.namespace(),
                    &mut clean_sink,
                    &alloc,
                ),
                "tampered seed pack MUST fail BLAKE3 verification",
            );
            assert!(matches!(
                err,
                RemoteCasClientError::Cas(RemoteCasError::RecordDigestMismatch { .. })
            ));
            assert_eq!(clean_sink.len(), 0);
        });
        counting.assert_empty();
    }
}
