//! Zero-tarball streaming Remote CAS client driver for `blaze` (`--remote-cache <URL>` /
//! `BLAZE_REMOTE_CACHE`).
//!
//! Drives [`blaze_fetch::remote_cas`] over a clean sans-IO [`RemoteCasTransport`] +
//! [`LocalCasRecordSink`] boundary (Rule 14) with zero `core::fmt`, zero `as` casts, zero
//! `stored_alloc_adts`, and zero `unsafe`:
//!
//! - **Parallel boot prefetch (Rule 100):** launches the `BLZRIB01` Ribbon filter fetch
//!   concurrently with local workspace scanning (`locate` / `Units`) with zero phase barrier.
//! - Single-flight `BLZBAT01` pulls batch both namespaces and verify records before insertion.
//! - `BLZIBL01` reconciliation hydrates an explicitly supplied catalog delta.
//! - Keyless GitHub Actions OIDC authenticates organization delta pushes.

use core::alloc::Allocator;
use core::cell::RefCell;
#[cfg(feature = "fetch")]
use core::time::Duration;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, Namespace as CasNamespace};
use blaze_core::Driver;
use blaze_fetch::delta_sync::{
    CrossWorktreeSync, DeltaSyncError, DeltaSyncLimits, ReconcileStep, RecordTrust, WorktreeSyncHit,
    WorktreeSyncKind,
};
use blaze_fetch::remote_cas::{
    BatchItemStatus, BatchPushItem, BatchRespItem, DEFAULT_FLUSH_WINDOW_MS,
    DEFAULT_MAX_RECORD_BYTES, FixedOrgId, DeltaKeyResolution, RECONCILE_PATH_SUFFIX, RIBBON_PATH_SUFFIX,
    MAX_AUTH_HEADER_BYTES, MAX_BATCH_KEYS, MAX_BATCH_PAYLOAD_BYTES, MAX_OIDC_JWT_BYTES,
    MAX_URL_BYTES, ProducedRecord, PushAuth, PushBatchAck,
    PushEnqueueOutcome, RecordNamespace, RemoteCasAction, RemoteCasError, RemoteCasStats,
    RemoteCasSync, RemoteCasSyncConfig, VerifiedRemoteRecord, decode_pull_batch_resp,
    decode_push_batch_resp, encode_pull_batch_req, encode_pull_batch_resp, encode_push_batch_req,
    format_oidc_authorization_header, verify_fetched_record,
};
use blaze_keyed::kind::ReservedTag;
use blaze_own::fixed::FixedString;
use blaze_own::cap::Vec;
use blaze_own::{Brand, BrandedAlloc, DropWith, Erased, FixedVec, LinearGuard, UnmanagedVec, with_brand};

use crate::guarded::guard;
use blaze_text::{Put, Show, Writes};

use crate::CliError;
use crate::store::plain_place::StoreAlloc;

/// Default GitHub Actions OIDC JWT audience expected by `pkg.ix.dev`.
pub const DEFAULT_OIDC_AUDIENCE: &str = "https://pkg.ix.dev";

/// Environment variable configuring the streaming Remote CAS URL when `--remote-cache` is omitted.
pub(crate) const BLAZE_REMOTE_CACHE_VAR: &str = "BLAZE_REMOTE_CACHE";

/// Directory containing the peer worktree's published CAS seed pack.
pub(crate) const BLAZE_PEER_WORKTREE_STORE_VAR: &str = "BLAZE_PEER_WORKTREE_STORE";

/// Environment variable naming a checkout-overlapped `BLZBAT01` branch seed pack to ingest at boot.
pub(crate) const BLAZE_BRANCH_SEED_PACK_VAR: &str = "BLAZE_BRANCH_SEED_PACK";

/// Environment variable enabling canonical `BLZBAT01` branch seed emission on green checks (`1`/`true`).
pub(crate) const BLAZE_EMIT_BRANCH_SEED_VAR: &str = "BLAZE_EMIT_BRANCH_SEED";

/// Relative path under `~/.blaze` where canonical `BATCH_KIND_PULL_RESP` branch seeds are written.
pub(crate) const BRANCH_SEED_REL_PATH: &str = "store/branch-seed.blzbat01";

/// GitHub Actions keyless OIDC token request URL environment variable.
pub(crate) const ACTIONS_ID_TOKEN_REQUEST_URL_VAR: &str = "ACTIONS_ID_TOKEN_REQUEST_URL";

/// GitHub Actions keyless OIDC bearer token environment variable.
pub(crate) const ACTIONS_ID_TOKEN_REQUEST_TOKEN_VAR: &str = "ACTIONS_ID_TOKEN_REQUEST_TOKEN";

/// Optional GitHub Actions repo slug (`owner/repo`) for direct `BootSeedPrefetch`.
const GITHUB_REPOSITORY_VAR: &str = "GITHUB_REPOSITORY";

/// Optional explicit branch override for `BootSeedPrefetch`.
const BLAZE_REMOTE_CACHE_SEED_BRANCH_VAR: &str = "BLAZE_REMOTE_CACHE_SEED_BRANCH";

/// GitHub Actions pull-request base ref fallback for `BootSeedPrefetch`.
const GITHUB_BASE_REF_VAR: &str = "GITHUB_BASE_REF";

/// GitHub Actions current branch ref fallback for `BootSeedPrefetch`.
const GITHUB_REF_NAME_VAR: &str = "GITHUB_REF_NAME";

/// Path prefix for checkout-overlapped branch working-set seed packs (`BLZBAT01`).
pub(crate) const BRANCH_SEED_PATH_PREFIX: &str = "/v1/cas/seed/";

/// Maximum wire size accepted by the Ribbon decoder.
const MAX_RIBBON_WIRE_BYTES: u64 = 32 * 1024 * 1024 + 24 + 32;

const PULL_WINDOW: usize = 4;
const MAX_PULL_WIRE_BYTES: usize = MAX_BATCH_PAYLOAD_BYTES + MAX_BATCH_KEYS * 40 + 48;

/// Upper bound on a branch working-set `BLZBAT01` seed pack response (matches `MAX_BATCH_PAYLOAD_BYTES`).
const MAX_SEED_PACK_WIRE_BYTES: u64 = 64 * 1024 * 1024;

/// Bounded per-session key tracking capacity for delta push and branch seed emission (Rule 18).
const MAX_TRACKED_SESSION_KEYS: usize = 4096;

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

        let (_, address) = trimmed.split_once("://").ok_or(RemoteCasClientError::InvalidCacheUrl)?;
        let (authority, path) = address.split_once('/').unwrap_or((address, ""));
        if authority.is_empty()
            || !authority.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b':' | b'[' | b']'))
            || path.contains(['?', '#', '\\'])
        {
            return Err(RemoteCasClientError::InvalidCacheUrl);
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

    /// Extracts the scheme+authority origin (`https://host[:port]`) of `self.base_url`.
    pub(crate) fn origin_str(&self) -> &str {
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
        base.get(..origin_end).unwrap_or(base)
    }

    pub(crate) fn same_namespace_origin(&self, other: &Self) -> bool {
        self.mode == other.mode && self.origin_str().eq_ignore_ascii_case(other.origin_str())
    }

    pub(crate) fn ribbon_url(&self) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        self.cas_url(RIBBON_PATH_SUFFIX)
    }

    pub(crate) fn reconcile_url(&self) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        self.cas_url(RECONCILE_PATH_SUFFIX)
    }

    pub(crate) fn batch_url(&self) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        self.cas_url("/v1/cas/batch")
    }

    fn cas_url(&self, suffix: &str) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        let mut out = FixedString::<MAX_URL_BYTES>::new();
        out.str(self.origin_str());
        if let CasMode::OrgPrivate { org_id } = self.mode {
            out.str("/orgs/").str(org_id.as_str());
        }
        out.str(suffix);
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
        let origin = self.origin_str();
        let mut out = FixedString::<MAX_URL_BYTES>::new();
        let _ = out.str(origin).str(path);
        if out.is_refused() {
            return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
        }
        Ok(out)
    }

    fn batch_auth<'a>(
        &self, namespace: RecordNamespace, url: &str, auth: Option<&'a str>,
    ) -> Result<Option<&'a str>, RemoteCasClientError> {
        if namespace == RecordNamespace::PublicOss {
            return Ok(None);
        }
        const PREFIX: &str = "Authorization: Bearer ";
        if self.mode.namespace() != namespace || !url.starts_with("https://")
            || !auth.is_some_and(|header| header.strip_prefix(PREFIX).is_some_and(|jwt| !jwt.is_empty()))
        {
            return Err(RemoteCasClientError::UnauthenticatedBatch);
        }
        Ok(auth)
    }

    /// Formats the checkout-overlapped branch working-set seed URL (validating every path segment):
    /// - [`CasMode::OrgPrivate`]: `<origin>/orgs/<org_id>/v1/cas/seed/<repo>/<branch>` (`Route::OrgSeedGet`/`OrgSeedPut`).
    /// - [`CasMode::PublicOss`]: `<origin>/v1/cas/seed/<owner>/<repo>/<branch>`.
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
        let origin = self.origin_str();
        let mut out = FixedString::<MAX_URL_BYTES>::new();
        match self.mode {
            CasMode::OrgPrivate { org_id } => {
                let _ = out
                    .str(origin)
                    .str("/orgs/")
                    .str(org_id.as_str())
                    .str(BRANCH_SEED_PATH_PREFIX)
                    .str(repo)
                    .str("/")
                    .str(branch);
            }
            CasMode::PublicOss => {
                let _ = out
                    .str(origin)
                    .str(BRANCH_SEED_PATH_PREFIX)
                    .str(owner)
                    .str("/")
                    .str(repo)
                    .str("/")
                    .str(branch);
            }
        }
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
    UnexpectedBatchResponse,
    UnauthenticatedBatch,
    ReconciliationUnavailable,
    PeerRecordRejected { count: u32, why: DeltaSyncError },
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
            RemoteCasClientError::UnexpectedBatchResponse => {
                out.str("remote CAS batch response keys do not match the request in order");
            }
            RemoteCasClientError::UnauthenticatedBatch => {
                out.str("private CAS batch requires the expected HTTPS organization endpoint and authorization");
            }
            RemoteCasClientError::ReconciliationUnavailable => {
                out.str("remote CAS reconciliation requires an explicit complete local key list and IBLT transport");
            }
            RemoteCasClientError::PeerRecordRejected { count, ref why } => {
                out.str("peer worktree CAS records rejected (").int(count).str("): ").show(why);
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

/// Formats the GitHub Actions OIDC request URL with canonical RFC 3986 percent-encoded `audience`
/// query parameter (selecting `?` vs `&` based on `base_request_url`).
pub(crate) fn format_oidc_request_url(
    base_request_url: &str,
    audience: &str,
) -> Result<FixedString<512>, RemoteCasClientError> {
    const HEX_UPPER: [u8; 16] = *b"0123456789ABCDEF";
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
            let hi = usize::from(b >> 4);
            let lo = usize::from(b & 0x0f);
            if out.try_push('%').is_err()
                || out.try_push(char::from(HEX_UPPER[hi])).is_err()
                || out.try_push(char::from(HEX_UPPER[lo])).is_err()
            {
                return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
            }
        }
    }
    if out.is_refused() {
        return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
    }
    Ok(out)
}

/// Exchanges GitHub Actions keyless OIDC credentials over `transport` for a short-lived audience
/// JWT, defaulting to [`DEFAULT_OIDC_AUDIENCE`] (`https://pkg.ix.dev`) when `audience` is omitted
/// or blank.
pub(crate) fn acquire_github_oidc_jwt_over<'id, T: RemoteCasTransport, A: Allocator>(
    transport: &mut T,
    creds: OidcEnvCredentials<'_>,
    audience: Option<&str>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<FixedString<MAX_OIDC_JWT_BYTES>, RemoteCasClientError> {
    let effective_audience = match audience {
        Some(aud) if !aud.trim().is_empty() => aud.trim(),
        _ => DEFAULT_OIDC_AUDIENCE,
    };
    let req_url = format_oidc_request_url(creds.request_url, effective_audience)?;
    let mut bearer = FixedString::<MAX_AUTH_HEADER_BYTES>::new();
    let _ = bearer.str("bearer ").str(creds.request_token);
    if bearer.is_refused() {
        return Err(RemoteCasClientError::OidcTokenMalformed);
    }
    let mut body = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let found = transport.get_bytes(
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

    fn post_pull_window<'id, A: Allocator>(
        &mut self,
        requests: &[PullBatchRequest],
        alloc: &BrandedAlloc<'id, A>,
        mut receive: impl FnMut(&PullBatchRequest, &[u8]) -> Result<(), RemoteCasClientError>,
    ) -> Result<(), RemoteCasClientError> {
        for request in requests {
            let wire = request.encode(alloc)?;
            let wire = LinearGuard::new(wire, |v| v.free(alloc));
            let mut answer = LinearGuard::new(UnmanagedVec::new(), |v| v.free(alloc));
            self.post_batch(
                request.url.as_str(), request.auth(), wire.as_slice(),
                u64::try_from(MAX_PULL_WIRE_BYTES).unwrap_or(u64::MAX), &mut answer, alloc,
            )?;
            receive(request, answer.as_slice())?;
        }
        Ok(())
    }
}

pub(crate) struct PullBatchRequest {
    url: FixedString<MAX_URL_BYTES>,
    auth_header: Option<FixedString<MAX_AUTH_HEADER_BYTES>>,
    namespace: RecordNamespace,
    trust: RecordTrust,
    keys: FixedVec<[u8; 32], MAX_BATCH_KEYS>,
}

impl PullBatchRequest {
    fn auth(&self) -> Option<&str> {
        self.auth_header.as_ref().map(FixedString::as_str)
    }

    fn encode<'id, A: Allocator>(
        &self, alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, u8>, RemoteCasClientError> {
        encode_pull_batch_req(self.keys.as_slice(), alloc).map_err(RemoteCasClientError::Cas)
    }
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
            let mut config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls,
                user_agent: REMOTE_CAS_USER_AGENT,
                timeout: REMOTE_CAS_TIMEOUT,
                alloc: self.shared,
            });
            config.redirects = 0;
            let handle = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 4)
                .map_err(|_| RemoteCasClientError::TransportFailed)?;
            self.handle = Some(handle);
        }
        self.handle.as_ref().ok_or(RemoteCasClientError::TransportFailed)
    }

    /// Exchanges GitHub Actions keyless OIDC environment credentials for a short-lived audience
    /// JWT, defaulting to [`DEFAULT_OIDC_AUDIENCE`] (`https://pkg.ix.dev`).
    pub(crate) fn acquire_github_oidc_jwt<'id, A: Allocator>(
        &mut self,
        creds: OidcEnvCredentials<'_>,
        audience: Option<&str>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<FixedString<MAX_OIDC_JWT_BYTES>, RemoteCasClientError> {
        acquire_github_oidc_jwt_over(self, creds, audience, alloc)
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
            let https_only = auth_header.is_some() || url.starts_with("https://");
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
            let (tx, rx) = blaze_core::chan::unbounded();
            self.submit_post(url, auth_header, req_body, max_resp_bytes, 0, &tx)?;
            drop(tx);
            let (_, body) = receive_post(&rx)?;
            out_buf.try_extend_from_slice(alloc, body.as_slice())
                .map_err(|_| RemoteCasClientError::AllocFailure)
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (url, auth_header, req_body, max_resp_bytes, out_buf, alloc);
            Err(RemoteCasClientError::TransportUnavailable)
        }
    }

    fn post_pull_window<'id, A: Allocator>(
        &mut self,
        requests: &[PullBatchRequest],
        alloc: &BrandedAlloc<'id, A>,
        mut receive: impl FnMut(&PullBatchRequest, &[u8]) -> Result<(), RemoteCasClientError>,
    ) -> Result<(), RemoteCasClientError> {
        #[cfg(feature = "fetch")]
        {
            let (tx, rx) = blaze_core::chan::unbounded();
            for (index, request) in requests.iter().enumerate() {
                let wire = LinearGuard::new(request.encode(alloc)?, |v| v.free(alloc));
                let key = u64::try_from(index).map_err(|_| RemoteCasClientError::TransportFailed)?;
                self.submit_post(
                    request.url.as_str(), request.auth(), wire.as_slice(),
                    u64::try_from(MAX_PULL_WIRE_BYTES).unwrap_or(u64::MAX), key, &tx,
                )?;
            }
            drop(tx);
            for _ in requests {
                let (key, body) = receive_post(&rx)?;
                let request = usize::try_from(key).ok().and_then(|index| requests.get(index))
                    .ok_or(RemoteCasClientError::UnexpectedBatchResponse)?;
                receive(request, body.as_slice())?;
            }
            Ok(())
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (requests, alloc, &mut receive);
            Err(RemoteCasClientError::TransportUnavailable)
        }
    }
}

#[cfg(feature = "fetch")]
impl HttpRemoteCasTransport {
    fn submit_post(
        &mut self,
        url: &str,
        auth_header: Option<&str>,
        body: &[u8],
        max_resp_bytes: u64,
        key: u64,
        tx: &blaze_core::chan::Sender<(u64, blaze_http::driver::Fetched<'static>)>,
    ) -> Result<(), RemoteCasClientError> {
        let shared = self.shared;
        let handle = self.ensure_handle()?;
        let mut headers = blaze_own::Vec::with_capacity_in(2, shared);
        headers.push((
            blaze_own::String::from_str_in("Content-Type", shared),
            blaze_own::String::from_str_in("application/octet-stream", shared),
        ));
        if let Some(auth) = auth_header {
            headers.push((
                blaze_own::String::from_str_in("Authorization", shared),
                blaze_own::String::from_str_in(bearer_value_of(auth), shared),
            ));
        }
        let request = blaze_http::Request {
            method: blaze_http::Method::Post,
            url: blaze_own::String::from_str_in(url, shared),
            range: None,
            headers,
            body: blaze_own::Vec::from_slice_in(body, shared),
            gzip: false,
            most: max_resp_bytes,
            https_only: auth_header.is_some() || url.starts_with("https://"),
        };
        handle.fetch(request, REMOTE_CAS_TIMEOUT, key, tx);
        Ok(())
    }
}

#[cfg(feature = "fetch")]
fn receive_post(
    rx: &blaze_core::chan::Receiver<(u64, blaze_http::driver::Fetched<'static>)>,
) -> Result<(u64, blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>), RemoteCasClientError> {
    use blaze_http::driver::Fetched;

    let wait = REMOTE_CAS_TIMEOUT.saturating_add(REMOTE_CAS_WAIT_SLACK);
    match blaze_http::mailbox::answer("remote CAS POST answer", rx, wait) {
        Ok(Some((key, Fetched::Answered { status: 200, body, .. }))) => Ok((key, body)),
        Ok(Some((_, Fetched::Answered { status, .. }))) => Err(RemoteCasClientError::HttpStatus { status }),
        Ok(Some((_, Fetched::TimedOut))) | Err(_) => Err(RemoteCasClientError::TransportTimedOut),
        Ok(Some((_, Fetched::Failed(_)))) | Ok(None) => Err(RemoteCasClientError::TransportFailed),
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

/// A peer catalog and its record payloads, independent of filesystem access.
trait PeerLocalCasSource {
    fn peer_keys<'id, A: Allocator>(
        &self,
        out: &mut UnmanagedVec<'id, [u8; 32]>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasClientError>;

    fn shared_backing_keys(&self) -> &[[u8; 32]];

    fn read_peer_record<'id, A: Allocator>(
        &self,
        key: &[u8; 32],
        out: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError>;
}

#[derive(Default)]
struct CrossWorktreeSyncSummary {
    reconciled_deltas: u32,
    direct_cas_hits: u32,
    hardlinked_records: u32,
    verified_records: u32,
    rejected_untrusted: u32,
}

#[expect(clippy::too_many_arguments, reason = "explicit peer reconciliation inputs and capabilities")]
fn sync_from_peer_worktree_store<'id, A: Allocator>(
    source: &impl PeerLocalCasSource,
    local_keys: &[[u8; 32]],
    namespace: RecordNamespace,
    trust: RecordTrust,
    sink: &mut impl LocalCasRecordSink,
    seed: u32,
    limits: DeltaSyncLimits,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CrossWorktreeSyncSummary, RemoteCasClientError> {
    let mut peer_keys = LinearGuard::new(UnmanagedVec::new(), |v| v.free(alloc));
    source.peer_keys(&mut peer_keys, alloc)?;
    let erased = Erased::new(alloc.alloc());
    let plan = with alloc = erased.handle() {
        LinearGuard::new(
            CrossWorktreeSync::reconcile_worktree_stores(
                local_keys, peer_keys.as_slice(), source.shared_backing_keys(), seed, limits,
            )
            .map_err(|why| RemoteCasClientError::Cas(why.into()))?,
            move |plan| plan.drop_with(alloc),
        )
    };
    let hits: &[WorktreeSyncHit] = plan.hits();
    let mut summary = CrossWorktreeSyncSummary::default();
    let mut payload = LinearGuard::new(UnmanagedVec::new(), |v| v.free(alloc));
    for hit in hits {
        summary.reconciled_deltas += 1;
        match hit.kind {
            WorktreeSyncKind::DirectCasHit => summary.direct_cas_hits += 1,
            WorktreeSyncKind::HardlinkOrReflink => {
                if sink.contains(&hit.key)? {
                    continue;
                }
                payload.truncate(0);
                if !source.read_peer_record(&hit.key, &mut payload, alloc)? {
                    return Err(RemoteCasClientError::MissingBatchRecord);
                }
                let checked = hit.verify_for_link(namespace, payload.as_slice(), trust, &[], false, limits)
                    .map_err(|why| {
                        summary.rejected_untrusted += 1;
                        RemoteCasClientError::PeerRecordRejected {
                            count: summary.rejected_untrusted,
                            why,
                        }
                    })?;
                let verified = verify_fetched_record(
                    checked.key(), checked.namespace(), limits.max_record_bytes, checked.payload(), false,
                )
                .map_err(RemoteCasClientError::Cas)?;
                sink.put_verified_record(&verified)?;
                summary.hardlinked_records += 1;
                summary.verified_records += 1;
            }
        }
    }
    Ok(summary)
}

struct SeedPackPeerSource<'a> {
    items: &'a [BatchRespItem<'a>],
    shared_keys: &'a [[u8; 32]],
}

fn sync_peer_seed_pack<'id, A: Allocator>(
    wire: &[u8],
    namespace: RecordNamespace,
    local_keys: &[[u8; 32]],
    sink: &mut impl LocalCasRecordSink,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CrossWorktreeSyncSummary, RemoteCasClientError> {
    let decoded = LinearGuard::new(
        decode_pull_batch_resp(wire, MAX_BATCH_PAYLOAD_BYTES, alloc)
            .map_err(RemoteCasClientError::Cas)?,
        |d| d.free(alloc),
    );
    let mut shared_keys = FixedVec::<[u8; 32], MAX_BATCH_KEYS>::new();
    for item in decoded.items() {
        if item.status == BatchItemStatus::Found && sink.contains(&item.key)? {
            shared_keys.try_push(item.key).map_err(|_| RemoteCasClientError::AllocFailure)?;
        }
    }
    let source = SeedPackPeerSource { items: decoded.items(), shared_keys: shared_keys.as_slice() };
    // The pack's signature flag is wire data. A local file cannot attest to public trust.
    sync_from_peer_worktree_store(
        &source, local_keys, namespace, RecordTrust::Unsigned, sink, 0,
        DeltaSyncLimits::SHIPPED, alloc,
    )
}

impl PeerLocalCasSource for SeedPackPeerSource<'_> {
    fn peer_keys<'id, A: Allocator>(
        &self,
        out: &mut UnmanagedVec<'id, [u8; 32]>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasClientError> {
        for item in self.items {
            if item.status == BatchItemStatus::Found && !out.as_slice().contains(&item.key) {
                out.try_extend_from_slice(alloc, core::slice::from_ref(&item.key))
                    .map_err(|_| RemoteCasClientError::AllocFailure)?;
            }
        }
        Ok(())
    }

    fn shared_backing_keys(&self) -> &[[u8; 32]] {
        self.shared_keys
    }

    fn read_peer_record<'id, A: Allocator>(
        &self,
        key: &[u8; 32],
        out: &mut UnmanagedVec<'id, u8>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError> {
        let Some(item) = self.items.iter().find(|item| {
            &item.key == key && item.status == BatchItemStatus::Found
        }) else {
            return Ok(false);
        };
        out.try_extend_from_slice(alloc, item.payload)
            .map_err(|_| RemoteCasClientError::AllocFailure)?;
        Ok(true)
    }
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

/// Selects the `Authorization` header sent on a `BLZRIB01` Ribbon filter GET:
/// - [`CasMode::OrgPrivate`]: forwards the verified OIDC `Authorization: Bearer <jwt>` header.
/// - [`CasMode::PublicOss`]: always `None` (keeps read-only R2 CDN responses edge-cacheable).
#[inline]
pub(crate) const fn ribbon_request_auth<'a>(
    endpoint: &RemoteCasEndpoint,
    auth_header: Option<&'a str>,
) -> Option<&'a str> {
    match endpoint.mode {
        CasMode::OrgPrivate { .. } => auth_header,
        CasMode::PublicOss => None,
    }
}

/// Non-blocking parallel boot handle that overlaps fetching the `BLZRIB01` Ribbon filter
/// with local workspace scanning (`locate` / `Units`) (Rule 100: zero phase barrier!).
pub(crate) struct BootRibbonPrefetch {
    pub(crate) endpoint: RemoteCasEndpoint,
    #[cfg(feature = "fetch")]
    rx: Option<blaze_core::chan::Receiver<(u64, blaze_http::driver::Fetched<'static>)>>,
    #[cfg(feature = "fetch")]
    _handle: Option<blaze_http::driver::Handle>,
}

impl BootRibbonPrefetch {
    /// Launches the `BLZRIB01` Ribbon filter GET immediately without waiting for local
    /// workspace discovery to finish.
    ///
    /// When `endpoint.mode` is [`CasMode::OrgPrivate`], forwards `auth_header` (`Authorization:
    /// Bearer <oidc-jwt>`) so authenticated org endpoints do not return `401 Unauthorized`.
    pub(crate) fn start(
        endpoint: RemoteCasEndpoint,
        auth_header: Option<&str>,
        offline: bool,
        heap: &'static blaze_own::Heap,
    ) -> Result<BootRibbonPrefetch, RemoteCasClientError> {
        let ribbon_url = endpoint.ribbon_url()?;
        let effective_auth = ribbon_request_auth(&endpoint, auth_header);
        if offline {
            return Ok(BootRibbonPrefetch {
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
                return Ok(BootRibbonPrefetch { endpoint, rx: None, _handle: None });
            };
            let mut config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls,
                user_agent: REMOTE_CAS_USER_AGENT,
                timeout: REMOTE_CAS_TIMEOUT,
                alloc: shared,
            });
            if effective_auth.is_some() {
                config.redirects = 0;
            }
            let Ok(handle) = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 2)
            else {
                return Ok(BootRibbonPrefetch { endpoint, rx: None, _handle: None });
            };
            let mut req_headers = blaze_own::Vec::new_in(shared);
            if let Some(auth) = effective_auth {
                let val = bearer_value_of(auth);
                req_headers.push((
                    blaze_own::String::from_str_in("Authorization", shared),
                    blaze_own::String::from_str_in(val, shared),
                ));
            }
            let https_only = effective_auth.is_some() || ribbon_url.as_str().starts_with("https://");
            let request = Request {
                method: Method::Get,
                url: blaze_own::String::from_str_in(ribbon_url.as_str(), shared),
                range: None,
                headers: req_headers,
                body: blaze_own::Vec::new_in(shared),
                gzip: false,
                most: MAX_RIBBON_WIRE_BYTES,
                https_only,
            };
            let (tx, rx) = blaze_core::chan::unbounded::<(u64, Fetched<'static>)>();
            handle.fetch(request, REMOTE_CAS_TIMEOUT, 1, &tx);
            drop(tx);
            Ok(BootRibbonPrefetch { endpoint, rx: Some(rx), _handle: Some(handle) })
        }
        #[cfg(not(feature = "fetch"))]
        {
            let _ = (ribbon_url, effective_auth, heap);
            Ok(BootRibbonPrefetch { endpoint })
        }
    }

    /// Joins the in-flight boot Ribbon filter prefetch and copies the verified bytes into `out_buf`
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
            match blaze_http::mailbox::answer("remote CAS boot BLZRIB01 prefetch", &rx, wait) {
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
            let mut config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls,
                user_agent: REMOTE_CAS_USER_AGENT,
                timeout: REMOTE_CAS_TIMEOUT,
                alloc: shared,
            });
            if auth_header.is_some() {
                config.redirects = 0;
            }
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
            let https_only = auth_header.is_some() || seed_url.as_str().starts_with("https://");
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
pub(crate) struct RemoteCasClient {
    endpoint: RemoteCasEndpoint,
    sync: RemoteCasSync,
}

impl RemoteCasClient {
    /// Initializes [`RemoteCasSync`] for `endpoint`, immediately queueing the boot `BLZRIB01`
    /// prefetch action.
    pub(crate) fn start<'id, A: Allocator>(
        endpoint: RemoteCasEndpoint,
        prefetch_pgo: bool,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<RemoteCasClient, RemoteCasClientError> {
        let cfg = endpoint.sync_config(prefetch_pgo)?;
        let erased = Erased::new(alloc.alloc());
        let sync = with alloc = erased.handle() {
            RemoteCasSync::start(cfg).map_err(RemoteCasClientError::Cas)?
        };
        Ok(RemoteCasClient { endpoint, sync })
    }

    #[inline]
    pub(crate) const fn endpoint(&self) -> RemoteCasEndpoint {
        self.endpoint
    }

    #[inline]
    pub(crate) fn stats(&self) -> RemoteCasStats {
        self.sync.stats()
    }

    #[inline]
    pub(crate) fn sync(&self) -> &RemoteCasSync {
        &self.sync
    }

    /// Executes the initial `PrefetchBootIndex` action over `transport`, verifying the `BLZRIB01`
    /// Ribbon filter once (Rule 74) and promoting any already-queued keys.
    pub(crate) fn prefetch_boot_ribbon<'id, T: RemoteCasTransport, A: Allocator>(
        &mut self,
        transport: &mut T,
        auth_header: Option<&str>,
        _now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError> {
        let erased = Erased::new(alloc.alloc());
        let actions = with alloc = erased.handle() {
            guard(self.sync.drain_actions().map_err(RemoteCasClientError::Cas)?, erased.handle())
        };
        let mut fetched_any = false;
        for action in actions.0.as_slice() {
            if matches!(action, RemoteCasAction::PostIbltReconcile { .. }) {
                return Err(RemoteCasClientError::ReconciliationUnavailable);
            }
            if let RemoteCasAction::PrefetchBootIndex { ribbon_url, requires_oidc, .. } = action {
                let resolved_url = self.endpoint.resolve_action_url(ribbon_url.as_str())?;
                let auth = if *requires_oidc { auth_header } else { None };
                let mut raw = LinearGuard::new(
                    UnmanagedVec::new(),
                    move |v: UnmanagedVec<'id, u8>| v.free(alloc),
                );
                let found = transport.get_bytes(
                    resolved_url.as_str(),
                    auth,
                    MAX_RIBBON_WIRE_BYTES,
                    &mut raw,
                    alloc,
                )?;
                if found {
                    with alloc = erased.handle() {
                        self.sync.on_boot_ribbon_received(raw.as_slice())
                            .map_err(RemoteCasClientError::Cas)?;
                    }
                    fetched_any = true;
                } else {
                    with alloc = erased.handle() {
                        self.sync.on_boot_ribbon_absent().map_err(RemoteCasClientError::Cas)?;
                    }
                }
            }
        }
        Ok(fetched_any)
    }

    /// Feeds already-fetched `BLZRIB01` bytes from a parallel [`BootRibbonPrefetch`] handle.
    pub(crate) fn on_boot_ribbon_bytes<'id, A: Allocator>(
        &mut self,
        raw_ribbon_bytes: Option<&[u8]>,
        _now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasClientError> {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            let actions = guard(self.sync.drain_actions().map_err(RemoteCasClientError::Cas)?, erased.handle());
            if actions.0.as_slice().iter().any(|action| matches!(action, RemoteCasAction::PostIbltReconcile { .. })) {
                return Err(RemoteCasClientError::ReconciliationUnavailable);
            }
            match raw_ribbon_bytes {
                Some(bytes) => self.sync.on_boot_ribbon_received(bytes)
                    .map_err(RemoteCasClientError::Cas),
                None => self.sync.on_boot_ribbon_absent().map_err(RemoteCasClientError::Cas),
            }
        }
    }

    /// Non-blocking key lookup against `sink` + remote Ribbon filter:
    /// - Local hit -> [`DeltaKeyResolution::LocalHit`] (`0 ms` network).
    /// - Guaranteed Ribbon filter miss -> [`DeltaKeyResolution::CompileLocallyNow`] (`0 ms` network wait!).
    /// - Ribbon filter hit -> [`DeltaKeyResolution::QueuedRemoteFetch`].
    pub(crate) fn request_key<'id, S: LocalCasRecordSink, A: Allocator>(
        &mut self,
        key: [u8; 32],
        ns: RecordNamespace,
        sink: &S,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<DeltaKeyResolution, RemoteCasClientError> {
        let is_local = sink.contains(&key)?;
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.sync.on_key_needed(key, ns, is_local, now_ms)
                .map_err(RemoteCasClientError::Cas)
        }
    }

    /// Reconciles a complete local catalog, then hydrates the recovered server-only keys.
    #[expect(clippy::too_many_arguments, reason = "explicit catalog and transport inputs")]
    pub(crate) fn reconcile_catalog_1rtt<'id, T: RemoteCasTransport, S: LocalCasRecordSink, A: Allocator>(
        &mut self,
        transport: &mut T,
        sink: &mut S,
        auth_header: Option<&str>,
        local_keys: &[[u8; 32]],
        seed: u32,
        initial_symbols: u32,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PullRoundSummary, RemoteCasClientError> {
        let limits = DeltaSyncLimits::SHIPPED;
        let url = self.endpoint.reconcile_url()?;
        let namespace = self.endpoint.mode.namespace();
        let auth = self.endpoint.batch_auth(namespace, url.as_str(), auth_header)?;
        let erased = Erased::new(alloc.alloc());
        let mut frame_id = with alloc = erased.handle() {
            self.sync.begin_iblt_reconcile(local_keys, seed, initial_symbols)
                .map_err(RemoteCasClientError::Cas)?
        };
        for _ in 0..limits.max_reconcile_rounds {
            if !self.sync.take_reconcile_action(frame_id) {
                return Err(RemoteCasClientError::ReconciliationUnavailable);
            }
            let mut answer = LinearGuard::new(UnmanagedVec::new(), |v| v.free(alloc));
            let request = self.sync.reconcile_req_bytes(frame_id)
                .ok_or(RemoteCasClientError::ReconciliationUnavailable)?;
            transport.post_batch(
                url.as_str(), auth, request,
                u64::try_from(limits.max_frame_bytes).unwrap_or(u64::MAX), &mut answer, alloc,
            )?;
            let step = with alloc = erased.handle() {
                self.sync.on_iblt_reconcile_response(answer.as_slice(), local_keys, namespace, now_ms)
                    .map_err(RemoteCasClientError::Cas)?
            };
            match step {
                ReconcileStep::Complete { .. } => {
                    return self.flush_and_pull(
                        transport, sink, auth, now_ms.saturating_add(DEFAULT_FLUSH_WINDOW_MS), alloc,
                    );
                }
                ReconcileStep::NeedMore { frame_id: next, .. } => frame_id = next,
            }
        }
        Err(RemoteCasClientError::Cas(RemoteCasError::from(
            blaze_fetch::delta_sync::DeltaSyncError::ReconcileBudgetExceeded,
        )))
    }

    /// Sends bounded windows of single-flight BLZBAT01 pulls before collecting their responses.
    pub(crate) fn flush_and_pull<'id, T: RemoteCasTransport, S: LocalCasRecordSink, A: Allocator>(
        &mut self,
        transport: &mut T,
        sink: &mut S,
        auth_header: Option<&str>,
        flush_now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PullRoundSummary, RemoteCasClientError> {
        let erased = Erased::new(alloc.alloc());
        let actions = with alloc = erased.handle() {
            self.sync.on_tick(flush_now_ms).map_err(RemoteCasClientError::Cas)?;
            self.sync.drain_compile_now().drop_with(alloc);
            guard(self.sync.drain_actions().map_err(RemoteCasClientError::Cas)?, alloc)
        };
        let mut summary = PullRoundSummary {
            private_batch_requests: 0,
            private_batch_hits: 0,
            remote_misses: 0,
            pulled_bytes: 0,
        };
        let mut window = FixedVec::<PullBatchRequest, PULL_WINDOW>::new();
        for action in actions.0.as_slice() {
            let RemoteCasAction::FetchBatch {
                batch_id, namespace, endpoint_url, requires_oidc, ..
            } = *action else {
                if matches!(action, RemoteCasAction::PostIbltReconcile { .. }) {
                    return Err(RemoteCasClientError::ReconciliationUnavailable);
                }
                continue;
            };
            let url = self.endpoint.resolve_action_url(endpoint_url.as_str())?;
            if self.endpoint.mode.namespace() == namespace && url != self.endpoint.batch_url()? {
                return Err(RemoteCasClientError::InvalidCacheUrl);
            }
            let auth = self.endpoint.batch_auth(namespace, url.as_str(), auth_header)?;
            if requires_oidc != auth.is_some() {
                return Err(RemoteCasClientError::UnauthenticatedBatch);
            }
            let auth_header = if let Some(auth) = auth {
                let mut header = FixedString::new();
                header.try_push_str(auth).map_err(|_| RemoteCasClientError::UnauthenticatedBatch)?;
                Some(header)
            } else {
                None
            };
            let trust = match namespace {
                RecordNamespace::OrgPrivate { org_id } => RecordTrust::OrgAuthenticatedBatch { org_id },
                // The wire signature flag is not an Ed25519 statement.
                RecordNamespace::PublicOss => RecordTrust::Unsigned,
            };
            let keys = self.sync.pull_batch_keys(batch_id).ok_or(RemoteCasClientError::MissingBatchRecord)?;
            let mut requested = FixedVec::new();
            for &key in keys {
                requested.try_push(key).map_err(|_| RemoteCasClientError::UnexpectedBatchResponse)?;
            }
            window.try_push(PullBatchRequest { url, auth_header, namespace, trust, keys: requested })
                .map_err(|_| RemoteCasClientError::UnexpectedBatchResponse)?;
            if window.len() == PULL_WINDOW {
                transport.post_pull_window(window.as_slice(), alloc, |request, wire| {
                    self.receive_pull(request, wire, sink, &mut summary, alloc)
                })?;
                window = FixedVec::new();
            }
        }
        if !window.as_slice().is_empty() {
            transport.post_pull_window(window.as_slice(), alloc, |request, wire| {
                self.receive_pull(request, wire, sink, &mut summary, alloc)
            })?;
        }
        Ok(summary)
    }

    fn receive_pull<'id, S: LocalCasRecordSink, A: Allocator>(
        &mut self,
        request: &PullBatchRequest,
        wire: &[u8],
        sink: &mut S,
        summary: &mut PullRoundSummary,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasClientError> {
        self.sync.record_batch_rtt();
        let namespace = request.namespace;
        let private = matches!(namespace, RecordNamespace::OrgPrivate { .. });
        if private {
            summary.private_batch_requests = summary.private_batch_requests.saturating_add(1);
        }
        let decoded = LinearGuard::new(
            decode_pull_batch_resp(wire, MAX_BATCH_PAYLOAD_BYTES, alloc)
                .map_err(RemoteCasClientError::Cas)?,
            |d| d.free(alloc),
        );
        let keys = request.keys.as_slice();
        if decoded.items().len() != keys.len()
            || decoded.items().iter().zip(keys).any(|(item, key)| item.key != *key)
        {
            return Err(RemoteCasClientError::UnexpectedBatchResponse);
        }
        for item in decoded.items() {
            match item.status {
                BatchItemStatus::Missing => {
                    self.sync.on_remote_miss(item.key, namespace);
                    summary.remote_misses = summary.remote_misses.saturating_add(1);
                }
                BatchItemStatus::Found => {
                    let verified = self.sync.on_remote_record_received(
                        &item.key, namespace, item.payload, request.trust, &[],
                    ).map_err(RemoteCasClientError::Cas)?;
                    let verified = VerifiedRemoteRecord::from(verified);
                    sink.put_verified_record(&verified)?;
                    if private {
                        summary.private_batch_hits = summary.private_batch_hits.saturating_add(1);
                    }
                    summary.pulled_bytes = summary.pulled_bytes.saturating_add(
                        u64::try_from(verified.payload().len()).unwrap_or(u64::MAX),
                    );
                }
            }
        }
        Ok(())
    }

    /// Registers a newly compiled record for delta-only push (`!ribbon.might_have(key)`).
    pub(crate) fn on_record_produced<'id, A: Allocator>(
        &mut self,
        record: ProducedRecord,
        auth: PushAuth<'_>,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PushEnqueueOutcome, RemoteCasClientError> {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.sync.on_record_produced(record, auth, now_ms).map_err(RemoteCasClientError::Cas)
        }
    }

    /// Finishes the build, encodes all delta-only `PushDeltaBatch` records into `BLZBAT01` frames,
    /// pushes them with keyless GitHub Actions OIDC auth, and verifies every [`PushBatchAck`].
    pub(crate) fn flush_and_push_deltas<
        'id,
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

        let erased = Erased::new(alloc.alloc());
        let actions = with alloc = erased.handle() {
            self.sync.finish_build().map_err(RemoteCasClientError::Cas)?;
            guard(self.sync.drain_actions().map_err(RemoteCasClientError::Cas)?, erased.handle())
        };

        let mut summary = PushRoundSummary {
            push_batches: 0,
            accepted_records: 0,
            deduplicated_records: 0,
            rejected_records: 0,
            pushed_bytes: 0,
        };

        for action in actions.0.as_slice() {
            if matches!(action, RemoteCasAction::PostIbltReconcile { .. }) {
                return Err(RemoteCasClientError::ReconciliationUnavailable);
            }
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
            let erased = Erased::new(alloc.alloc());
            let scratch = erased.handle();
            let mut spans = with alloc = scratch {
                guard(Vec::try_with_capacity(recs.len()).map_err(|_| RemoteCasClientError::AllocFailure)?, scratch)
            };
            for rec in recs {
                let start = flat_payloads.len();
                let found = sink.read_record(&rec.key, &mut flat_payloads, alloc)?;
                if !found {
                    return Err(RemoteCasClientError::MissingBatchRecord);
                }
                let end = flat_payloads.len();
                with alloc = scratch {
                    spans.0.try_push((rec.key, start, end)).map_err(|_| RemoteCasClientError::AllocFailure)?;
                }
            }

            let req_wire = {
                let flat_slice = flat_payloads.as_slice();
                let mut items = with alloc = scratch {
                    guard(Vec::try_with_capacity(spans.0.len()).map_err(|_| RemoteCasClientError::AllocFailure)?, scratch)
                };
                for &(key, start, end) in spans.0.as_slice() {
                    let payload = flat_slice
                        .get(start..end)
                        .ok_or(RemoteCasClientError::MissingBatchRecord)?;
                    with alloc = scratch {
                        items.0.try_push(BatchPushItem { key, payload }).map_err(|_| RemoteCasClientError::AllocFailure)?;
                    }
                }
                LinearGuard::new(
                    encode_push_batch_req(items.0.as_slice(), MAX_BATCH_PAYLOAD_BYTES, alloc)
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
            self.sync.record_batch_rtt();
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
    pub(crate) fn free<'id, A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.sync.free();
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RemoteCasClient {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Encodes up to [`MAX_BATCH_KEYS`] Rule-74 BLAKE3-verified working-set records from `sink` into a
/// canonical `BATCH_KIND_PULL_RESP` `BLZBAT01` branch working-set seed pack.
///
/// Any key absent from `sink`, exceeding [`MAX_BATCH_PAYLOAD_BYTES`], or whose stored bytes do not
/// match `blake3(payload) == key` is skipped so the emitted seed pack is guaranteed to pass
/// [`ingest_seed_pack`] without `RecordDigestMismatch`.
pub(crate) fn encode_branch_seed_pack<'id, S: LocalCasRecordSink, A: Allocator>(
    sink: &S,
    keys: &[[u8; 32]],
    signature_verified: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, RemoteCasClientError> {
    let cap = keys.len().min(MAX_BATCH_KEYS);
    let mut flat_payloads = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let erased = Erased::new(alloc.alloc());
    let scratch = erased.handle();
    let mut spans = with alloc = scratch {
        guard(Vec::try_with_capacity(cap).map_err(|_| RemoteCasClientError::AllocFailure)?, scratch)
    };

    for &key in keys {
        if spans.0.len() >= MAX_BATCH_KEYS {
            break;
        }
        if spans.0.as_slice().iter().any(|&(seen, _, _)| seen == key) {
            continue;
        }
        let start = flat_payloads.len();
        let found = sink.read_record(&key, &mut flat_payloads, alloc)?;
        if !found {
            continue;
        }
        let end = flat_payloads.len();
        if end > MAX_BATCH_PAYLOAD_BYTES {
            flat_payloads.truncate(start);
            break;
        }
        let payload = flat_payloads.as_slice().get(start..end).unwrap_or(&[]);
        if blaze_ids::b3::hash(payload) != key {
            flat_payloads.truncate(start);
            continue;
        }
        with alloc = scratch {
            spans.0.try_push((key, start, end)).map_err(|_| RemoteCasClientError::AllocFailure)?;
        }
    }

    let flat_slice = flat_payloads.as_slice();
    let mut items = with alloc = scratch {
        guard(Vec::try_with_capacity(spans.0.len()).map_err(|_| RemoteCasClientError::AllocFailure)?, scratch)
    };
    for &(key, start, end) in spans.0.as_slice() {
        let payload = flat_slice
            .get(start..end)
            .ok_or(RemoteCasClientError::MissingBatchRecord)?;
        with alloc = scratch {
            items.0.try_push(
                BatchRespItem {
                    key,
                    status: BatchItemStatus::Found,
                    signature_verified,
                    payload,
                },
            ).map_err(|_| RemoteCasClientError::AllocFailure)?;
        }
    }
    encode_pull_batch_resp(items.0.as_slice(), MAX_BATCH_PAYLOAD_BYTES, alloc)
        .map_err(RemoteCasClientError::Cas)
}

/// Optional repository coordinates (`owner`, `repo`, `branch`) for direct `BootSeedPrefetch`.
#[derive(Clone, Copy)]
struct SeedRepoCoords<'a> {
    owner: &'a str,
    repo: &'a str,
    branch: &'a str,
}

impl<'a> SeedRepoCoords<'a> {
    fn from_env(env: Option<&'a bstd::env::Env>) -> Result<Option<SeedRepoCoords<'a>>, CliError> {
        let Some(full_repo) = crate::env_var(env, GITHUB_REPOSITORY_VAR)? else {
            return Ok(None);
        };
        let Some((owner, repo)) = full_repo.trim().split_once('/') else {
            return Ok(None);
        };
        if owner.is_empty() || repo.is_empty() || repo.contains('/') {
            return Ok(None);
        }
        let branch = match crate::env_var(env, BLAZE_REMOTE_CACHE_SEED_BRANCH_VAR)? {
            Some(b) if !b.trim().is_empty() => Some(b.trim()),
            _ => match crate::env_var(env, GITHUB_BASE_REF_VAR)? {
                Some(b) if !b.trim().is_empty() => Some(b.trim()),
                _ => match crate::env_var(env, GITHUB_REF_NAME_VAR)? {
                    Some(b) if !b.trim().is_empty() => Some(b.trim()),
                    _ => None,
                },
            },
        };
        let Some(branch) = branch else {
            return Ok(None);
        };
        Ok(Some(SeedRepoCoords { owner, repo, branch }))
    }
}

/// Reads an optional `BLAZE_BRANCH_SEED_PACK` file through `bstd::fs::Fs` (bounded by
/// [`MAX_SEED_PACK_WIRE_BYTES`], zero ambient `std::fs`). Returns `Ok(false)` when absent or empty.
fn read_seed_pack_file(
    cx: &bstd::cx::Cx,
    fs: &bstd::fs::Fs,
    path_str: &str,
    out: &mut bstd::mem::Bytes<'_>,
) -> Result<bool, CliError> {
    let trimmed = path_str.trim();
    if trimmed.is_empty() {
        return Ok(false);
    }
    let (dir, file_name) = if let Some((dir_abs, leaf)) = trimmed.rsplit_once('/') {
        if leaf.is_empty() || leaf == "." || leaf == ".." {
            return Err(to_cli_error(&RemoteCasClientError::InvalidCacheUrl));
        }
        let dir_clean = dir_abs.trim_end_matches('/');
        if dir_clean.starts_with('/') {
            let (grandparent, dir_leaf) = match dir_clean.rsplit_once('/') {
                Some(("", sub)) => ("/", sub),
                Some((gp, sub)) => (gp, sub),
                None => return Err(to_cli_error(&RemoteCasClientError::InvalidCacheUrl)),
            };
            if dir_leaf.is_empty() || dir_leaf == "." || dir_leaf == ".." {
                return Err(to_cli_error(&RemoteCasClientError::InvalidCacheUrl));
            }
            let dir_path = bstd::path::Path::new(dir_leaf)?;
            let dir = match fs.home(cx, grandparent, &dir_path) {
                Ok(d) => d,
                Err(bstd::fs::HomeError { why: bstd::fs::HomeWhy::Fs(ref e), .. })
                    if e.kind == bstd::fs::FsKind::NotFound =>
                {
                    return Ok(false);
                }
                Err(why) => return Err(CliError::Store(crate::store::StoreFailure::Home(why))),
            };
            (dir, leaf)
        } else {
            let dir_path = bstd::path::Path::new(dir_clean)?;
            let dir = match fs.open_dir(cx, &dir_path) {
                Ok(d) => d,
                Err(ref e) if e.kind == bstd::fs::FsKind::NotFound => return Ok(false),
                Err(e) => return Err(e.into()),
            };
            (dir, leaf)
        }
    } else {
        return Err(to_cli_error(&RemoteCasClientError::InvalidCacheUrl));
    };
    let file_path = bstd::path::Path::new(file_name)?;
    let file = match dir.open_read(cx, &file_path) {
        Ok(f) => f,
        Err(ref e) if e.kind == bstd::fs::FsKind::NotFound => return Ok(false),
        Err(e) => return Err(e.into()),
    };
    let len = file.len(cx)?;
    if len == 0 {
        return Ok(false);
    }
    if len > MAX_SEED_PACK_WIRE_BYTES {
        return Err(to_cli_error(&RemoteCasClientError::Cas(
            RemoteCasError::PayloadTooLarge { actual: len, max: MAX_SEED_PACK_WIRE_BYTES },
        )));
    }
    let _ = file.read_all(cx, out)?;
    Ok(!out.as_slice().is_empty())
}

/// Live linear Remote CAS session owning the parallel `BootRibbonPrefetch` / `BootSeedPrefetch`
/// handles, verified GitHub OIDC credentials, `RemoteCasClient`, and tracked delta/seed keys
/// (zero `stored_alloc_adts`, zero `core::fmt`, zero `as` casts, zero `unsafe`).
#[blaze::linear]
pub(crate) struct RemoteCasSession {
    endpoint: RemoteCasEndpoint,
    offline: bool,
    emit_branch_seed: bool,
    seed_pack_path: Option<FixedString<512>>,
    peer_worktree_store: Option<FixedString<512>>,
    auth_header: Option<FixedString<MAX_AUTH_HEADER_BYTES>>,
    boot_ribbon: Option<BootRibbonPrefetch>,
    boot_seed: Option<BootSeedPrefetch>,
    ribbon_joined: bool,
    seed_ingested: bool,
    transport: HttpRemoteCasTransport,
    client: RemoteCasClient,
    produced: Vec<ProducedRecord>,
    branch_seed_keys: Vec<[u8; 32]>,
}

impl RemoteCasSession {
    /// Starts a live Remote CAS session at command boot:
    /// 1. Exchanges GitHub Actions keyless OIDC credentials (default audience
    ///    [`DEFAULT_OIDC_AUDIENCE`]) when `endpoint.mode == CasMode::OrgPrivate`.
    /// 2. Launches non-blocking `BootRibbonPrefetch` (with OIDC `Authorization` on `OrgPrivate`).
    /// 3. Launches non-blocking `BootSeedPrefetch` when no local `BLAZE_BRANCH_SEED_PACK` file is
    ///    staged and repository coordinates are present in `env`.
    #[expect(clippy::too_many_arguments, reason = "explicit boot capabilities for RemoteCasSession")]
    fn start<'id, A: Allocator>(
        endpoint: RemoteCasEndpoint,
        bearer_token: Option<crate::auth_command::RedactedToken>,
        seed_pack_path: Option<FixedString<512>>,
        peer_worktree_store: Option<FixedString<512>>,
        emit_branch_seed: bool,
        oidc_creds: Option<OidcEnvCredentials<'_>>,
        seed_coords: Option<SeedRepoCoords<'_>>,
        offline: bool,
        heap: &'static blaze_own::Heap,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<RemoteCasSession, RemoteCasClientError> {
        let mut transport = HttpRemoteCasTransport::new(heap);
        let mut auth_header: Option<FixedString<MAX_AUTH_HEADER_BYTES>> = None;
        if !offline && matches!(endpoint.mode, CasMode::OrgPrivate { .. }) {
            if let Some(token) = bearer_token {
                auth_header = Some(token.authorization_header()?);
            } else if let Some(creds) = oidc_creds {
                let jwt = transport.acquire_github_oidc_jwt(creds, None, alloc)?;
                auth_header = Some(format_oidc_authorization_header(jwt.as_str())
                    .map_err(RemoteCasClientError::Cas)?);
            }
        }
        let auth_str = auth_header.as_ref().map(FixedString::as_str);
        let boot_ribbon = BootRibbonPrefetch::start(endpoint, auth_str, offline, heap)?;
        let boot_seed = if seed_pack_path.is_none()
            && !offline
            && let Some(coords) = seed_coords
        {
            let seed_auth = ribbon_request_auth(&endpoint, auth_str);
            Some(BootSeedPrefetch::start(
                endpoint,
                coords.owner,
                coords.repo,
                coords.branch,
                seed_auth,
                offline,
                heap,
            )?)
        } else {
            None
        };
        let client = RemoteCasClient::start(endpoint, false, alloc)?;
        Ok(RemoteCasSession {
            endpoint,
            offline,
            emit_branch_seed,
            seed_pack_path,
            peer_worktree_store,
            auth_header,
            boot_ribbon: Some(boot_ribbon),
            boot_seed,
            ribbon_joined: false,
            seed_ingested: false,
            transport,
            client,
            produced: Vec::new(),
            branch_seed_keys: Vec::new(),
        })
    }

    fn ensure_ribbon_joined<'id, A: Allocator>(
        &mut self,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasClientError> {
        if self.ribbon_joined {
            return Ok(());
        }
        self.ribbon_joined = true;
        if let Some(boot_ribbon) = self.boot_ribbon.take() {
            let mut raw = LinearGuard::new(
                UnmanagedVec::new(),
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            let found = boot_ribbon.collect_into(&mut raw, alloc)?;
            self.client.on_boot_ribbon_bytes(
                found.then_some(raw.as_slice()),
                now_ms,
                alloc,
            )?;
        }
        Ok(())
    }

    fn track_seed_key<'id, A: Allocator>(&mut self, key: [u8; 32], alloc: &BrandedAlloc<'id, A>) {
        if !self.emit_branch_seed || self.branch_seed_keys.len() >= MAX_BATCH_KEYS {
            return;
        }
        if self.branch_seed_keys.as_slice().iter().any(|&k| k == key) {
            return;
        }
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            let _ = self.branch_seed_keys.try_push(key);
        }
    }

    /// Reconciles the peer worktree seed and ingests the branch seed with Rule-74 verification,
    /// then joins `BootRibbonPrefetch` before planning.
    fn before_plan<'id, A: Allocator>(
        &mut self,
        cx: &bstd::cx::Cx,
        fs: &bstd::fs::Fs,
        lent: &crate::store::CommandLent,
        frame: &bstd::mem::Frame,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CliError> {
        let now_ms = lent.wall_ns() / 1_000_000;
        if !self.seed_ingested {
            self.seed_ingested = true;
            let mut sink = LentCasRecordSink::new(lent);
            if let Some(ref directory) = self.peer_worktree_store {
                let mut path = FixedString::<{ 512 + "/branch-seed.blzbat01".len() }>::new();
                path.try_push_str(directory.as_str().trim_end_matches('/'))
                    .and_then(|()| path.try_push_str("/branch-seed.blzbat01"))
                    .map_err(|_| to_cli_error(&RemoteCasClientError::Cas(
                        RemoteCasError::FormattedTextOverflow,
                    )))?;
                let mut wire = bstd::mem::Bytes::new_in(frame, "peer worktree CAS seed pack");
                if read_seed_pack_file(cx, fs, path.as_str(), &mut wire)? {
                    let _ = sync_peer_seed_pack(
                        wire.as_slice(),
                        self.endpoint.mode.namespace(),
                        self.branch_seed_keys.as_slice(),
                        &mut sink,
                        alloc,
                    )
                    .map_err(|err| to_cli_error(&err))?;
                }
            }
            if let Some(ref path) = self.seed_pack_path {
                let mut wire = bstd::mem::Bytes::new_in(frame, "remote CAS branch seed pack");
                if read_seed_pack_file(cx, fs, path.as_str(), &mut wire)? {
                    let _ = ingest_seed_pack(
                        wire.as_slice(),
                        self.endpoint.mode.namespace(),
                        &mut sink,
                        alloc,
                    )
                    .map_err(|err| to_cli_error(&err))?;
                }
            } else if let Some(boot_seed) = self.boot_seed.take() {
                let _ = boot_seed
                    .collect_and_ingest(&mut sink, alloc)
                    .map_err(|err| to_cli_error(&err))?;
            }
        }
        self.ensure_ribbon_joined(now_ms, alloc)
            .map_err(|err| to_cli_error(&err))?;
        Ok(())
    }

    /// Hydrates a single local miss from Remote CAS, respecting the `BLZRIB01` Ribbon filter
    /// (zero network RTTs on guaranteed Ribbon filter misses).
    fn pull_miss<'id, S: LocalCasRecordSink, A: Allocator>(
        &mut self,
        key: [u8; 32],
        sink: &mut S,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError> {
        if self.offline {
            return Ok(false);
        }
        self.ensure_ribbon_joined(now_ms, alloc)?;
        let ns = self.endpoint.mode.namespace();
        match self.client.request_key(key, ns, sink, now_ms, alloc)? {
            DeltaKeyResolution::LocalHit => {
                self.track_seed_key(key, alloc);
                Ok(true)
            }
            DeltaKeyResolution::CompileLocallyNow => Ok(false),
            DeltaKeyResolution::QueuedRemoteFetch | DeltaKeyResolution::CoalescedInFlight => {
                let auth = self.auth_header.as_ref().map(FixedString::as_str);
                let flush_ms = now_ms.saturating_add(DEFAULT_FLUSH_WINDOW_MS);
                let _ = self.client.flush_and_pull(
                    &mut self.transport,
                    sink,
                    auth,
                    flush_ms,
                    alloc,
                )?;
                let hydrated = sink.contains(&key)?;
                if hydrated {
                    self.track_seed_key(key, alloc);
                }
                Ok(hydrated)
            }
        }
    }

    /// Hydrates a batch of local misses in 1 RTT (`BLZBAT01`), skipping all local hits
    /// and guaranteed `BLZRIB01` Ribbon filter misses with zero network RTTs.
    fn pull_misses<'id, S: LocalCasRecordSink, A: Allocator>(
        &mut self,
        keys: &[[u8; 32]],
        sink: &mut S,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, RemoteCasClientError> {
        if self.offline || keys.is_empty() {
            return Ok(0);
        }
        self.ensure_ribbon_joined(now_ms, alloc)?;
        let ns = self.endpoint.mode.namespace();
        let mut queued_any = false;
        for &key in keys {
            if matches!(self.client.request_key(key, ns, sink, now_ms, alloc)?,
                DeltaKeyResolution::QueuedRemoteFetch | DeltaKeyResolution::CoalescedInFlight) {
                queued_any = true;
            }
        }
        if !queued_any {
            return Ok(0);
        }
        let auth = self.auth_header.as_ref().map(FixedString::as_str);
        let flush_ms = now_ms.saturating_add(DEFAULT_FLUSH_WINDOW_MS);
        let summary = self.client.flush_and_pull(
            &mut self.transport,
            sink,
            auth,
            flush_ms,
            alloc,
        )?;
        if self.emit_branch_seed {
            for &key in keys {
                if sink.contains(&key)? {
                    self.track_seed_key(key, alloc);
                }
            }
        }
        Ok(summary.private_batch_hits)
    }

    /// Records a newly produced content-addressed record (`blake3(payload) == key`) for end-of-run
    /// delta push and branch seed emission.
    fn note_produced<'id, A: Allocator>(
        &mut self,
        key: [u8; 32],
        byte_len: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        self.track_seed_key(key, alloc);
        if self.produced.len() >= MAX_TRACKED_SESSION_KEYS {
            return;
        }
        if self.produced.as_slice().iter().any(|r| r.key == key) {
            return;
        }
        let rec = ProducedRecord { key, namespace: self.endpoint.mode.namespace(), byte_len };
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            let _ = self.produced.try_push(rec);
        }
    }

    /// At the end of a green check/test/build:
    /// 1. Executes keyless OIDC delta-only push (`!ribbon.might_have(key)`) via
    ///    `flush_and_push_deltas`.
    /// 2. Writes `~/.blaze/store/branch-seed.blzbat01` (canonical `BATCH_KIND_PULL_RESP`
    ///    `BLZBAT01` frame) when `BLAZE_EMIT_BRANCH_SEED=1`.
    fn finish_green<'id, A: Allocator>(
        &mut self,
        cx: &bstd::cx::Cx,
        home_dir: &bstd::fs::Dir<bstd::fs::ReadWrite>,
        lent: &crate::store::CommandLent,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CliError> {
        let sink = LentCasRecordSink::new(lent);
        if !self.offline {
            self.ensure_ribbon_joined(now_ms, alloc)
                .map_err(|err| to_cli_error(&err))?;
            if let (CasMode::OrgPrivate { org_id }, Some(header)) =
                (self.endpoint.mode, self.auth_header.as_ref())
            {
                let auth = PushAuth::OrgBearer { org_id, header: header.as_str() };
                for &rec in self.produced.as_slice() {
                    let _ = self
                        .client
                        .on_record_produced(rec, auth, now_ms, alloc)
                        .map_err(|err| to_cli_error(&err))?;
                }
                let _ = self
                    .client
                    .flush_and_push_deltas(&mut self.transport, &sink, auth, alloc)
                    .map_err(|err| to_cli_error(&err))?;
            }
        }
        if self.emit_branch_seed {
            let sig_ok =
                matches!(self.endpoint.mode, CasMode::OrgPrivate { .. }) || crate::store::TRUSTED_BUILDER;
            let seed_wire = LinearGuard::new(
                encode_branch_seed_pack(
                    &sink,
                    self.branch_seed_keys.as_slice(),
                    sig_ok,
                    alloc,
                )
                .map_err(|err| to_cli_error(&err))?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            );
            let rel = bstd::path::Path::new(BRANCH_SEED_REL_PATH)?;
            home_dir.publish(
                cx,
                &rel,
                bstd::fs::Content::bytes(seed_wire.as_slice()),
                bstd::fs::Durable::No,
            )?;
        }
        self.produced.clear();
        self.branch_seed_keys.clear();
        Ok(())
    }

    #[blaze::consumes]
    pub(crate) fn free<'id, A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() {
            self.produced.free();
            self.branch_seed_keys.free();
        }
        self.client.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RemoteCasSession {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Object-safe Rule-74 pull sink bridging generic `CommandStore<'m, 'r, D, S>` into
/// [`RemoteCasRef::pull_miss`] and [`RemoteCasRef::pull_misses`].
pub(crate) trait DynCasSink {
    fn contains_key(&self, key: &[u8; 32]) -> Result<bool, RemoteCasClientError>;
    fn put_verified(&mut self, verified: &VerifiedRemoteRecord<'_>) -> Result<(), RemoteCasClientError>;
}

impl<D: Driver> DynCasSink for LentCasRecordSink<'_, D> {
    fn contains_key(&self, key: &[u8; 32]) -> Result<bool, RemoteCasClientError> {
        self.contains(key)
    }

    fn put_verified(
        &mut self,
        verified: &VerifiedRemoteRecord<'_>,
    ) -> Result<(), RemoteCasClientError> {
        self.put_verified_record(verified)
    }
}

struct DynSinkAdapter<'a>(&'a mut dyn DynCasSink);

impl LocalCasRecordSink for DynSinkAdapter<'_> {
    fn contains(&self, key: &[u8; 32]) -> Result<bool, RemoteCasClientError> {
        self.0.contains_key(key)
    }

    fn put_verified_record(
        &mut self,
        verified: &VerifiedRemoteRecord<'_>,
    ) -> Result<(), RemoteCasClientError> {
        self.0.put_verified(verified)
    }

    fn read_record<'id, A: Allocator>(
        &self,
        _key: &[u8; 32],
        _out: &mut UnmanagedVec<'id, u8>,
        _alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, RemoteCasClientError> {
        Ok(false)
    }
}

/// Safe erased command-thread seam bridging a live [`RemoteCasSession`] into `engine_check::Opts`
/// and `store::CommandStore` without lifetime contagion or `unsafe`.
#[derive(Clone, Copy)]
pub(crate) struct RemoteCasRef<'a>(&'a (dyn RemoteCasOps + 'a));

trait RemoteCasOps {
    fn join_ribbon(&self, now_ms: u64) -> Result<(), CliError>;

    fn before_plan(
        &self,
        cx: &bstd::cx::Cx,
        fs: &bstd::fs::Fs,
        lent: &crate::store::CommandLent,
        frame: &bstd::mem::Frame,
    ) -> Result<(), CliError>;

    fn pull_miss(
        &self,
        key: [u8; 32],
        sink: &mut dyn DynCasSink,
        now_ms: u64,
    ) -> Result<bool, CliError>;

    fn pull_misses(
        &self,
        keys: &[[u8; 32]],
        sink: &mut dyn DynCasSink,
        now_ms: u64,
    ) -> Result<u32, CliError>;

    fn note_produced(&self, key: [u8; 32], byte_len: u64);

    fn finish_green(
        &self,
        cx: &bstd::cx::Cx,
        home_dir: &bstd::fs::Dir<bstd::fs::ReadWrite>,
        lent: &crate::store::CommandLent,
        now_ms: u64,
    ) -> Result<(), CliError>;
}

impl RemoteCasRef<'_> {
    pub(crate) fn join_ribbon(self, now_ms: u64) -> Result<(), CliError> {
        self.0.join_ribbon(now_ms)
    }

    /// Ingests `BLAZE_BRANCH_SEED_PACK` / `BootSeedPrefetch` and joins `BootRibbonPrefetch`
    /// into `lent` before planning.
    pub(crate) fn before_plan(
        self,
        cx: &bstd::cx::Cx,
        fs: &bstd::fs::Fs,
        lent: &crate::store::CommandLent,
        frame: &bstd::mem::Frame,
    ) -> Result<(), CliError> {
        self.0.before_plan(cx, fs, lent, frame)
    }

    /// Hydrates a single local miss from Remote CAS (0 RTTs on Ribbon filter miss).
    pub(crate) fn pull_miss(
        self,
        key: [u8; 32],
        sink: &mut dyn DynCasSink,
        now_ms: u64,
    ) -> Result<bool, CliError> {
        self.0.pull_miss(key, sink, now_ms)
    }

    /// Hydrates a batch of local misses in 1 RTT (`BLZBAT01` / R2 CDN, 0 RTTs on Ribbon filter misses).
    pub(crate) fn pull_misses(
        self,
        keys: &[[u8; 32]],
        sink: &mut dyn DynCasSink,
        now_ms: u64,
    ) -> Result<u32, CliError> {
        self.0.pull_misses(keys, sink, now_ms)
    }

    /// Records a newly produced content-addressed record (`blake3(payload) == key`).
    pub(crate) fn note_produced(self, key: [u8; 32], byte_len: u64) {
        self.0.note_produced(key, byte_len)
    }

    /// Runs keyless OIDC delta-only push (`flush_and_push_deltas`) and writes
    /// `~/.blaze/store/branch-seed.blzbat01` when `BLAZE_EMIT_BRANCH_SEED=1`.
    pub(crate) fn finish_green(
        self,
        cx: &bstd::cx::Cx,
        home_dir: &bstd::fs::Dir<bstd::fs::ReadWrite>,
        lent: &crate::store::CommandLent,
        now_ms: u64,
    ) -> Result<(), CliError> {
        self.0.finish_green(cx, home_dir, lent, now_ms)
    }
}

fn free_remote_cas_session<'id>(
    (session, heap, brand): (RemoteCasSession, &'static blaze_own::Heap, Brand<'id>),
) {
    let alloc = BrandedAlloc::new(heap.alloc(), brand);
    session.free(&alloc);
}

type SessionGuard<'id> = LinearGuard<
    (RemoteCasSession, &'static blaze_own::Heap, Brand<'id>),
    fn((RemoteCasSession, &'static blaze_own::Heap, Brand<'id>)),
>;

struct LiveRemoteCas<'id> {
    heap: &'static blaze_own::Heap,
    brand: Brand<'id>,
    inner: RefCell<SessionGuard<'id>>,
}

impl<'id> RemoteCasOps for LiveRemoteCas<'id> {
    fn join_ribbon(&self, now_ms: u64) -> Result<(), CliError> {
        let alloc = BrandedAlloc::new(self.heap.alloc(), self.brand);
        self.inner.borrow_mut().0.ensure_ribbon_joined(now_ms, &alloc)
            .map_err(|error| to_cli_error(&error))
    }

    fn before_plan(
        &self,
        cx: &bstd::cx::Cx,
        fs: &bstd::fs::Fs,
        lent: &crate::store::CommandLent,
        frame: &bstd::mem::Frame,
    ) -> Result<(), CliError> {
        let alloc = BrandedAlloc::new(self.heap.alloc(), self.brand);
        self.inner.borrow_mut().0.before_plan(cx, fs, lent, frame, &alloc)
    }

    fn pull_miss(
        &self,
        key: [u8; 32],
        sink: &mut dyn DynCasSink,
        now_ms: u64,
    ) -> Result<bool, CliError> {
        let alloc = BrandedAlloc::new(self.heap.alloc(), self.brand);
        let mut adapter = DynSinkAdapter(sink);
        self.inner
            .borrow_mut()
            .0
            .pull_miss(key, &mut adapter, now_ms, &alloc)
            .map_err(|err| to_cli_error(&err))
    }

    fn pull_misses(
        &self,
        keys: &[[u8; 32]],
        sink: &mut dyn DynCasSink,
        now_ms: u64,
    ) -> Result<u32, CliError> {
        let alloc = BrandedAlloc::new(self.heap.alloc(), self.brand);
        let mut adapter = DynSinkAdapter(sink);
        self.inner
            .borrow_mut()
            .0
            .pull_misses(keys, &mut adapter, now_ms, &alloc)
            .map_err(|err| to_cli_error(&err))
    }

    fn note_produced(&self, key: [u8; 32], byte_len: u64) {
        let alloc = BrandedAlloc::new(self.heap.alloc(), self.brand);
        self.inner.borrow_mut().0.note_produced(key, byte_len, &alloc);
    }

    fn finish_green(
        &self,
        cx: &bstd::cx::Cx,
        home_dir: &bstd::fs::Dir<bstd::fs::ReadWrite>,
        lent: &crate::store::CommandLent,
        now_ms: u64,
    ) -> Result<(), CliError> {
        let alloc = BrandedAlloc::new(self.heap.alloc(), self.brand);
        self.inner
            .borrow_mut()
            .0
            .finish_green(cx, home_dir, lent, now_ms, &alloc)
    }
}

impl<'id> LiveRemoteCas<'id> {
    fn as_ref(&self) -> RemoteCasRef<'_> {
        RemoteCasRef(self)
    }
}

/// Runs `f` with a live session only when the command opted into Remote CAS.
pub(crate) fn with_remote_cas_session<R>(
    cx: &bstd::cx::Cx,
    fs: &bstd::fs::Fs,
    env: Option<&bstd::env::Env>,
    flag: Option<&str>,
    offline: bool,
    frame: &bstd::mem::Frame,
    heap: &'static blaze_own::Heap,
    f: impl for<'s> FnOnce(Option<RemoteCasRef<'s>>) -> Result<R, CliError>,
) -> Result<R, CliError> {
    let Some(url) = resolve_remote_cache_url(flag, env)? else {
        return f(None);
    };
    let Some(resolved) = crate::auth_command::resolve_opt_in_code_db_auth(cx, fs, env, Some(url), frame)? else {
        return f(None);
    };
    let read_seed_path = |var: &str| match crate::env_var(env, var)? {
        Some(raw) if !raw.trim().is_empty() => {
            let mut p = FixedString::<512>::new();
            if p.try_push_str(raw.trim()).is_err() {
                return Err(to_cli_error(&RemoteCasClientError::Cas(
                    RemoteCasError::FormattedTextOverflow,
                )));
            }
            Ok(Some(p))
        }
        _ => Ok(None),
    };
    let seed_pack_path = read_seed_path(BLAZE_BRANCH_SEED_PACK_VAR)?;
    let peer_worktree_store = read_seed_path(BLAZE_PEER_WORKTREE_STORE_VAR)?;
    let emit_branch_seed = match crate::env_var(env, BLAZE_EMIT_BRANCH_SEED_VAR)? {
        Some(raw) => matches!(raw.trim(), "1" | "true" | "TRUE" | "yes"),
        None => false,
    };
    let oidc_creds = if !offline && resolved.bearer_token.is_none()
        && matches!(resolved.endpoint.mode, CasMode::OrgPrivate { .. })
        && crate::env_var(env, "CI")?.is_some_and(|value| matches!(value, "true" | "1"))
    {
        OidcEnvCredentials::from_env(env)?
    } else {
        None
    };
    let seed_coords = SeedRepoCoords::from_env(env)?;

    with_brand(|brand| {
        let alloc = BrandedAlloc::new(heap.alloc(), brand);
        let session = RemoteCasSession::start(
            resolved.endpoint,
            resolved.bearer_token,
            seed_pack_path,
            peer_worktree_store,
            emit_branch_seed,
            oidc_creds,
            seed_coords,
            offline,
            heap,
            &alloc,
        )
        .map_err(|err| to_cli_error(&err))?;
        let guard: SessionGuard<'_> =
            LinearGuard::new((session, heap, brand), free_remote_cas_session);
        let live = LiveRemoteCas { heap, brand, inner: RefCell::new(guard) };
        f(Some(live.as_ref()))
    })
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use blaze_fetch::delta_sync::{
        IbltMessage, RatelessSketch, RibbonFilter, decode_iblt_message,
        decode_ribbon, encode_iblt_message,
    };
    use blaze_fetch::remote_cas::{
        PUBLIC_RIBBON_URL, decode_pull_batch_req, decode_push_batch_req, encode_push_batch_resp,
    };
    use blaze_own::testing::{Counting, TestHeap};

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

    pub(crate) struct InMemoryCasSink {
        entries: FixedVec<StoredBytes, 64>,
    }

    impl InMemoryCasSink {
        pub(crate) fn new() -> InMemoryCasSink {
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

    pub(crate) fn encode_test_ribbon<'id, A: Allocator>(
        keys: &[[u8; 32]],
        branded_alloc: &BrandedAlloc<'id, A>,
    ) -> UnmanagedVec<'id, u8> {
        let erased = Erased::new(branded_alloc.alloc());
        let cap_alloc = erased.handle();
        with alloc = cap_alloc {
            let ribbon = LinearGuard::new(
                must_ok(RibbonFilter::from_keys(keys), "build Ribbon"),
                |filter: RibbonFilter| filter.drop_with(cap_alloc),
            );
            let wire = LinearGuard::new(
                must_ok(ribbon.encode(), "encode Ribbon"),
                |bytes: Vec<u8>| bytes.drop_with(cap_alloc),
            );
            must_ok(
                UnmanagedVec::try_from_slice_in(branded_alloc, wire.as_slice()),
                "copy Ribbon wire",
            )
        }
    }

    pub(crate) struct MockCasServer<'b> {
        ribbon_wire: &'b [u8],
        oidc_json: &'b [u8],
        remote_records: FixedVec<StoredBytes, 64>,
        tamper_key: Option<[u8; 32]>,
        pub(crate) get_calls: usize,
        pub(crate) post_reconcile_calls: usize,
        post_pull_calls: usize,
        post_push_calls: usize,
        pushed_keys: FixedVec<[u8; 32], 64>,
        pub(crate) last_auth_seen: FixedString<MAX_AUTH_HEADER_BYTES>,
        pub(crate) last_get_url: FixedString<512>,
        pub(crate) last_reconcile_url: FixedString<512>,
    }

    impl<'b> MockCasServer<'b> {
        pub(crate) fn new(ribbon_wire: &'b [u8]) -> MockCasServer<'b> {
            MockCasServer {
                ribbon_wire,
                oidc_json: b"",
                remote_records: FixedVec::new(),
                tamper_key: None,
                get_calls: 0,
                post_reconcile_calls: 0,
                post_pull_calls: 0,
                post_push_calls: 0,
                pushed_keys: FixedVec::new(),
                last_auth_seen: FixedString::new(),
                last_get_url: FixedString::new(),
                last_reconcile_url: FixedString::new(),
            }
        }

        pub(crate) fn post_calls(&self) -> usize {
            self.post_reconcile_calls + self.post_pull_calls + self.post_push_calls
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
            self.last_get_url.clear();
            let _ = self.last_get_url.try_push_str(url);
            self.last_auth_seen.clear();
            if let Some(auth) = auth_header {
                let _ = self.last_auth_seen.try_push_str(auth);
            }
            if !self.oidc_json.is_empty() && url.contains("audience=") {
                out_buf
                    .try_extend_from_slice(alloc, self.oidc_json)
                    .map_err(|_| RemoteCasClientError::AllocFailure)?;
                return Ok(true);
            }
            if url.ends_with(RIBBON_PATH_SUFFIX) {
                out_buf
                    .try_extend_from_slice(alloc, self.ribbon_wire)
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
            url: &str,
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
            if url.ends_with(RECONCILE_PATH_SUFFIX) {
                self.post_reconcile_calls += 1;
                self.last_reconcile_url.clear();
                let _ = self.last_reconcile_url.try_push_str(url);
                let out_alloc = alloc;
                let erased = Erased::new(out_alloc.alloc());
                let cap_alloc = erased.handle();
                return with alloc = cap_alloc {
                    let delta_error = |error| {
                        RemoteCasClientError::Cas(RemoteCasError::DeltaSync(error))
                    };
                    let request = LinearGuard::new(
                        decode_iblt_message(req_body, DeltaSyncLimits::SHIPPED)
                            .map_err(delta_error)?,
                        |message: IbltMessage| message.drop_with(cap_alloc),
                    );
                    let IbltMessage::ReconcileReq(client) = &*request else {
                        return Err(delta_error(DeltaSyncError::UnexpectedResponse));
                    };
                    let mut keys = FixedVec::<[u8; 32], 64>::new();
                    for record in self.remote_records.as_slice() {
                        keys.try_push(record.key)
                            .map_err(|_| RemoteCasClientError::AllocFailure)?;
                    }
                    let server = LinearGuard::new(
                        RatelessSketch::from_keys(
                            keys.as_slice(),
                            client.start_index(),
                            u32::try_from(client.symbols().len())
                                .map_err(|_| RemoteCasClientError::AllocFailure)?,
                            client.seed(),
                        ).map_err(delta_error)?,
                        |sketch: RatelessSketch| sketch.drop_with(cap_alloc),
                    );
                    let difference = LinearGuard::new(
                        server.subtract(client).map_err(delta_error)?,
                        |sketch: RatelessSketch| sketch.drop_with(cap_alloc),
                    );
                    let response = LinearGuard::new(
                        IbltMessage::ReconcileResp {
                            seed: client.seed(),
                            outcome: difference.peel().map_err(delta_error)?,
                        },
                        |message: IbltMessage| message.drop_with(cap_alloc),
                    );
                    let wire = LinearGuard::new(
                        encode_iblt_message(&response).map_err(delta_error)?,
                        |bytes: Vec<u8>| bytes.drop_with(cap_alloc),
                    );
                    out_buf.try_extend_from_slice(out_alloc, wire.as_slice())
                        .map_err(|_| RemoteCasClientError::AllocFailure)
                };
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
    fn remote_cas_ribbon_1rtt_batch_pull_skips_local_and_ribbon_misses() {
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

            // Build a Ribbon filter containing only the two remote records.
            let ribbon_wire = LinearGuard::new(
                encode_test_ribbon(&[remote_a.key, remote_b.key], &alloc),
                |v| v.free(&alloc),
            );

            let mut server = MockCasServer::new(ribbon_wire.as_slice());
            server.insert_remote(remote_a);
            server.insert_remote(remote_b);

            let mut sink = InMemoryCasSink::new();
            sink.seed(local_rec);

            let mut client = LinearGuard::new(
                must_ok(RemoteCasClient::start(endpoint, false, &alloc), "start client"),
                |c| c.free(&alloc),
            );
            let loaded = must_ok(
                client.prefetch_boot_ribbon(&mut server, Some("Authorization: Bearer tok"), 0, &alloc),
                "boot ribbon",
            );
            assert!(loaded);
            assert_eq!(server.get_calls, 1);

            // Local hit -> 0 network.
            assert!(
                must_ok(client.request_key(local_rec.key, ns, &sink, 1, &alloc), "local")
                    == DeltaKeyResolution::LocalHit
            );
            // Guaranteed Ribbon miss -> CompileLocallyNow immediately (0 ms network wait!).
            assert!(
                must_ok(client.request_key(miss_rec.key, ns, &sink, 1, &alloc), "miss")
                    == DeltaKeyResolution::CompileLocallyNow
            );
            // Remote Ribbon hits -> coalesced into ONE 1-RTT BLZBAT01 POST!
            assert!(
                must_ok(client.request_key(remote_a.key, ns, &sink, 1, &alloc), "hit a")
                    == DeltaKeyResolution::QueuedRemoteFetch
            );
            assert!(
                must_ok(client.request_key(remote_b.key, ns, &sink, 1, &alloc), "hit b")
                    == DeltaKeyResolution::QueuedRemoteFetch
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
    fn remote_cas_reconciles_catalog_in_one_rtt_then_batch_hydrates_singleflight_delta() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let endpoint = must_ok(
                RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme"),
                "org endpoint",
            );
            let ns = endpoint.mode.namespace();
            let local = StoredBytes::new(1, 32);
            let remote_a = StoredBytes::new(2, 40);
            let remote_b = StoredBytes::new(3, 48);
            let ribbon_wire = LinearGuard::new(
                encode_test_ribbon(&[local.key, remote_a.key, remote_b.key], &alloc),
                |v| v.free(&alloc),
            );
            let mut server = MockCasServer::new(ribbon_wire.as_slice());
            server.insert_remote(local);
            server.insert_remote(remote_a);
            server.insert_remote(remote_b);
            let mut sink = InMemoryCasSink::new();
            sink.seed(local);
            let mut client = LinearGuard::new(
                must_ok(RemoteCasClient::start(endpoint, false, &alloc), "start client"),
                |c| c.free(&alloc),
            );
            assert!(must_ok(
                client.prefetch_boot_ribbon(
                    &mut server, Some("Authorization: Bearer tok"), 0, &alloc,
                ),
                "boot Ribbon",
            ));
            assert!(must_ok(
                client.request_key(remote_a.key, ns, &sink, 1, &alloc), "queue remote",
            ) == DeltaKeyResolution::QueuedRemoteFetch);
            assert!(must_ok(
                client.request_key(remote_a.key, ns, &sink, 1, &alloc), "duplicate remote",
            ) == DeltaKeyResolution::CoalescedInFlight);
            assert_eq!(server.post_reconcile_calls, 0);
            assert_eq!(server.post_pull_calls, 0);

            let pull = must_ok(
                client.reconcile_catalog_1rtt(
                    &mut server,
                    &mut sink,
                    Some("Authorization: Bearer tok"),
                    &[local.key],
                    7,
                    64,
                    10,
                    &alloc,
                ),
                "reconcile and hydrate catalog delta",
            );
            assert_eq!(server.get_calls, 1);
            assert_eq!(server.post_reconcile_calls, 1);
            assert_eq!(server.post_pull_calls, 1);
            assert_eq!(pull.private_batch_requests, 1);
            assert_eq!(pull.private_batch_hits, 2);
            assert_eq!(pull.remote_misses, 0);
            assert_eq!(pull.pulled_bytes, 88);
            assert_eq!(sink.len(), 3);
            assert!(must_ok(sink.contains(&remote_a.key), "hydrated a"));
            assert!(must_ok(sink.contains(&remote_b.key), "hydrated b"));
            assert_eq!(server.last_auth_seen.as_str(), "Authorization: Bearer tok");

            let stats = client.stats();
            assert_eq!(stats.sync_rtt_count, 2);
            assert_eq!(stats.sync_iblt_decoded_deltas, 2);
            assert_eq!(stats.sync_batch_frames_sent, 1);
            assert_eq!(stats.sync_singleflight_coalesced, 2);
            assert_eq!(stats.sync_verified_records, 2);
            assert_eq!(stats.pulled_bytes, 88);
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_unsigned_public_and_tampered_private_and_ribbon_refused_before_store_put() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let rec = StoredBytes::new(9, 64);

            // 1. Unsigned PublicOss batch responses are refused even with honest payloads.
            let pub_ep = must_ok(RemoteCasEndpoint::parse("https://cdn.pkg.ix.dev/pub/v1"), "pub ep");
            let ribbon_wire = LinearGuard::new(
                encode_test_ribbon(&[rec.key], &alloc),
                |v| v.free(&alloc),
            );

            let mut server = MockCasServer::new(ribbon_wire.as_slice());
            server.insert_remote(rec);


            let mut sink = InMemoryCasSink::new();
            let mut client = LinearGuard::new(
                must_ok(RemoteCasClient::start(pub_ep, false, &alloc), "start"),
                |c| c.free(&alloc),
            );
            assert!(must_ok(client.prefetch_boot_ribbon(&mut server, None, 0, &alloc), "ribbon"));
            assert!(
                must_ok(
                    client.request_key(rec.key, RecordNamespace::PublicOss, &sink, 1, &alloc),
                    "req",
                ) == DeltaKeyResolution::QueuedRemoteFetch
            );
            let err = must_err(
                client.flush_and_pull(&mut server, &mut sink, None, 10, &alloc),
                "unsigned public record MUST be refused",
            );
            assert!(matches!(
                err,
                RemoteCasClientError::Cas(RemoteCasError::DeltaSync(DeltaSyncError::UntrustedRecord))
            ));
            // Unsigned public bytes MUST NEVER enter the local store.
            assert_eq!(sink.len(), 0);

            // 2. OrgPrivate 1-RTT batch tamper refusal.
            server.tamper_key = Some(rec.key);
            let org_ep = must_ok(RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme"), "org ep");
            let mut org_client = LinearGuard::new(
                must_ok(RemoteCasClient::start(org_ep, false, &alloc), "start org"),
                |c| c.free(&alloc),
            );
            assert!(must_ok(
                org_client.prefetch_boot_ribbon(
                    &mut server,
                    Some("Authorization: Bearer tok"),
                    0,
                    &alloc,
                ),
                "org ribbon",
            ));
            assert!(
                must_ok(
                    org_client.request_key(rec.key, org_ep.mode.namespace(), &sink, 1, &alloc),
                    "org req",
                ) == DeltaKeyResolution::QueuedRemoteFetch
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
                RemoteCasClientError::Cas(RemoteCasError::DeltaSync(DeltaSyncError::RecordDigestMismatch))
            ));
            assert_eq!(sink.len(), 0);

            // 3. Tampered BLZRIB01 trailer refusal.
            let mut bad_ribbon = LinearGuard::new(
                must_ok(UnmanagedVec::try_from_slice_in(&alloc, ribbon_wire.as_slice()), "copy ribbon"),
                |v| v.free(&alloc),
            );
            let last = bad_ribbon.len() - 1;
            bad_ribbon.as_mut_slice()[last] ^= 0x01;
            let mut bad_client = LinearGuard::new(
                must_ok(RemoteCasClient::start(pub_ep, false, &alloc), "start bad"),
                |c| c.free(&alloc),
            );
            let ribbon_err = must_err(
                bad_client.on_boot_ribbon_bytes(Some(bad_ribbon.as_slice()), 0, &alloc),
                "tampered BLZRIB01 trailer MUST fail",
            );
            assert!(matches!(
                ribbon_err,
                RemoteCasClientError::Cas(RemoteCasError::DeltaSync(DeltaSyncError::InvalidDigest))
            ));
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_delta_only_oidc_push_skips_ribbon_cached_digests() {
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

            let mut cached_keys = FixedVec::<[u8; 32], 16>::new();
            let mut sink = InMemoryCasSink::new();
            let mut cached = FixedVec::<StoredBytes, 16>::new();
            let mut deltas = FixedVec::<StoredBytes, 8>::new();

            // 15 records already in remote Ribbon filter -> must be SKIPPED (0 bytes uploaded).
            for i in 0u8..15u8 {
                let rec = StoredBytes::new(10u8.wrapping_add(i), 32);
                must_ok(cached_keys.try_push(rec.key), "cached key");
                sink.seed(rec);
                let _ = cached.try_push(rec);
            }
            let ribbon_wire = LinearGuard::new(
                encode_test_ribbon(cached_keys.as_slice(), &alloc),
                |v| v.free(&alloc),
            );
            let ribbon = must_ok(
                decode_ribbon(ribbon_wire.as_slice(), ribbon_wire.len()),
                "decode Ribbon",
            );
            // 5 brand-new delta records absent from remote Ribbon -> must be pushed!
            for i in 0u8..5u8 {
                let rec = StoredBytes::new(100u8.wrapping_add(i), 48);
                assert!(!ribbon.contains(&rec.key));
                sink.seed(rec);
                let _ = deltas.try_push(rec);
            }

            let mut server = MockCasServer::new(ribbon_wire.as_slice());

            let mut client = LinearGuard::new(
                must_ok(RemoteCasClient::start(endpoint, false, &alloc), "start"),
                |c| c.free(&alloc),
            );
            must_ok(client.on_boot_ribbon_bytes(Some(ribbon_wire.as_slice()), 0, &alloc), "load ribbon");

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
            must_ok(org.ribbon_url(), "idx").as_str(),
            "https://pkg.ix.dev/orgs/acme-corp/v1/cas/ribbon"
        );

        let pub_ep = must_ok(RemoteCasEndpoint::parse("https://cdn.pkg.ix.dev/pub/v1"), "pub");
        assert!(pub_ep.mode == CasMode::PublicOss);
        assert_eq!(must_ok(pub_ep.ribbon_url(), "pub idx").as_str(), PUBLIC_RIBBON_URL);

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
            assert_eq!(
                seed_url.as_str(),
                "https://pkg.ix.dev/orgs/acme/v1/cas/seed/mono/main"
            );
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

    #[test]
    fn remote_cas_have_index_normalizes_v1_and_v1_orgs_without_double_v1() {
        let cases = [
            (
                "https://pkg.ix.dev/orgs/acme",
                "https://pkg.ix.dev/orgs/acme/v1/cas/ribbon",
            ),
            (
                "https://pkg.ix.dev/orgs/acme/v1",
                "https://pkg.ix.dev/orgs/acme/v1/cas/ribbon",
            ),
            (
                "https://pkg.ix.dev/v1/orgs/acme",
                "https://pkg.ix.dev/orgs/acme/v1/cas/ribbon",
            ),
            (
                "https://pkg.ix.dev/v1/orgs/acme/v1",
                "https://pkg.ix.dev/orgs/acme/v1/cas/ribbon",
            ),
            (
                "https://pkg.ix.dev/v1",
                "https://pkg.ix.dev/v1/cas/ribbon",
            ),
            (
                "https://pkg.ix.dev",
                "https://pkg.ix.dev/v1/cas/ribbon",
            ),
            (
                "https://cdn.pkg.ix.dev/pub/v1",
                PUBLIC_RIBBON_URL,
            ),
            (
                "https://custom.cdn.example/pub/v1",
                "https://custom.cdn.example/v1/cas/ribbon",
            ),
        ];
        for (raw, expected) in cases {
            let ep = must_ok(RemoteCasEndpoint::parse(raw), "parse endpoint");
            let url = must_ok(ep.ribbon_url(), "ribbon_url");
            assert_eq!(url.as_str(), expected);
            assert!(!url.as_str().contains("/v1/v1"));
        }
    }

    #[test]
    fn remote_cas_org_private_ribbon_sends_authorization_and_public_omits_it() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let ribbon_wire = LinearGuard::new(
                encode_test_ribbon(&[], &alloc),
                |v| v.free(&alloc),
            );
            let auth_hdr = must_ok(format_oidc_authorization_header(SAMPLE_JWT), "auth hdr");

            // 1. OrgPrivate MUST forward Authorization: Bearer <jwt> on BootRibbonPrefetch & client prefetch.
            let org_ep = must_ok(
                RemoteCasEndpoint::parse("https://pkg.ix.dev/v1/orgs/acme"),
                "org ep",
            );
            assert_eq!(
                ribbon_request_auth(&org_ep, Some(auth_hdr.as_str())),
                Some(auth_hdr.as_str())
            );
            let mut server = MockCasServer::new(ribbon_wire.as_slice());
            let mut org_client = LinearGuard::new(
                must_ok(RemoteCasClient::start(org_ep, false, &alloc), "org client"),
                |c| c.free(&alloc),
            );
            assert!(must_ok(
                org_client.prefetch_boot_ribbon(&mut server, Some(auth_hdr.as_str()), 0, &alloc),
                "org ribbon",
            ));
            assert_eq!(server.last_auth_seen.as_str(), auth_hdr.as_str());
            assert_eq!(
                server.last_get_url.as_str(),
                "https://pkg.ix.dev/orgs/acme/v1/cas/ribbon"
            );

            // 2. PublicOss MUST omit Authorization to keep CDN responses edge-cacheable.
            let pub_ep = must_ok(RemoteCasEndpoint::parse("https://cdn.pkg.ix.dev/pub/v1"), "pub ep");
            assert_eq!(ribbon_request_auth(&pub_ep, Some(auth_hdr.as_str())), None);
            let mut pub_client = LinearGuard::new(
                must_ok(RemoteCasClient::start(pub_ep, false, &alloc), "pub client"),
                |c| c.free(&alloc),
            );
            assert!(must_ok(
                pub_client.prefetch_boot_ribbon(&mut server, Some(auth_hdr.as_str()), 0, &alloc),
                "pub ribbon",
            ));
            assert_eq!(server.last_auth_seen.as_str(), "");
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_org_private_and_public_branch_seed_urls_route_distinctly() {
        let org_ep = must_ok(
            RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme"),
            "org ep",
        );
        assert_eq!(
            must_ok(org_ep.branch_seed_url("acme", "mono", "main"), "org seed").as_str(),
            "https://pkg.ix.dev/orgs/acme/v1/cas/seed/mono/main"
        );
        let org_v1_ep = must_ok(
            RemoteCasEndpoint::parse("https://pkg.ix.dev/v1/orgs/acme"),
            "org v1 ep",
        );
        assert_eq!(
            must_ok(org_v1_ep.branch_seed_url("acme", "mono", "feat/x"), "org v1 seed").as_str(),
            "https://pkg.ix.dev/orgs/acme/v1/cas/seed/mono/feat/x"
        );
        let pub_ep = must_ok(RemoteCasEndpoint::parse("https://pkg.ix.dev"), "pub ep");
        assert_eq!(
            must_ok(pub_ep.branch_seed_url("indexable-inc", "blaze", "main"), "pub seed").as_str(),
            "https://pkg.ix.dev/v1/cas/seed/indexable-inc/blaze/main"
        );
    }

    #[test]
    fn remote_cas_cross_worktree_sync_reconciles_exact_delta_and_rejects_tamper() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let endpoint = must_ok(
                RemoteCasEndpoint::parse("https://pkg.ix.dev/orgs/acme"),
                "peer namespace",
            );
            let namespace = endpoint.mode.namespace();
            let common = StoredBytes::new(1, 16);
            let shared = StoredBytes::new(2, 16);
            let missing = StoredBytes::new(3, 16);
            let records = [common, shared, missing];
            let mut items = records.each_ref().map(|record| BatchRespItem {
                key: record.key,
                status: BatchItemStatus::Found,
                signature_verified: false,
                payload: record.as_slice(),
            });
            let wire = LinearGuard::new(
                must_ok(encode_pull_batch_resp(&items, MAX_BATCH_PAYLOAD_BYTES, &alloc), "peer seed"),
                |v| v.free(&alloc),
            );
            let mut sink = InMemoryCasSink::new();
            sink.seed(common);
            sink.seed(shared);
            let summary = must_ok(
                sync_peer_seed_pack(wire.as_slice(), namespace, &[common.key], &mut sink, &alloc),
                "reconcile peer seed",
            );
            assert_eq!(summary.reconciled_deltas, 2);
            assert_eq!(summary.direct_cas_hits, 1);
            assert_eq!(summary.hardlinked_records, 1);
            assert_eq!(summary.verified_records, 1);
            assert_eq!(summary.rejected_untrusted, 0);
            assert_eq!(sink.len(), 3);
            assert!(must_ok(sink.contains(&missing.key), "hydrated peer delta"));

            items[2].payload = b"tampered payload";
            let tampered_wire = LinearGuard::new(
                must_ok(
                    encode_pull_batch_resp(&items[2..], MAX_BATCH_PAYLOAD_BYTES, &alloc),
                    "tampered record in valid frame",
                ),
                |v| v.free(&alloc),
            );
            let mut empty_sink = InMemoryCasSink::new();
            assert!(matches!(
                sync_peer_seed_pack(tampered_wire.as_slice(), namespace, &[], &mut empty_sink, &alloc),
                Err(RemoteCasClientError::PeerRecordRejected {
                    count: 1,
                    why: DeltaSyncError::RecordDigestMismatch,
                })
            ));
            assert_eq!(empty_sink.len(), 0);
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_oidc_default_audience_encodes_url_and_seed_pack_round_trips() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            assert_eq!(DEFAULT_OIDC_AUDIENCE, "https://pkg.ix.dev");

            // 1. OIDC URL formatting checks `?` vs `&` and percent-encodes DEFAULT_OIDC_AUDIENCE.
            let url_no_query = must_ok(
                format_oidc_request_url("https://token.actions.example/id", DEFAULT_OIDC_AUDIENCE),
                "oidc url ?",
            );
            assert_eq!(
                url_no_query.as_str(),
                "https://token.actions.example/id?audience=https%3A%2F%2Fpkg.ix.dev"
            );
            let url_with_query = must_ok(
                format_oidc_request_url(
                    "https://token.actions.example/id?api-version=2.0",
                    DEFAULT_OIDC_AUDIENCE,
                ),
                "oidc url &",
            );
            assert_eq!(
                url_with_query.as_str(),
                "https://token.actions.example/id?api-version=2.0&audience=https%3A%2F%2Fpkg.ix.dev"
            );

            // 2. acquire_github_oidc_jwt_over defaults to DEFAULT_OIDC_AUDIENCE.
            let mut server = MockCasServer::new(&[]);
            server.oidc_json =
                br#"{"count":1,"value":"eyJhbGciOiJSUzI1NiJ9.eyJzdWIiOiJyZXBvOmFjbWUvYXBwIn0.sigbytes1234"}"#;
            let creds = OidcEnvCredentials {
                request_url: "https://token.actions.example/id?api-version=2.0",
                request_token: "gh-req-tok",
            };
            let jwt = must_ok(
                acquire_github_oidc_jwt_over(&mut server, creds, None, &alloc),
                "acquire oidc",
            );
            assert_eq!(jwt.as_str(), SAMPLE_JWT);
            assert_eq!(
                server.last_get_url.as_str(),
                "https://token.actions.example/id?api-version=2.0&audience=https%3A%2F%2Fpkg.ix.dev"
            );
            assert_eq!(server.last_auth_seen.as_str(), "bearer gh-req-tok");

            // 3. encode_branch_seed_pack emits canonical BLZBAT01 BATCH_KIND_PULL_RESP that
            //    round-trips through ingest_seed_pack (and skips non-content-addressed keys).
            let r0 = StoredBytes::new(51, 32);
            let r1 = StoredBytes::new(52, 48);
            let non_b3_key = [0xAA; 32];
            let mut bad_rec = StoredBytes::new(53, 16);
            bad_rec.key = non_b3_key;

            let mut src_sink = InMemoryCasSink::new();
            src_sink.seed(r0);
            src_sink.seed(r1);
            src_sink.seed(bad_rec);

            let seed_wire = LinearGuard::new(
                must_ok(
                    encode_branch_seed_pack(&src_sink, &[r0.key, non_b3_key, r1.key, r0.key], true, &alloc),
                    "encode branch seed",
                ),
                |v| v.free(&alloc),
            );
            let mut dst_sink = InMemoryCasSink::new();
            let ingested = must_ok(
                ingest_seed_pack(seed_wire.as_slice(), RecordNamespace::PublicOss, &mut dst_sink, &alloc),
                "ingest emitted seed",
            );
            assert_eq!(ingested.ingested_records, 2);
            assert_eq!(ingested.ingested_bytes, 80);
            assert!(must_ok(dst_sink.contains(&r0.key), "dst r0"));
            assert!(must_ok(dst_sink.contains(&r1.key), "dst r1"));
            assert!(!must_ok(dst_sink.contains(&non_b3_key), "dst skips non-b3"));
        });
        counting.assert_empty();
    }
}
