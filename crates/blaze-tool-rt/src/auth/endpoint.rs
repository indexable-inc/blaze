//! Remote CAS endpoints and request URLs shared by the store and Code DB client.
use blaze_fetch::delta_sync::DeltaSyncError;
use blaze_fetch::remote_cas::{
    DEFAULT_MAX_RECORD_BYTES, FixedOrgId, MAX_URL_BYTES, RECONCILE_PATH_SUFFIX, RIBBON_PATH_SUFFIX,
    RecordNamespace, RemoteCasError, RemoteCasSyncConfig,
};
use blaze_own::fixed::FixedString;
use blaze_text::{Put, Show, Writes};

/// Path prefix for checkout-overlapped branch working-set seed packs (`BLZBAT01`).
pub const BRANCH_SEED_PATH_PREFIX: &str = "/v1/cas/seed/";

/// Operating namespace mode inferred from `--remote-cache <URL>` / `BLAZE_REMOTE_CACHE`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CasMode {
    /// Read-only public OSS R2 CDN (`https://cdn.pkg.ix.dev/pub/v1/...`).
    PublicOss,
    /// Authenticated org-private 1-RTT `BLZBAT01` batch endpoint (`.../orgs/<org_id>`).
    OrgPrivate { org_id: FixedOrgId },
}

impl CasMode {
    /// Converts this mode into the matching [`RecordNamespace`].
    #[inline]
    pub const fn namespace(self) -> RecordNamespace {
        match self {
            CasMode::PublicOss => RecordNamespace::PublicOss,
            CasMode::OrgPrivate { org_id } => RecordNamespace::OrgPrivate { org_id },
        }
    }

    /// Optional organization slug when in [`CasMode::OrgPrivate`].
    #[inline]
    pub fn org_id_str(&self) -> Option<&str> {
        match self {
            CasMode::PublicOss => None,
            CasMode::OrgPrivate { org_id } => Some(org_id.as_str()),
        }
    }
}

/// Validated Remote CAS endpoint configuration parsed from `--remote-cache` or `BLAZE_REMOTE_CACHE`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RemoteCasEndpoint {
    pub base_url: FixedString<MAX_URL_BYTES>,
    pub mode: CasMode,
}

impl RemoteCasEndpoint {
    /// Validates and classifies a Remote CAS URL:
    /// - Requires `https://` (or local loopback `http://127.0.0.1` / `http://localhost` for tests).
    /// - Rejects control bytes, whitespace, or oversized URLs.
    /// - Detects `/orgs/<org_id>` for [`CasMode::OrgPrivate`]; otherwise selects [`CasMode::PublicOss`].
    pub fn parse(raw_url: &str) -> Result<RemoteCasEndpoint, RemoteCasClientError> {
        let trimmed = raw_url.trim_end_matches('/');
        if trimmed.is_empty() || raw_url.len() > MAX_URL_BYTES {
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
        let port = if let Some(rest) = authority.strip_prefix('[') {
            let (host, suffix) = rest.split_once(']').ok_or(RemoteCasClientError::InvalidCacheUrl)?;
            if host.parse::<core::net::Ipv6Addr>().is_err() {
                return Err(RemoteCasClientError::InvalidCacheUrl);
            }
            if suffix.is_empty() {
                None
            } else {
                Some(suffix.strip_prefix(':').ok_or(RemoteCasClientError::InvalidCacheUrl)?)
            }
        } else {
            let (host, port) = match authority.split_once(':') {
                Some((host, port)) => (host, Some(port)),
                None => (authority, None),
            };
            if host.strip_suffix('.').unwrap_or(host).split('.').any(|label| {
                label.is_empty() || label.len() > 63 || label.starts_with('-') || label.ends_with('-')
                    || !label.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            }) {
                return Err(RemoteCasClientError::InvalidCacheUrl);
            }
            port
        };
        if port.is_some_and(|p| !p.bytes().all(|b| b.is_ascii_digit()) || !p.parse::<u16>().is_ok_and(|n| n > 0))
            || path.contains(['?', '#', '\\', '%'])
            || (!path.is_empty() && path.split('/').any(|part| ["", ".", ".."].contains(&part)))
        {
            return Err(RemoteCasClientError::InvalidCacheUrl);
        }
        let mut base_url = FixedString::<MAX_URL_BYTES>::new();
        if base_url.try_push_str(trimmed).is_err() {
            return Err(RemoteCasClientError::InvalidCacheUrl);
        }

        let route = path.strip_prefix("v1/").unwrap_or(path);
        let mode = if let Some(after_orgs) = route.strip_prefix("orgs/") {
            let slug = after_orgs.strip_suffix("/v1").unwrap_or(after_orgs);
            match RecordNamespace::org_private(slug) {
                Ok(RecordNamespace::OrgPrivate { org_id }) => CasMode::OrgPrivate { org_id },
                Ok(RecordNamespace::PublicOss) | Err(_) => {
                    return Err(RemoteCasClientError::Cas(RemoteCasError::InvalidOrgId));
                }
            }
        } else if path.split('/').any(|part| part == "orgs") {
            return Err(RemoteCasClientError::InvalidCacheUrl);
        } else {
            CasMode::PublicOss
        };

        Ok(RemoteCasEndpoint { base_url, mode })
    }

    /// Extracts the scheme+authority origin (`https://host[:port]`) of `self.base_url`.
    pub fn origin_str(&self) -> &str {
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

    pub fn same_namespace_origin(&self, other: &Self) -> bool {
        self.mode == other.mode && self.origin_str().eq_ignore_ascii_case(other.origin_str())
    }

    pub fn ribbon_url(&self) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        self.cas_url(RIBBON_PATH_SUFFIX)
    }

    pub fn reconcile_url(&self) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        self.cas_url(RECONCILE_PATH_SUFFIX)
    }

    pub fn batch_url(&self) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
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
    pub fn resolve_action_url(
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
        out.str(origin).str(path);
        if out.is_refused() {
            return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
        }
        Ok(out)
    }

    pub fn batch_auth<'a>(
        &self, namespace: RecordNamespace, url: &str, auth: Option<&'a str>,
    ) -> Result<Option<&'a str>, RemoteCasClientError> {
        if namespace == RecordNamespace::PublicOss {
            return Ok(None);
        }
        const PREFIX: &str = "Authorization: Bearer ";
        if self.mode.namespace() != namespace || !url.starts_with("https://")
            || (url != self.batch_url()?.as_str() && url != self.reconcile_url()?.as_str())
            || !auth.and_then(|header| header.strip_prefix(PREFIX))
                .is_some_and(|jwt| super::RedactedToken::parse(jwt).is_ok())
        {
            return Err(RemoteCasClientError::UnauthenticatedBatch);
        }
        Ok(auth)
    }

    /// Formats the checkout-overlapped branch working-set seed URL (validating every path segment):
    /// - [`CasMode::OrgPrivate`]: `<origin>/orgs/<org_id>/v1/cas/seed/<repo>/<branch>` (`Route::OrgSeedGet`/`OrgSeedPut`).
    /// - [`CasMode::PublicOss`]: `<origin>/v1/cas/seed/<owner>/<repo>/<branch>`.
    pub fn branch_seed_url(
        &self,
        owner: &str,
        repo: &str,
        branch: &str,
    ) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasClientError> {
        let valid_seg = |s: &str, allow_slash: bool| -> bool {
            if s.contains("..") || s.contains(['?', '#', '%']) || s.split('/').any(|part| part.is_empty() || part == ".") {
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
                out
                    .str(origin)
                    .str("/orgs/")
                    .str(org_id.as_str())
                    .str(BRANCH_SEED_PATH_PREFIX)
                    .str(repo)
                    .str("/")
                    .str(branch);
            }
            CasMode::PublicOss => {
                out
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

    /// Builds the matching [`RemoteCasSyncConfig`] for [`blaze_fetch::remote_cas::RemoteCasSync::start`].
    pub fn sync_config(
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

/// Typed error produced by the streaming Remote CAS CLI client (zero `core::fmt`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RemoteCasClientError {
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

#[cfg(test)]
mod tests {
    use super::RemoteCasEndpoint;

    #[test]
    fn organization_is_a_path_component() {
        for url in [
            "https://orgs/acme",
            "https://example.org/pub/v1",
        ] {
            assert!(RemoteCasEndpoint::parse(url).is_ok_and(|ep| ep.mode.org_id_str().is_none()));
        }
        for url in [
            "https://:443/orgs/acme",
            "https://example.org:65536/orgs/acme",
            "https://example.org/orgs/acme/orgs/other",
            "https://example.org/orgs/",
        ] {
            assert!(RemoteCasEndpoint::parse(url).is_err());
        }
    }

    #[test]
    fn private_batch_requires_the_configured_route_and_a_valid_header() -> Result<(), &'static str> {
        let ep = RemoteCasEndpoint::parse("https://example.org/v1/orgs/acme/v1")
            .map_err(|_error| "supported org endpoint")?;
        let namespace = ep.mode.namespace();
        let header = Some("Authorization: Bearer test");
        let url = "https://example.org/orgs/acme/v1/cas/batch";
        assert!(ep.batch_auth(namespace, url, header).is_ok_and(|auth| auth == header));
        assert!(ep.batch_auth(namespace, url, Some("Authorization: Bearer test\n")).is_err());
        assert!(ep.batch_auth(namespace, "https://other.org/orgs/acme/v1/cas/batch", header).is_err());
        Ok(())
    }
}
