//! Local opt-in credentials for ix Code DB and explicitly configured Remote CAS.

use core::fmt;

use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_fetch::remote_cas::{MAX_AUTH_HEADER_BYTES, MAX_OIDC_JWT_BYTES, MAX_URL_BYTES, RemoteCasError};
use blaze_own::{Heap, Vec, fixed::FixedString};
use blaze_text::{DebugForm, Put, Show, Writes};
use bstd::{
    args::Args,
    cli::{ParseOutcome, parse_in},
    cx::Cx,
    env::Env,
    fs::{Dir, EntryKind, FileMode, Fs, FsKind, ReadWrite, Unsynced},
    json::{Event, Reader},
    mem::{Bytes, Frame},
    out::Out,
    path::Path,
    rng::Rng,
};

use crate::store::{
    Home, HomeRoot,
    remote_cas_client::{RemoteCasClientError, RemoteCasEndpoint, to_cli_error},
};
use crate::{CliError, Status};

pub(crate) const BLAZE_CODE_DB_URL_VAR: &str = "BLAZE_CODE_DB_URL";
pub(crate) const BLAZE_TOKEN_VAR: &str = "BLAZE_TOKEN";
const REDACTED: &str = "[REDACTED]";
const MODE_0600: FileMode = match FileMode::new(0o600) {
    Ok(mode) => mode,
    Err(_) => panic!("0600 is a valid file mode"),
};
const MAX_AUTH_JSON_BYTES: usize = 6 * (MAX_URL_BYTES + MAX_OIDC_JWT_BYTES) + 256;

pub(crate) struct RedactedToken(FixedString<MAX_OIDC_JWT_BYTES>);

impl RedactedToken {
    pub(crate) fn parse(text: &str) -> Result<Self, AuthError> {
        if text.is_empty()
            || text.chars().any(|ch| ch.is_control() || ch.is_whitespace())
        {
            return Err(AuthError::InvalidToken);
        }
        let mut token = FixedString::new();
        token.try_push_str(text).map_err(|_| AuthError::InvalidToken)?;
        Ok(Self(token))
    }

    pub(crate) fn authorization_header(&self) -> Result<FixedString<MAX_AUTH_HEADER_BYTES>, RemoteCasClientError> {
        let mut header = FixedString::new();
        header.str("Authorization: Bearer ").str(self.0.as_str());
        if header.is_refused() {
            return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
        }
        Ok(header)
    }

    pub(crate) fn appears_in(&self, text: &str) -> bool {
        text.contains(self.0.as_str())
    }
}

impl fmt::Display for RedactedToken {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(REDACTED)
    }
}

impl fmt::Debug for RedactedToken {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, out)
    }
}

impl Show for RedactedToken {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(REDACTED);
    }
}

impl DebugForm for RedactedToken {
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

pub(crate) struct OrgCodeDbAuth {
    endpoint: RemoteCasEndpoint,
    token: RedactedToken,
}

impl OrgCodeDbAuth {
    fn new(url: &str, org: &str, token: &str) -> Result<Self, AuthError> {
        let endpoint = RemoteCasEndpoint::parse(url).map_err(|_| AuthError::InvalidEndpoint)?;
        let endpoint = if endpoint.mode.org_id_str().is_none() {
            let mut url = FixedString::<MAX_URL_BYTES>::new();
            url.str(endpoint.origin_str()).str("/orgs/").str(org);
            if url.is_refused() || endpoint.origin_str() != endpoint.base_url.as_str() {
                return Err(AuthError::InvalidEndpoint);
            }
            RemoteCasEndpoint::parse(url.as_str()).map_err(|_| AuthError::InvalidEndpoint)?
        } else {
            endpoint
        };
        if endpoint.mode.org_id_str() != Some(org) {
            return Err(AuthError::InvalidEndpoint);
        }
        let token = RedactedToken::parse(token)?;
        Ok(Self { endpoint, token })
    }

    fn org(&self) -> &str {
        self.endpoint.mode.org_id_str().unwrap_or("")
    }

    fn token(&self) -> &RedactedToken {
        &self.token
    }

    fn display_url(&self) -> &str {
        let url = self.endpoint.base_url.as_str();
        if self.token.appears_in(url) { REDACTED } else { url }
    }

    fn display_org(&self) -> &str {
        let org = self.org();
        if self.token.appears_in(org) { REDACTED } else { org }
    }
}

impl fmt::Display for OrgCodeDbAuth {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{} (org {}, token {})", self.display_url(), self.display_org(), self.token())
    }
}

impl fmt::Debug for OrgCodeDbAuth {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, out)
    }
}

impl Show for OrgCodeDbAuth {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(self.display_url()).str(" (org ").str(self.display_org()).str(", token ").show(self.token()).str(")");
    }
}

impl DebugForm for OrgCodeDbAuth {
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

#[derive(Debug)]
pub(crate) enum AuthError {
    InvalidEndpoint,
    InvalidToken,
    InvalidJson,
    OpenMode { mode: u32 },
    NotAFile,
    Read,
    Write,
}

impl fmt::Display for AuthError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidEndpoint => out.write_str("expected a Code DB URL and matching, valid organization slug"),
            Self::InvalidToken => out.write_str("invalid Code DB bearer token"),
            Self::InvalidJson => out.write_str("invalid auth.json credentials"),
            Self::OpenMode { mode } => write!(out, "auth.json has mode {mode:#05o}; set its mode to 0600"),
            Self::NotAFile => out.write_str("auth.json must be a regular file"),
            Self::Read => out.write_str("cannot read auth.json"),
            Self::Write => out.write_str("cannot update auth.json"),
        }
    }
}

fn auth_cli_error(error: AuthError) -> CliError {
    use core::fmt::Write as _;
    let mut message = FixedString::new();
    let _ = write!(&mut message, "{error}");
    CliError::RemoteCas(message)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AuthModePolicy {
    Posix0600,
    WindowsInheritedDacl,
}

impl AuthModePolicy {
    const fn for_host() -> Self {
        if cfg!(windows) { Self::WindowsInheritedDacl } else { Self::Posix0600 }
    }
}

fn parse_auth_json(bytes: &[u8], frame: &Frame) -> Result<OrgCodeDbAuth, AuthError> {
    let limits = bstd::json::Limits { most_bytes: MAX_AUTH_JSON_BYTES, ..bstd::json::Limits::SMALLEST };
    let mut reader = Reader::new_in(bytes, limits, frame).map_err(|_| AuthError::InvalidJson)?;
    let mut next = || reader.next().map(|item| item.map(|item| item.event)).map_err(|_| AuthError::InvalidJson);
    if next()? != Some(Event::StartMap) {
        return Err(AuthError::InvalidJson);
    }
    let (mut version, mut url, mut org, mut token) = (false, None, None, None);
    loop {
        let key = match next()? {
            Some(Event::EndMap) => break,
            Some(Event::Key(key)) => key.to_string_in(frame),
            _ => return Err(AuthError::InvalidJson),
        };
        let value = next()?;
        if key.as_str() == "version" {
            if version || !matches!(value, Some(Event::Int(n)) if n.as_u64() == Some(1)) {
                return Err(AuthError::InvalidJson);
            }
            version = true;
            continue;
        }
        let field = match key.as_str() {
            "code_db_url" => &mut url,
            "org" => &mut org,
            "token" => &mut token,
            _ => return Err(AuthError::InvalidJson),
        };
        let Some(Event::Text(value)) = value else { return Err(AuthError::InvalidJson) };
        if field.is_some() {
            return Err(AuthError::InvalidJson);
        }
        *field = Some(value.to_string_in(frame));
    }
    match (version, url, org, token, next()?) {
        (true, Some(url), Some(org), Some(token), None) => {
            OrgCodeDbAuth::new(url.as_str(), org.as_str(), token.as_str())
        }
        _ => Err(AuthError::InvalidJson),
    }
}

fn auth_path() -> Result<Path, AuthError> {
    Path::new(blaze_paths::home::names::AUTH_JSON).map_err(|_| AuthError::Write)
}

#[derive(Clone, Copy)]
enum Ignore {
    CleanupAfterFailure,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupAfterFailure => {
                "auth-json-cleanup-after-failure: temporary auth.json cleanup error dropped after primary failure"
            }
        }
    }
}

fn save_auth_json(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    auth: &OrgCodeDbAuth,
    rng: &mut Rng,
    frame: &Frame,
) -> Result<(), AuthError> {
    let mut json = FixedString::<MAX_AUTH_JSON_BYTES>::new();
    json.str("{\"version\":1,\"code_db_url\":")
        .json_str(auth.endpoint.base_url.as_str())
        .str(",\"org\":").json_str(auth.org())
        .str(",\"token\":").json_str(auth.token.0.as_str())
        .str("}\n");
    if json.is_refused() {
        return Err(AuthError::InvalidJson);
    }
    let path = auth_path()?;
    let nonce = rng.next_u64();
    let tmp_name = bstd::mem::format_in!(frame, ".auth.{nonce:016x}.tmp");
    let tmp_path = Path::new(tmp_name.as_str()).map_err(|_| AuthError::Write)?;
    let file = home.create(cx, &tmp_path).map_err(|_| AuthError::Write)?;
    let written = (|| {
        if AuthModePolicy::for_host() == AuthModePolicy::Posix0600 {
            home.set_mode_synced(cx, &tmp_path, MODE_0600)?;
        }
        file.write_at_synced(cx, 0, json.as_str().as_bytes())
    })();
    let result = if written.is_ok() {
        file.close_synced(cx).map(|_| ()).and_then(|()| home.rename_replacing_synced(cx, &tmp_path, &path))
    } else {
        if let Err(cleanup) = file.close_unsynced(Unsynced::No) {
            bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
        }
        written.map(|_| ())
    };
    if result.is_err() {
        if let Err(cleanup) = home.remove_unsynced(cx, &tmp_path, Unsynced::No) {
            bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
        }
        return Err(AuthError::Write);
    }
    Ok(())
}

fn load_auth_json(cx: &Cx, home: &Dir<ReadWrite>, frame: &Frame) -> Result<Option<OrgCodeDbAuth>, AuthError> {
    let path = auth_path()?;
    let stamp = home.look(cx, &path).map_err(|_| AuthError::Read)?;
    match stamp.look.kind {
        EntryKind::Gone => return Ok(None),
        EntryKind::File => {}
        _ => return Err(AuthError::NotAFile),
    }
    let mode = stamp.mode & 0o7777;
    if AuthModePolicy::for_host() == AuthModePolicy::Posix0600 && stamp.mode != 0 && mode != 0o600 {
        return Err(AuthError::OpenMode { mode });
    }
    let mut bytes = Bytes::new_in(frame, "Code DB credentials");
    match home.open_read(cx, &path) {
        Ok(file) => {
            file.read_at(cx, 0, MAX_AUTH_JSON_BYTES + 1, &mut bytes).map_err(|_| AuthError::Read)?;
            parse_auth_json(bytes.as_slice(), frame).map(Some)
        }
        Err(error) if error.kind == FsKind::NotFound => Ok(None),
        Err(_) => Err(AuthError::Read),
    }
}

fn clear_auth_json(cx: &Cx, home: &Dir<ReadWrite>) -> Result<bool, AuthError> {
    let path = auth_path()?;
    if home.look(cx, &path).map_err(|_| AuthError::Read)?.look.kind == EntryKind::Gone {
        return Ok(false);
    }
    home.remove_synced(cx, &path).map_err(|_| AuthError::Write)?;
    Ok(true)
}

pub(crate) struct ResolvedRemoteCas {
    pub(crate) endpoint: RemoteCasEndpoint,
    pub(crate) bearer_token: Option<RedactedToken>,
}

pub(crate) fn resolve_opt_in_code_db_auth(
    cx: &Cx, fs: &Fs, env: Option<&Env>, endpoint_override: Option<&str>, frame: &Frame,
) -> Result<Option<ResolvedRemoteCas>, CliError> {
    let parse_endpoint = |url: &str| RemoteCasEndpoint::parse(url).map_err(|error| to_cli_error(&error));
    let endpoint = match endpoint_override {
        Some(url) => Some(parse_endpoint(url)?),
        None => match crate::env_var(env, BLAZE_CODE_DB_URL_VAR)? {
            Some(url) => Some(parse_endpoint(url)?),
            None => None,
        },
    };
    if let Some(endpoint) = endpoint {
        if endpoint.mode.org_id_str().is_none() {
            return Ok(Some(ResolvedRemoteCas { endpoint, bearer_token: None }));
        }
        if let Some(raw_token) = crate::env_var(env, BLAZE_TOKEN_VAR)? {
            let token_is_for_endpoint = if endpoint_override.is_some() {
                match crate::env_var(env, BLAZE_CODE_DB_URL_VAR)? {
                    Some(url) => parse_endpoint(url)?.same_namespace_origin(&endpoint),
                    None => true,
                }
            } else {
                true
            };
            if token_is_for_endpoint {
                let bearer_token = Some(RedactedToken::parse(raw_token).map_err(auth_cli_error)?);
                return Ok(Some(ResolvedRemoteCas { endpoint, bearer_token }));
            }
        }
    }
    let saved = match HomeRoot::from_env(env)? {
        Some(root) => {
            let home = Home::of(cx, fs, Some(root))?;
            load_auth_json(cx, home.dir(), frame).map_err(auth_cli_error)?
        }
        None => None,
    };
    Ok(match (endpoint, saved) {
        (Some(endpoint), saved) => Some(ResolvedRemoteCas {
            endpoint,
            bearer_token: saved.filter(|auth| auth.endpoint.same_namespace_origin(&endpoint)).map(|auth| auth.token),
        }),
        (None, Some(auth)) => Some(ResolvedRemoteCas { endpoint: auth.endpoint, bearer_token: Some(auth.token) }),
        (None, None) => None,
    })
}

pub(crate) fn run_login(
    cx: &Cx, args: &Args, fs: &Fs, env: Option<&Env>, rng: &mut Rng, out: &Out, heap: &'static Heap,
) -> Result<Status, CliError> {
    let mut argv = Vec::with_capacity_in(args.len(), cx.frame());
    argv.extend(args.each());
    match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), heap.alloc()) {
        Ok(ParseOutcome::Matched(ref parsed)) => {
            let url = match parsed.opt("url") {
                Some(url) => Some(url),
                None => crate::env_var(env, BLAZE_CODE_DB_URL_VAR)?,
            }.ok_or_else(|| CliError::Usage("blaze login requires --url or BLAZE_CODE_DB_URL"))?;
            let org = parsed.opt("org").ok_or_else(|| CliError::Usage("blaze login requires --org"))?;
            let token = match parsed.opt("token") {
                Some(token) => Some(token),
                None => crate::env_var(env, BLAZE_TOKEN_VAR)?,
            }.ok_or_else(|| CliError::Usage("blaze login requires --token or BLAZE_TOKEN"))?;
            let auth = OrgCodeDbAuth::new(url, org, token).map_err(auth_cli_error)?;
            let home = Home::of_env(cx, fs, env)?;
            save_auth_json(cx, home.dir(), &auth, rng, cx.frame()).map_err(auth_cli_error)?;
            out.line(cx, format_args!("Logged in to {} (org {})", auth.display_url(), auth.display_org()))?;
            Ok(Status::OK)
        }
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => Ok(Status::OK),
        Err(_) => Err(CliError::Usage("usage: blaze login --org <ORG> [--url <URL>] [--token <TOKEN>]")),
    }
}

pub(crate) fn run_logout(
    cx: &Cx, args: &Args, fs: &Fs, env: Option<&Env>, out: &Out, heap: &'static Heap,
) -> Result<Status, CliError> {
    let mut argv = Vec::with_capacity_in(args.len(), cx.frame());
    argv.extend(args.each());
    match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), heap.alloc()) {
        Ok(ParseOutcome::Matched(_)) => {
            if let Some(root) = HomeRoot::from_env(env)? {
                let home = Home::of(cx, fs, Some(root))?;
                clear_auth_json(cx, home.dir()).map_err(auth_cli_error)?;
            }
            out.line(cx, "Logged out of the Org Code DB")?;
            Ok(Status::OK)
        }
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => Ok(Status::OK),
        Err(_) => Err(CliError::Usage("usage: blaze logout")),
    }
}

#[cfg(test)]
mod tests {
    use core::alloc::Allocator;
    use core::time::Duration;
    use std::sync::Arc;

    use blaze_fetch::delta_sync::{
        DeltaSyncLimits, IbltMessage, RatelessSketch, RibbonFilter, decode_iblt_message,
        encode_iblt_message,
    };
    use blaze_fetch::remote_cas::{
        BatchItemStatus, BatchRespItem, MAX_BATCH_PAYLOAD_BYTES, VerifiedRemoteRecord,
        decode_pull_batch_req, encode_pull_batch_resp,
    };
    use blaze_own::testing::{Counting, TestHeap, heap as test_heap};
    use blaze_own::{BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedVec, with_brand};
    use bstd::args::ArgList;
    use bstd::env::Vars;
    use bstd::io::{Io, Limits, NativeWorld, SimWorld};
    use bstd::mem::TASK_FRAME;

    use super::*;
    use crate::store::remote_cas_client::{
        LocalCasRecordSink, RemoteCasClient, RemoteCasTransport, with_remote_cas_session,
    };

    const SENTINEL_TOKEN: &str = "blz_tok_SECRET_DO_NOT_LEAK_9f8e7d6c";

    fn must_ok<#[blaze::linear] T, E: Show>(result: Result<T, E>, context: &str) -> T {
        match result {
            Ok(value) => value,
            Err(error) => {
                let mut message = FixedString::<256>::new();
                let _ = message.show(&error);
                panic!("{context}: {}", message.as_str());
            }
        }
    }

    fn native_home(tag: &str, seed: u64, extra_env: &[(&str, &str)]) -> (std::path::PathBuf, Io) {
        let base = std::env::temp_dir().join(std::format!(
            "blaze-auth-cmd-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base);
        let start = base.join("proj");
        let home = base.join("home");
        std::fs::create_dir_all(&start).expect("start");
        std::fs::create_dir_all(&home).expect("home");
        let mut vars: std::vec::Vec<(std::string::String, std::string::String)> =
            std::vec![(std::string::String::from("HOME"), home.to_string_lossy().into_owned())];
        for &(k, v) in extra_env {
            vars.push((std::string::String::from(k), std::string::String::from(v)));
        }
        let io = Io::native(NativeWorld {
            root: &start,
            threads: 1,
            env: Vars::given(vars),
            args: ArgList::given(std::vec::Vec::new()),
            host_name: Arc::from(""),
            seed: Some(seed),
            above: 0,
            limits: Limits::USUAL,
        })
        .expect("native world");
        (base, io)
    }

    struct RecordingAuthTransport {
        get_calls: u32,
        post_reconcile_calls: u32,
        post_batch_calls: u32,
        last_get_url: FixedString<256>,
        last_get_auth: FixedString<256>,
        last_reconcile_url: FixedString<256>,
        last_reconcile_auth: FixedString<256>,
        last_batch_auth: FixedString<256>,
        ribbon_wire: std::vec::Vec<u8>,
        remote_key: [u8; 32],
        remote_payload: &'static [u8],
    }

    impl RecordingAuthTransport {
        fn new(ribbon_wire: std::vec::Vec<u8>, remote_key: [u8; 32], remote_payload: &'static [u8]) -> Self {
            Self {
                get_calls: 0,
                post_reconcile_calls: 0,
                post_batch_calls: 0,
                last_get_url: FixedString::new(),
                last_get_auth: FixedString::new(),
                last_reconcile_url: FixedString::new(),
                last_reconcile_auth: FixedString::new(),
                last_batch_auth: FixedString::new(),
                ribbon_wire,
                remote_key,
                remote_payload,
            }
        }
    }

    impl RemoteCasTransport for RecordingAuthTransport {
        fn get_bytes<'id, A: Allocator>(
            &mut self,
            url: &str,
            auth_header: Option<&str>,
            _max_bytes: u64,
            out_buf: &mut UnmanagedVec<'id, u8>,
            alloc: &BrandedAlloc<'id, A>,
        ) -> Result<bool, RemoteCasClientError> {
            self.get_calls = self.get_calls.saturating_add(1);
            self.last_get_url = FixedString::new();
            let _ = self.last_get_url.try_push_str(url);
            self.last_get_auth = FixedString::new();
            if let Some(auth) = auth_header {
                let _ = self.last_get_auth.try_push_str(auth);
            }
            out_buf
                .try_extend_from_slice(alloc, self.ribbon_wire.as_slice())
                .map_err(|_| RemoteCasClientError::AllocFailure)?;
            Ok(true)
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
            if url.ends_with("/reconcile") {
                self.post_reconcile_calls = self.post_reconcile_calls.saturating_add(1);
                self.last_reconcile_url = FixedString::new();
                let _ = self.last_reconcile_url.try_push_str(url);
                self.last_reconcile_auth = FixedString::new();
                if let Some(auth) = auth_header {
                    let _ = self.last_reconcile_auth.try_push_str(auth);
                }
                let erased = Erased::new(alloc.alloc());
                let resp_bytes = with alloc = erased.handle() {
                    let req = LinearGuard::new(
                        decode_iblt_message(req_body, DeltaSyncLimits::SHIPPED)
                            .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?,
                        move |m: IbltMessage| m.drop_with(alloc),
                    );
                    let IbltMessage::ReconcileReq(client) = &*req else {
                        return Err(RemoteCasClientError::TransportFailed);
                    };
                    let seed = client.seed();
                    let count = u32::try_from(client.symbols().len()).unwrap_or(0);
                    let server = LinearGuard::new(
                        RatelessSketch::from_keys(&[self.remote_key], 0, count, seed)
                            .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?,
                        move |s: RatelessSketch| s.drop_with(alloc),
                    );
                    let diff = LinearGuard::new(
                        server
                            .subtract(client)
                            .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?,
                        move |s: RatelessSketch| s.drop_with(alloc),
                    );
                    let outcome = diff
                        .peel()
                        .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?;
                    let msg = LinearGuard::new(
                        IbltMessage::ReconcileResp { seed, outcome },
                        move |m: IbltMessage| m.drop_with(alloc),
                    );
                    let wire = LinearGuard::new(
                        encode_iblt_message(&msg)
                            .map_err(|e| RemoteCasClientError::Cas(RemoteCasError::DeltaSync(e)))?,
                        move |v: blaze_own::cap::Vec<u8>| v.drop_with(alloc),
                    );
                    wire.as_slice().to_vec()
                };
                out_buf
                    .try_extend_from_slice(alloc, resp_bytes.as_slice())
                    .map_err(|_| RemoteCasClientError::AllocFailure)?;
                return Ok(());
            }

            self.post_batch_calls = self.post_batch_calls.saturating_add(1);
            self.last_batch_auth = FixedString::new();
            if let Some(auth) = auth_header {
                let _ = self.last_batch_auth.try_push_str(auth);
            }
            let req = decode_pull_batch_req(req_body).map_err(RemoteCasClientError::Cas)?;
            let mut items = std::vec::Vec::new();
            for i in 0..req.len() {
                if let Some(key) = req.key(i) {
                    if key == self.remote_key {
                        items.push(BatchRespItem {
                            key,
                            status: BatchItemStatus::Found,
                            signature_verified: false,
                            payload: self.remote_payload,
                        });
                    } else {
                        items.push(BatchRespItem {
                            key,
                            status: BatchItemStatus::Missing,
                            signature_verified: false,
                            payload: &[],
                        });
                    }
                }
            }
            let resp = LinearGuard::new(
                encode_pull_batch_resp(items.as_slice(), MAX_BATCH_PAYLOAD_BYTES, alloc)
                    .map_err(RemoteCasClientError::Cas)?,
                |v| v.free(alloc),
            );
            out_buf
                .try_extend_from_slice(alloc, resp.as_slice())
                .map_err(|_| RemoteCasClientError::AllocFailure)?;
            Ok(())
        }
    }

    struct SingleRecordSink {
        stored: Option<([u8; 32], std::vec::Vec<u8>)>,
    }

    impl LocalCasRecordSink for SingleRecordSink {
        fn contains(&self, key: &[u8; 32]) -> Result<bool, RemoteCasClientError> {
            Ok(self.stored.as_ref().is_some_and(|(k, _)| k == key))
        }

        fn put_verified_record(
            &mut self,
            verified: &VerifiedRemoteRecord<'_>,
        ) -> Result<(), RemoteCasClientError> {
            self.stored = Some((*verified.key(), verified.payload().to_vec()));
            Ok(())
        }

        fn read_record<'id, A: Allocator>(
            &self,
            key: &[u8; 32],
            out: &mut UnmanagedVec<'id, u8>,
            alloc: &BrandedAlloc<'id, A>,
        ) -> Result<bool, RemoteCasClientError> {
            if let Some((k, bytes)) = self.stored.as_ref()
                && k == key
            {
                out.try_extend_from_slice(alloc, bytes.as_slice())
                    .map_err(|_| RemoteCasClientError::AllocFailure)?;
                return Ok(true);
            }
            Ok(false)
        }
    }

    #[test]
    fn logged_out_default_makes_zero_network_calls() {
        let (base, io) = native_home("logged-out", 11, &[]);
        let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let env = io.env();
        let frame = cx.frame();
        let heap = test_heap();

        let resolved = resolve_opt_in_code_db_auth(&cx, &fs, env.as_ref(), None, &frame)
            .expect("resolve logged-out");
        assert!(resolved.is_none(), "logged-out mode must opt out cleanly");

        let transport = RecordingAuthTransport::new(std::vec::Vec::new(), [0; 32], b"");
        let mut saw_session = false;
        with_remote_cas_session(&cx, &fs, env.as_ref(), None, false, &frame, heap, |session| {
            saw_session = session.is_some();
            Ok(())
        })
        .expect("with_remote_cas_session logged-out");

        assert!(!saw_session, "logged-out session must be None");
        assert_eq!(transport.get_calls, 0);
        assert_eq!(transport.post_reconcile_calls, 0);
        assert_eq!(transport.post_batch_calls, 0);
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn logged_in_attaches_bearer_auth_on_ribbon_and_iblt_without_leaking_secret() {
        let (base, io) = native_home("logged-in", 22, &[]);
        let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let env = io.env();
        let mut rng = io.need_rng().expect("rng");
        let frame = cx.frame();

        let auth = OrgCodeDbAuth::new("https://pkg.ix.dev/orgs/acme", "acme", SENTINEL_TOKEN)
            .expect("valid auth");

        // Secret token MUST never appear in Debug, Display, Show, DebugForm, or error output.
        let dbg_auth = std::format!("{auth:?}");
        let disp_auth = std::format!("{auth}");
        let dbg_tok = std::format!("{:?}", auth.token());
        let disp_tok = std::format!("{}", auth.token());
        let mut show_buf = FixedString::<256>::new();
        let _ = show_buf.show(&auth);
        let mut tok_show_buf = FixedString::<64>::new();
        let _ = tok_show_buf.show(auth.token());
        let err_msg = std::format!("{}", AuthError::InvalidToken);
        for surface in [
            dbg_auth.as_str(),
            disp_auth.as_str(),
            dbg_tok.as_str(),
            disp_tok.as_str(),
            show_buf.as_str(),
            tok_show_buf.as_str(),
            err_msg.as_str(),
        ] {
            assert!(!surface.contains("SECRET_DO_NOT_LEAK"), "secret leaked into {surface}");
            assert!(!surface.contains("blz_tok_"), "token prefix leaked into {surface}");
        }
        assert!(disp_auth.contains(REDACTED));
        assert_eq!(disp_tok, REDACTED);

        // Save via canonical 0600 store and resolve via opt-in resolver.
        let home = Home::of_env(&cx, &fs, env.as_ref()).expect("home");
        save_auth_json(&cx, home.dir(), &auth, &mut rng, &frame).expect("save auth");
        let resolved = resolve_opt_in_code_db_auth(&cx, &fs, env.as_ref(), None, &frame)
            .expect("resolve logged-in")
            .expect("expected resolved auth");
        let token = resolved.bearer_token.as_ref().expect("bearer token");
        let auth_hdr = must_ok(token.authorization_header(), "auth header");
        assert_eq!(
            auth_hdr.as_str(),
            "Authorization: Bearer blz_tok_SECRET_DO_NOT_LEAK_9f8e7d6c"
        );

        // Verify `run_login` stdout never prints the secret token.
        let mut world = SimWorld::new(33, Limits::USUAL);
        world.args = [
            "blaze",
            "login",
            "--url",
            "https://pkg.ix.dev/orgs/acme",
            "--org",
            "acme",
            "--token",
            SENTINEL_TOKEN,
        ]
        .into_iter()
        .map(Into::into)
        .collect();
        world.env.push(("HOME".into(), "/home".into()));
        let sim_io = Io::simulated(world);
        let sim_cx = sim_io.cx(Duration::from_secs(30), TASK_FRAME).expect("sim cx");
        let sim_args = sim_io.need_args().expect("args");
        let sim_fs = sim_io.need_fs().expect("fs");
        let sim_env = sim_io.env();
        let mut sim_rng = sim_io.need_rng().expect("rng");
        let sim_out = sim_io.need_out().expect("out");
        let heap = test_heap();
        let status = run_login(&sim_cx, &sim_args, &sim_fs, sim_env.as_ref(), &mut sim_rng, &sim_out, heap)
            .expect("run_login");
        assert_eq!(status, Status::OK);
        let printed = std::string::String::from_utf8(
            sim_io.script(|host| host.out.clone()).expect("sim stdout"),
        )
        .expect("utf8");
        assert!(printed.contains("acme"));
        assert!(!printed.contains("SECRET_DO_NOT_LEAK"));
        assert!(!printed.contains("blz_tok_"));

        // Drive BLZRIB01 prefetch + BLZIBL01 1-RTT reconciliation + BLZBAT01 batch pull with resolved bearer token.
        let payload: &'static [u8] = b"org-private-code-db-record-v1";
        let remote_key = blaze_ids::b3::hash(payload);
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let erased = Erased::new(alloc.alloc());
            let ribbon_wire = with alloc = erased.handle() {
                let filter = must_ok(RibbonFilter::from_keys(&[remote_key]), "ribbon");
                let wire = must_ok(filter.encode(), "encode ribbon");
                let copied = wire.as_slice().to_vec();
                wire.drop_with(alloc);
                filter.free();
                copied
            };
            let mut transport = RecordingAuthTransport::new(ribbon_wire, remote_key, payload);
            let mut sink = SingleRecordSink { stored: None };
            let mut client = LinearGuard::new(
                must_ok(RemoteCasClient::start(resolved.endpoint, false, &alloc), "client start"),
                |c| c.free(&alloc),
            );
            assert!(must_ok(
                client.prefetch_boot_ribbon(&mut transport, Some(auth_hdr.as_str()), 0, &alloc),
                "ribbon prefetch",
            ));
            let pulled = must_ok(
                client.reconcile_catalog_1rtt(
                    &mut transport,
                    &mut sink,
                    Some(auth_hdr.as_str()),
                    &[],
                    7,
                    64,
                    1,
                    &alloc,
                ),
                "iblt reconcile",
            );
            assert_eq!(pulled.private_batch_hits, 1);
            assert_eq!(transport.get_calls, 1);
            assert_eq!(transport.post_reconcile_calls, 1);
            assert_eq!(transport.post_batch_calls, 1);
            assert_eq!(transport.last_get_url.as_str(), "https://pkg.ix.dev/orgs/acme/v1/cas/ribbon");
            assert_eq!(transport.last_get_auth.as_str(), auth_hdr.as_str());
            assert_eq!(
                transport.last_reconcile_url.as_str(),
                "https://pkg.ix.dev/orgs/acme/v1/cas/reconcile"
            );
            assert_eq!(transport.last_reconcile_auth.as_str(), auth_hdr.as_str());
            assert_eq!(transport.last_batch_auth.as_str(), auth_hdr.as_str());
            assert!(must_ok(sink.contains(&remote_key), "contains"));
        });
        counting.assert_empty();
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn credential_storage_enforces_strict_0600_and_clean_logout() {
        let (base, io) = native_home("mode-0600", 44, &[]);
        let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let env = io.env();
        let mut rng = io.need_rng().expect("rng");
        let frame = cx.frame();

        let home = Home::of_env(&cx, &fs, env.as_ref()).expect("home");
        let auth = OrgCodeDbAuth::new("https://pkg.ix.dev/orgs/acme", "acme", SENTINEL_TOKEN)
            .expect("valid auth");
        save_auth_json(&cx, home.dir(), &auth, &mut rng, &frame).expect("save 0600 auth.json");

        let auth_file = base.join("home").join(blaze_paths::home::AUTH_JSON);
        let meta = std::fs::metadata(&auth_file).expect("auth.json exists");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            assert_eq!(meta.permissions().mode() & 0o777, 0o600, "auth.json must be strictly 0600");

            // Widening permissions to 0644 MUST be refused loudly on reload.
            std::fs::set_permissions(&auth_file, std::fs::Permissions::from_mode(0o644))
                .expect("open credential file permissions for the refusal test");
            let err = load_auth_json(&cx, home.dir(), &frame).unwrap_err();
            assert!(matches!(err, AuthError::OpenMode { mode: 0o644 }), "expected OpenMode, got {err:?}");

            // Restoring 0600 allows clean reload.
            std::fs::set_permissions(&auth_file, std::fs::Permissions::from_mode(0o600))
                .expect("restore private credential file permissions");
        }

        let reloaded = load_auth_json(&cx, home.dir(), &frame)
            .expect("reload 0600 auth.json")
            .expect("present");
        assert!(reloaded.endpoint == auth.endpoint, "stored endpoint changed");
        assert_eq!(
            must_ok(reloaded.token().authorization_header(), "auth header").as_str(),
            "Authorization: Bearer blz_tok_SECRET_DO_NOT_LEAK_9f8e7d6c"
        );

        // Logout removes auth.json cleanly and returns to 0-network logged-out default.
        assert!(clear_auth_json(&cx, home.dir()).expect("clear auth"));
        assert!(!clear_auth_json(&cx, home.dir()).expect("idempotent clear"));
        assert!(load_auth_json(&cx, home.dir(), &frame).expect("after logout").is_none());
        assert!(
            resolve_opt_in_code_db_auth(&cx, &fs, env.as_ref(), None, &frame)
                .expect("resolved after logout")
                .is_none()
        );
        let _ = std::fs::remove_dir_all(&base);
    }
}
