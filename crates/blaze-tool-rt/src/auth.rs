//! Local opt-in credentials for ix Code DB and explicitly configured Remote CAS.

use core::fmt;

pub mod endpoint;

use self::endpoint::{RemoteCasClientError, RemoteCasEndpoint};
use crate::cli_util::{EnvReadError, env_var};
use crate::home::HomeRoot;
use blaze_fetch::remote_cas::{MAX_AUTH_HEADER_BYTES, MAX_OIDC_JWT_BYTES, MAX_URL_BYTES, RemoteCasError};
use blaze_own::fixed::FixedString;
use blaze_text::{DebugForm, Put, Show, Writes};
use bstd::{
    cx::Cx,
    env::Env,
    fs::{Content, Dir, Durable, EntryKind, FileMode, Fs, ReadWrite, Unsynced},
    json::{Event, Reader},
    mem::{Bytes, Frame},
    path::Path,
    rng::Rng,
};

pub const BLAZE_CODE_DB_URL_VAR: &str = "BLAZE_CODE_DB_URL";
pub const BLAZE_TOKEN_VAR: &str = "BLAZE_TOKEN";
pub const REDACTED: &str = "[REDACTED]";
const MAX_AUTH_JSON_BYTES: usize = 6 * (MAX_URL_BYTES + MAX_OIDC_JWT_BYTES) + 256;

pub struct RedactedToken(FixedString<MAX_OIDC_JWT_BYTES>);

impl RedactedToken {
    pub fn parse(text: &str) -> Result<Self, AuthError> {
        if text.len() > MAX_OIDC_JWT_BYTES {
            return Err(AuthError::TokenCapacity { limit: MAX_OIDC_JWT_BYTES });
        }
        if text.is_empty()
            || text.chars().any(|ch| ch.is_control() || ch.is_whitespace())
        {
            return Err(AuthError::InvalidToken);
        }
        let mut token = FixedString::new();
        // The refusal also contains the bearer token. Only retain its bound.
        token.try_push_str(text).map_err(|full| AuthError::TokenCapacity { limit: full.cap })?;
        Ok(Self(token))
    }

    pub fn authorization_header(&self) -> Result<FixedString<MAX_AUTH_HEADER_BYTES>, RemoteCasClientError> {
        let mut header = FixedString::new();
        header.str("Authorization: Bearer ").str(self.0.as_str());
        if header.is_refused() {
            return Err(RemoteCasClientError::Cas(RemoteCasError::FormattedTextOverflow));
        }
        Ok(header)
    }

    pub fn appears_in(&self, text: &str) -> bool {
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

pub struct OrgCodeDbAuth {
    pub endpoint: RemoteCasEndpoint,
    token: RedactedToken,
}

impl OrgCodeDbAuth {
    pub fn new(url: &str, org: &str, token: &str) -> Result<Self, AuthError> {
        if !url.starts_with("https://") {
            return Err(AuthError::InvalidEndpoint);
        }
        let endpoint = RemoteCasEndpoint::parse(url).map_err(AuthError::Endpoint)?;
        let endpoint = if endpoint.mode.org_id_str().is_none() {
            let mut url = FixedString::<MAX_URL_BYTES>::new();
            url.str(endpoint.origin_str()).str("/orgs/").str(org);
            if url.is_refused() || endpoint.origin_str() != endpoint.base_url.as_str() {
                return Err(AuthError::InvalidEndpoint);
            }
            RemoteCasEndpoint::parse(url.as_str()).map_err(AuthError::Endpoint)?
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

    pub fn token(&self) -> &RedactedToken {
        &self.token
    }

    pub fn display_url(&self) -> &str {
        let url = self.endpoint.base_url.as_str();
        if self.token.appears_in(url) { REDACTED } else { url }
    }

    pub fn display_org(&self) -> &str {
        let org = self.org();
        if self.token.appears_in(org) { REDACTED } else { org }
    }
}

impl fmt::Display for OrgCodeDbAuth {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_fmt(format_args!("{} (org {}, token {})", self.display_url(), self.display_org(), self.token()))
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

pub enum AuthError {
    Env(EnvReadError),
    Home(bstd::fs::HomeError),
    NoHome,
    Endpoint(RemoteCasClientError),
    InvalidEndpoint,
    InvalidToken,
    TokenCapacity { limit: usize },
    InvalidJson,
    Json { at: usize, category: &'static str },
    TooLarge { bytes: u64 },
    Path(bstd::path::PathError),
    Mode(bstd::fs::ModeError),
    Fs(bstd::fs::FsError),
    OpenMode { mode: u32 },
    NotAFile,
    Read,
    Write,
}

impl fmt::Debug for AuthError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, out)
    }
}

impl fmt::Display for AuthError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Env(error) => fmt::Display::fmt(error, out),
            Self::Home(error) => fmt::Display::fmt(error, out),
            Self::NoHome => out.write_str("set BLAZE_HOME or HOME to store Code DB credentials"),
            Self::Endpoint(error) => {
                let mut msg = FixedString::<256>::new();
                msg.show(error);
                out.write_str(msg.as_str())
            }
            Self::InvalidEndpoint => out.write_str("expected a Code DB URL and matching, valid organization slug"),
            Self::InvalidToken => out.write_str("invalid Code DB bearer token"),
            Self::TokenCapacity { limit } => out.write_fmt(format_args!("Code DB bearer token exceeds {limit} bytes")),
            Self::InvalidJson => out.write_str("invalid auth.json credentials"),
            Self::Json { at, category } => out.write_fmt(format_args!("invalid auth.json credentials at byte {at}: {category}")),
            Self::TooLarge { bytes } => out.write_fmt(format_args!("auth.json is {bytes} bytes, limit is {MAX_AUTH_JSON_BYTES}")),
            Self::Path(error) => out.write_fmt(format_args!("invalid auth.json path: {error}")),
            Self::Mode(error) => out.write_fmt(format_args!("invalid auth.json mode {:#o}", error.given)),
            Self::Fs(error) => out.write_fmt(format_args!("auth.json: {error}")),
            Self::OpenMode { mode } => out.write_fmt(format_args!("auth.json has mode {mode:#05o}; set its mode to 0600")),
            Self::NotAFile => out.write_str("auth.json must be a regular file"),
            Self::Read => out.write_str("cannot read auth.json"),
            Self::Write => out.write_str("cannot update auth.json"),
        }
    }
}

impl From<EnvReadError> for AuthError {
    #[inline]
    fn from(value: EnvReadError) -> Self {
        Self::Env(value)
    }
}

impl From<bstd::fs::HomeError> for AuthError {
    #[inline]
    fn from(value: bstd::fs::HomeError) -> Self {
        Self::Home(value)
    }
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
    // The JSON decoder requires its own output type only for escaped text.
    // Borrow plain fields directly and freeze decoded fields in the frame.
    fn decoded<'a>(text: bstd::json::Str<'a>, frame: &'a Frame) -> &'a str {
        match text.as_plain() {
            Some(plain) => plain,
            None => text.to_string_in(frame).into_bump_str(),
        }
    }

    // Parser errors may carry token bytes even when their display is redacted.
    fn sanitized(error: bstd::json::Error) -> AuthError {
        use bstd::json::What;
        let category = match error.what {
            What::Utf8 => "invalid UTF-8",
            What::TooLarge { .. } => "size limit exceeded",
            What::TooDeep { .. } => "nesting limit exceeded",
            What::End { .. } => "unexpected end of input",
            What::Unexpected { .. } => "unexpected character",
            What::Control { .. } => "control character in string",
            What::BadEscape { .. } => "invalid escape",
            What::LoneSurrogate => "unpaired surrogate",
            What::LeadingZero => "leading zero",
            What::NumberTooLong { .. } => "number too long",
            What::IntegerOutOfRange | What::FloatOutOfRange => "number out of range",
            What::DuplicateKey => "duplicate key",
        };
        AuthError::Json { at: error.at, category }
    }

    let limits = bstd::json::Limits { most_bytes: MAX_AUTH_JSON_BYTES, ..bstd::json::Limits::SMALLEST };
    let mut reader = Reader::new_in(bytes, limits, frame).map_err(sanitized)?;
    let mut next = || reader.next().map(|item| item.map(|item| item.event)).map_err(sanitized);
    if next()? != Some(Event::StartMap) {
        return Err(AuthError::InvalidJson);
    }
    let (mut version, mut url, mut org, mut token) = (false, None, None, None);
    loop {
        let event = next()?;
        if event == Some(Event::EndMap) {
            break;
        }
        let Some(Event::Key(key)) = event else { return Err(AuthError::InvalidJson) };
        let key = decoded(key, frame);
        let value = next()?;
        if key == "version" {
            let Some(Event::Int(n)) = value else { return Err(AuthError::InvalidJson) };
            if version || n.as_u64() != Some(1) {
                return Err(AuthError::InvalidJson);
            }
            version = true;
            continue;
        }
        let field = match key {
            "code_db_url" => &mut url,
            "org" => &mut org,
            "token" => &mut token,
            _ => return Err(AuthError::InvalidJson),
        };
        let Some(Event::Text(value)) = value else { return Err(AuthError::InvalidJson) };
        if field.is_some() {
            return Err(AuthError::InvalidJson);
        }
        *field = Some(decoded(value, frame));
    }
    let (true, Some(url), Some(org), Some(token), None) = (version, url, org, token, next()?) else {
        return Err(AuthError::InvalidJson);
    };
    OrgCodeDbAuth::new(url, org, token)
}

fn auth_path() -> Result<Path, AuthError> {
    Path::new(blaze_paths::home::names::AUTH_JSON).map_err(AuthError::Path)
}

#[cfg(test)]
#[test]
fn auth_fields_decode_escapes_without_disclosing_bad_token_bytes() -> Result<(), &'static str> {
    let io = bstd::Io::sim(43);
    let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
    let bytes = br#"{"version":1,"code_db_url":"https://example.org","org":"team","tok\u0065n":"a\u0062c"}"#;
    let Ok(auth) = parse_auth_json(bytes, cx.frame()) else { panic!("escaped credential") };
    assert!(auth.token().appears_in("abc"));
    let bad = br#"{"token":"secret\Q"}"#;
    let Err(error) = parse_auth_json(bad, cx.frame()) else { panic!("invalid escape") };
    let AuthError::Json { at, category } = &error else {
        return Err("expected a redacted JSON diagnostic");
    };
    assert!(*at == 17 && *category == "invalid escape");
    let shown = crate::cli_util::format_usage_text(&error);
    assert!(shown.as_str().contains("at byte"));
    assert!(!shown.as_str().contains("secret"));
    assert!(!shown.as_str().contains('Q'));
    Ok(())
}

#[cfg(test)]
#[test]
fn cache_override_cannot_claim_an_unscoped_code_db_token() {
    let mut world = bstd::io::SimWorld::new(44, bstd::io::Limits::USUAL);
    world.env.push((BLAZE_TOKEN_VAR.into(), "unscoped".into()));
    let io = bstd::Io::simulated(world);
    let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("context") };
    let Ok(fs) = io.need_fs() else { panic!("filesystem") };
    let endpoint = Some("https://cache.example.org/orgs/team");
    let result = resolve_opt_in_code_db_auth(&cx, &fs, io.env().as_ref(), endpoint, cx.frame());
    assert!(result.is_ok_and(|resolved| resolved.is_some_and(|auth| auth.bearer_token.is_none())));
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

pub fn save_auth_json(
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
    // A pinned Linux/macOS driver creates its exclusive sibling with mode
    // 0600 and writes through that descriptor until rename. Other drivers
    // need the explicit permission transition before any secret bytes.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    if !cx.is_simulated() && home.native_bulk_anchor().is_some() {
        crate::env_files::replace_synced(cx, home, &path, json.as_str().as_bytes())
            .map_err(AuthError::Fs)?;
        let stamp = home.look(cx, &path).map_err(AuthError::Fs)?;
        if stamp.look.kind != EntryKind::File {
            return Err(AuthError::NotAFile);
        }
        // A restrictive umask can remove owner permissions even at creation.
        let mode = stamp.mode & 0o7777;
        if mode != 0o600 {
            return Err(AuthError::OpenMode { mode });
        }
        return Ok(());
    }
    let nonce = rng.next_u64();
    let erased = blaze_own::Erased::new(frame);
    let tmp_name = crate::guarded::format_scratch(erased.handle(), format_args!(".auth.{nonce:016x}.tmp"));
    let tmp_path = Path::new(tmp_name.as_str()).map_err(AuthError::Path)?;
    let owner_only = FileMode::new(0o600).map_err(AuthError::Mode)?;
    // Reserve the name before changing permissions. Dir::create truncates an existing
    // entry, which may belong to another writer even in a private home.
    if !home.publish_if_absent(cx, &tmp_path, Content::bytes(&[]), Durable::No)
        .map_err(AuthError::Fs)?
    {
        return Err(AuthError::Write);
    }
    let result = (|| {
        if AuthModePolicy::for_host() == AuthModePolicy::Posix0600 {
            home.set_mode_synced(cx, &tmp_path, owner_only)?;
        }
        let file = home.open(cx, &tmp_path)?;
        if let Err(error) = file.write_at_synced(cx, 0, json.as_str().as_bytes()) {
            if let Err(cleanup) = file.close_unsynced(Unsynced::No) {
                bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
            }
            return Err(error);
        }
        file.close_synced(cx)?;
        home.rename_replacing_synced(cx, &tmp_path, &path)
    })();
    if let Err(error) = result {
        if let Err(cleanup) = home.remove_unsynced(cx, &tmp_path, Unsynced::No) {
            bstd::error::ignored(cleanup, Ignore::CleanupAfterFailure);
        }
        return Err(AuthError::Fs(error));
    }
    Ok(())
}

pub fn load_auth_json(cx: &Cx, home: &Dir<ReadWrite>, frame: &Frame) -> Result<Option<OrgCodeDbAuth>, AuthError> {
    let path = auth_path()?;
    let stamp = home.look(cx, &path).map_err(AuthError::Fs)?;
    match stamp.look.kind {
        EntryKind::Gone => return Ok(None),
        EntryKind::File => {}
        EntryKind::Dir | EntryKind::Link | EntryKind::Other => return Err(AuthError::NotAFile),
        EntryKind::Unknown => return Err(AuthError::Read),
    }
    let mode = stamp.mode & 0o7777;
    if AuthModePolicy::for_host() == AuthModePolicy::Posix0600 && mode != 0o600 {
        return Err(AuthError::OpenMode { mode });
    }
    let len = match usize::try_from(stamp.look.len) {
        Ok(len) if len <= MAX_AUTH_JSON_BYTES => len,
        Ok(_) | Err(_) => return Err(AuthError::TooLarge { bytes: stamp.look.len }),
    };
    let mut bytes = Bytes::new_in(frame, "Code DB credentials");
    match home.read_range_confined(cx, &path, 0, len + 1, &mut bytes) {
        Ok(read) => {
            if read != len || bytes.len() != len || home.look(cx, &path).map_err(AuthError::Fs)? != stamp {
                return Err(AuthError::Read);
            }
            parse_auth_json(bytes.as_slice(), frame).map(Some)
        }
        Err(error) => Err(AuthError::Fs(error)),
    }
}

pub fn clear_auth_json(cx: &Cx, home: &Dir<ReadWrite>) -> Result<bool, AuthError> {
    let path = auth_path()?;
    match home.look(cx, &path).map_err(AuthError::Fs)?.look.kind {
        EntryKind::Gone => return Ok(false),
        EntryKind::File => {}
        EntryKind::Dir | EntryKind::Link | EntryKind::Other => return Err(AuthError::NotAFile),
        EntryKind::Unknown => return Err(AuthError::Read),
    }
    home.remove_synced(cx, &path).map_err(AuthError::Fs)?;
    Ok(true)
}

pub struct ResolvedRemoteCas {
    pub endpoint: RemoteCasEndpoint,
    pub bearer_token: Option<RedactedToken>,
}

pub fn resolve_opt_in_code_db_auth(
    cx: &Cx, fs: &Fs, env: Option<&Env>, endpoint_override: Option<&str>, frame: &Frame,
) -> Result<Option<ResolvedRemoteCas>, AuthError> {
    let parse_endpoint = |url: &str| RemoteCasEndpoint::parse(url).map_err(AuthError::Endpoint);
    let endpoint = match endpoint_override {
        Some(url) => Some(parse_endpoint(url)?),
        None => match env_var(env, BLAZE_CODE_DB_URL_VAR)? {
            Some(url) => Some(parse_endpoint(url)?),
            None => None,
        },
    };
    if let Some(endpoint) = endpoint {
        if endpoint.mode.org_id_str().is_none() {
            return Ok(Some(ResolvedRemoteCas { endpoint, bearer_token: None }));
        }
        if let Some(raw_token) = env_var(env, BLAZE_TOKEN_VAR)? {
            let token_is_for_endpoint = if endpoint_override.is_some() {
                match env_var(env, BLAZE_CODE_DB_URL_VAR)? {
                    Some(url) => parse_endpoint(url)?.same_namespace_origin(&endpoint),
                    // A remote-cache override alone cannot authorize sending a Code DB token.
                    None => false,
                }
            } else {
                true
            };
            if token_is_for_endpoint {
                let bearer_token = Some(RedactedToken::parse(raw_token)?);
                return Ok(Some(ResolvedRemoteCas { endpoint, bearer_token }));
            }
        }
    }
    let saved = match HomeRoot::from_env(env)? {
        Some(root) => {
            let home = root.open_private(cx, fs)?;
            load_auth_json(cx, &home, frame)?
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
