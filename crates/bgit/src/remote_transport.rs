//! Fastest GitHub & Git wire transports for `bgit`:
//!
//! 1. **HTTPS / TLS 1.3 + HTTP/2 (`blaze-h2`, ALPN `h2`)** over a single persistent TCP+TLS
//!    connection (`blaze-tls` + native OS trust store, 16 MiB stream / 32 MiB conn flow-control
//!    windows, HPACK-sensitive `Authorization`, `Accept-Encoding: gzip`, redirect following).
//!    Reuses the exact same TLS 1.3 + HTTP/2 session across `info/refs` → `ls-refs` → `fetch`
//!    (saving 2 full TCP+TLS handshakes vs naive per-request clients!).
//! 2. **HTTP/1.1 Keep-Alive** (over TLS 1.3 or plain `http://`) when the server negotiates
//!    `http/1.1` (e.g. local `bgit serve --http`).
//! 3. **Native SSH Protocol v2** (`git@github.com:org/repo.git` & `ssh://...`) over a single
//!    persistent `ssh -o SendEnv=GIT_PROTOCOL` stdio session (`GIT_PROTOCOL=version=2`).

use std::{
    fs,
    io::{self, Read, Write},
    net::{TcpStream, ToSocketAddrs},
    path::{Path, PathBuf},
    process::{Child, ChildStdout, Command, Stdio},
    sync::{Arc, OnceLock},
    time::{Duration, Instant as StdInstant},
};

use blaze_base64::STANDARD as BASE64_STD;
use blaze_core::trust::{Places as TrustPlaces, system as load_system_trust_roots};
use blaze_deflate::{Limits as DeflateLimits, gunzip};
use blaze_git::guarded::Scratch;
use blaze_h2::{
    Connection as H2Conn, Event as H2Event, Field as H2Field, Instant as H2Instant,
    Limits as H2Limits, RequestHead as H2RequestHead,
};
use blaze_own::{Alloc, Vec as OwnVec};
use blaze_tls::{
    ClientEntropy, RootStore, ServerName, TlsClientConfig, TlsClientConnection, TrustAnchor,
    X509Error, parse_trust_anchor,
};
use bstd::int::Cast;
use bstd::safety::{SafeUrl, ScopeGuard, truncate_utf8};
use bstd::secret::{Secret, zeroize_slice_volatile};

use crate::error::{BgitError, FsOp, SocketOp, fs_err};

pub(crate) const SOCKET_TIMEOUT: Duration = Duration::from_secs(60);
// Allow pkt-line overhead and progress alongside the shipped pack budget.
const MAX_TRANSFER: u64 = blaze_git::wire::WireLimits::SHIPPED.most_pack_bytes + (64 << 20);

fn transfer_limit() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "Git transfer exceeds byte budget")
}

fn io_prefix(buf: &[u8], count: usize) -> io::Result<&[u8]> {
    buf.get(..count).ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, format!("transport reported {count} bytes for {} byte buffer", buf.len()))
    })
}

fn bound_transfer(current: usize, additional: usize) -> io::Result<usize> {
    let end = current.checked_add(additional).ok_or_else(transfer_limit)?;
    if end >= isize::MAX.unsigned_abs() || Cast::<usize, u64>::widen(end) > MAX_TRANSFER {
        return Err(transfer_limit());
    }
    Ok(end)
}

pub(crate) fn read_transfer<'a>(r: &mut impl Read, alloc: Alloc<'a>) -> io::Result<Scratch<'a, u8>> {
    let mut bytes = Scratch::new_in(alloc);
    let mut chunk = [0u8; 16 << 10];
    loop {
        let count = bstd::safety::eintr_retry(
            64,
            || r.read(&mut chunk),
            |e| e.kind() == io::ErrorKind::Interrupted,
        )?;
        if count == 0 {
            return Ok(bytes);
        }
        bound_transfer(bytes.len(), count)?;
        let data = io_prefix(&chunk, count)?;
        with alloc = alloc { bytes.try_extend_from_slice(data) }.map_err(io::Error::other)?;
    }
}

/// A clean EOF is possible only between requests. Once a header starts, require the
/// complete pkt-line sequence, including the final flush.
pub(crate) fn read_pkt_request<'a>(r: &mut impl Read, alloc: Alloc<'a>) -> io::Result<Option<Scratch<'a, u8>>> {
    let mut out = Scratch::new_in(alloc);
    let mut first = [0u8; 1];
    match r.read_exact(&mut first) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(None),
        Err(e) => return Err(e),
    }
    let mut tail = [0u8; 3];
    r.read_exact(&mut tail)?;
    let [a] = first;
    let [b, c, d] = tail;
    let mut hdr = [a, b, c, d];
    loop {
        if !hdr.iter().all(u8::is_ascii_hexdigit) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid pkt-line header"));
        }
        let hex = core::str::from_utf8(&hdr).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        let len = usize::from_str_radix(hex, 16).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        if len == 3 || len > blaze_git_fetch::pkt::MOST + 4 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid pkt-line length"));
        }
        bound_transfer(out.len(), len.max(4))?;
        with alloc = alloc { out.try_extend_from_slice(&hdr) }.map_err(io::Error::other)?;
        if len == 0 {
            return Ok(Some(out));
        }
        if len > 4 {
            append_exact(r, len - 4, &mut out, alloc)?;
        }
        r.read_exact(&mut hdr)?;
    }
}

/// Parsed remote repository URL (`https://`, `http://`, `git@host:path`, `ssh://`, `github:o/r`).
pub(crate) enum RemoteUrl {
    Http(HttpTarget),
    Ssh(SshTarget),
}

pub(crate) struct HttpTarget {
    pub tls: bool,
    pub host: String,
    pub port: u16,
    pub base_path: String,
    creds: Option<Credential>,
}

impl HttpTarget {
    pub(crate) fn authority(&self) -> String {
        let default_port = if self.tls { 443 } else { 80 };
        if self.port == default_port {
            self.host.clone()
        } else {
            format!("{}:{}", self.host, self.port)
        }
    }

    pub(crate) fn socket_addr(&self) -> String {
        format!("{}:{}", self.host, self.port)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SshTarget {
    /// `user@host` or `host` passed to `ssh`.
    pub destination: String,
    pub port: Option<u16>,
    /// Repository path passed to `git-upload-pack` / `git-receive-pack` (e.g. `owner/repo.git`).
    pub repo_path: String,
}

/// Parses `https://`, `http://`, `ssh://`, SCP-style `git@host:path`, or `github:owner/repo`.
pub(crate) fn parse_remote_url(raw: &str) -> io::Result<RemoteUrl> {
    let trimmed = raw.trim();
    if let Some(slug) = trimmed.strip_prefix("github:") {
        let clean = slug.trim_start_matches('/').trim_end_matches('/');
        let base_path = if clean.ends_with(".git") {
            format!("/{clean}")
        } else {
            format!("/{clean}.git")
        };
        SafeUrl::parse(&base_path).map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
        return Ok(RemoteUrl::Http(HttpTarget {
            tls: true,
            host: "github.com".to_owned(),
            port: 443,
            base_path,
            creds: None,
        }));
    }

    if trimmed.starts_with("https://") || trimmed.starts_with("http://") {
        let url = SafeUrl::parse(raw).map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
        let (scheme, rest) = url.as_str().split_once("://")
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "missing HTTP scheme"))?;
        return Ok(RemoteUrl::Http(parse_http_target(rest, scheme == "https")?));
    }
    if let Some(rest) = trimmed.strip_prefix("ssh://") {
        let (auth_host, path_part) = rest.split_once('/').ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "invalid ssh:// URL")
        })?;
        let (destination, port) = match auth_host.rsplit_once(':') {
            Some((h, p_str)) => match p_str.parse::<u16>() {
                Ok(p) => (h.to_owned(), Some(p)),
                Err(_) => (auth_host.to_owned(), None),
            },
            None => (auth_host.to_owned(), None),
        };
        let repo_path = path_part.trim_start_matches('/').to_owned();
        return Ok(RemoteUrl::Ssh(SshTarget { destination, port, repo_path }));
    }

    // SCP-style SSH URL: `git@github.com:owner/repo.git`
    if let Some((dest, path)) = trimmed.split_once(':') {
        if !trimmed.contains("://") && dest.contains('@') && !dest.contains('/') && !path.is_empty() {
            return Ok(RemoteUrl::Ssh(SshTarget {
                destination: dest.to_owned(),
                port: None,
                repo_path: path.to_owned(),
            }));
        }
    }

    Err(io::Error::new(
        io::ErrorKind::InvalidInput,
        "unsupported remote URL (expected https://, http://, git@host:org/repo.git, ssh://, or github:org/repo)",
    ))
}

/// Returns `true` if `s` looks like a direct remote URL rather than a configured remote name.
pub(crate) fn looks_like_remote_url(s: &str) -> bool {
    s.starts_with("https://")
        || s.starts_with("http://")
        || s.starts_with("ssh://")
        || s.starts_with("github:")
        || (!s.contains("://") && s.contains('@') && s.contains(':'))
}

/// Keep userinfo and query tokens out of progress messages and verbose listings.
pub(crate) fn remote_label(url: &str) -> std::borrow::Cow<'_, str> {
    use std::borrow::Cow;
    let public = url.trim().split(['?', '#']).next().unwrap_or_default();
    let Some((scheme, rest)) = public.split_once("://") else { return Cow::Borrowed(public) };
    let (authority, path) = rest.split_once('/').unwrap_or((rest, ""));
    let host = authority.rsplit_once('@').map_or(authority, |(_, host)| host);
    if path.is_empty() {
        Cow::Owned(format!("{scheme}://{host}"))
    } else {
        Cow::Owned(format!("{scheme}://{host}/{path}"))
    }
}

/// Derives a default destination folder name from a clone URL (e.g. `https://github.com/org/foo.git` -> `foo`).
pub(crate) fn default_clone_dir_name(url: &str) -> String {
    let label = remote_label(url);
    let trimmed = label.trim().trim_end_matches('/');
    let tail = trimmed
        .rsplit(['/', ':'])
        .next()
        .unwrap_or("repo")
        .strip_suffix(".git")
        .unwrap_or_else(|| trimmed.rsplit(['/', ':']).next().unwrap_or("repo"));
    if tail.is_empty() { "repo".to_owned() } else { tail.to_owned() }
}

fn parse_http_target(rest: &str, tls: bool) -> io::Result<HttpTarget> {
    let boundary = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let (Some(authority_raw), Some(path_raw)) = (rest.get(..boundary), rest.get(boundary..)) else {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid HTTP path boundary"));
    };
    if path_raw.starts_with(['?', '#']) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "missing HTTP repository path"));
    }
    let (creds, host_port) = match authority_raw.rsplit_once('@') {
        Some((user_info, hp)) => (Some(credential(user_info.to_owned())), hp),
        None => (None, authority_raw),
    };
    let default_port = if tls { 443 } else { 80 };
    let (host, port) = match host_port.rsplit_once(':') {
        Some((h, p_str)) if !h.contains(']') => match p_str.parse::<u16>() {
            Ok(p) => (h.to_owned(), p),
            Err(_) => (host_port.to_owned(), default_port),
        },
        Some(_) | None => (host_port.to_owned(), default_port),
    };
    if host.is_empty() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "empty HTTP host in URL"));
    }
    let base_path = path_raw.trim_end_matches('/').to_owned();
    Ok(HttpTarget { tls, host, port, base_path, creds })
}

// ---------------------------------------------------------------------------
// Cached TLS 1.3 ClientConfig (ALPN h2 + http/1.1) & GitHub credential lookup
// ---------------------------------------------------------------------------

/// Flat-slab OS root certificate store implementing [`blaze_tls::RootStore`].
struct OsRootStore {
    der_bytes: Vec<u8>,
    ranges: Vec<(usize, usize)>,
}

impl OsRootStore {
    fn empty() -> Self {
        Self { der_bytes: Vec::new(), ranges: Vec::new() }
    }

    fn add_der(&mut self, der: &[u8]) -> Result<(), X509Error> {
        let _validated = parse_trust_anchor(der)?;
        let start = self.der_bytes.len();
        self.der_bytes.extend_from_slice(der);
        let end = self.der_bytes.len();
        self.ranges.push((start, end));
        Ok(())
    }

    fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }
}

impl RootStore for OsRootStore {
    fn anchor_count(&self) -> usize {
        self.ranges.len()
    }

    fn anchor(&self, index: usize) -> Option<TrustAnchor<'_>> {
        let &(start, end) = self.ranges.get(index)?;
        parse_trust_anchor(self.der_bytes.get(start..end)?).ok()
    }
}

struct BlazeTlsConfig {
    client: TlsClientConfig,
    roots: OsRootStore,
}

/// Blocking `io::Read` + `io::Write` adapter driving native sans-IO [`TlsClientConnection`] over
/// a [`TcpStream`] with zero third-party TLS dependencies.
struct BlazeTlsStream {
    tls: TlsClientConnection,
    cfg: Arc<BlazeTlsConfig>,
    sock: TcpStream,
    peer_close_notify: bool,
    unread_wire: Vec<u8>,
    unread_pos: usize,
}

impl BlazeTlsStream {
    fn connect(cfg: Arc<BlazeTlsConfig>, host: &str, sock: TcpStream) -> io::Result<Self> {
        let server_name = ServerName::try_from_str(host).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidInput, format!("invalid TLS host `{host}`: {e}"))
        })?;
        let mut seed = [0u8; 64];
        blaze_sys::fill_os_random(&mut seed)
            .map_err(|e| io::Error::other(format!("OS random for TLS handshake: {e}")))?;
        let now_unix_secs = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|e| io::Error::other(format!("system clock before Unix epoch: {e}")))?
            .as_secs();
        let tls = TlsClientConnection::new(
            &cfg.client,
            server_name,
            ClientEntropy::from_seed(seed),
            now_unix_secs,
        )
        .map_err(|e| io::Error::other(format!("blaze-tls client: {e}")))?;
        let mut stream = Self {
            tls,
            cfg,
            sock,
            peer_close_notify: false,
            unread_wire: Vec::new(),
            unread_pos: 0,
        };
        stream.complete_handshake()?;
        Ok(stream)
    }

    fn flush_tls_out(&mut self) -> io::Result<()> {
        while self.tls.wants_write() {
            let pending = self.tls.pending_write_bytes();
            let n = self.sock.write(pending)?;
            if n == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "TCP socket closed while writing TLS bytes",
                ));
            }
            self.tls.consume_write_bytes(n);
        }
        Ok(())
    }

    fn pump_buffered_tls(&mut self) -> io::Result<bool> {
        let mut progressed = false;
        while self.unread_pos < self.unread_wire.len() {
            let pending = self.unread_wire.get(self.unread_pos..).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "invalid TLS input offset")
            })?;
            let taken = self
                .tls
                .read_tls(pending)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("blaze-tls: {e}")))?;
            if taken == 0 {
                break;
            }
            if taken > pending.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "TLS consumed beyond input buffer"));
            }
            self.unread_pos += taken;
            progressed = true;
            if self.unread_pos == self.unread_wire.len() {
                self.unread_wire.clear();
                self.unread_pos = 0;
            }
            let state = self
                .tls
                .process_new_packets(&self.cfg.roots)
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("blaze-tls: {e}")))?;
            self.flush_tls_out()?;
            if state.peer_has_closed() {
                self.peer_close_notify = true;
                return Ok(true);
            }
            if state.plaintext_bytes_to_read() > 0 {
                return Ok(true);
            }
        }
        let state = self
            .tls
            .process_new_packets(&self.cfg.roots)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("blaze-tls: {e}")))?;
        self.flush_tls_out()?;
        if state.peer_has_closed() {
            self.peer_close_notify = true;
            return Ok(true);
        }
        Ok(progressed || state.plaintext_bytes_to_read() > 0)
    }

    fn read_and_process(&mut self) -> io::Result<bool> {
        if self.pump_buffered_tls()? {
            return Ok(true);
        }
        let mut wire = [0u8; 16_384];
        let n = self.sock.read(&mut wire)?;
        if n == 0 {
            if self.peer_close_notify {
                return Ok(false);
            }
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "TCP EOF received before TLS close_notify",
            ));
        }
        if self.unread_pos > 0 && self.unread_pos < self.unread_wire.len() {
            self.unread_wire.drain(..self.unread_pos);
            self.unread_pos = 0;
        }
        if self.unread_wire.len().saturating_add(n) > 64 << 10 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "TLS input backlog exceeds 64 KiB"));
        }
        self.unread_wire.extend_from_slice(io_prefix(&wire, n)?);
        if !self.pump_buffered_tls()? && self.unread_pos < self.unread_wire.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "TLS input buffer stalled"));
        }
        Ok(true)
    }

    fn complete_handshake(&mut self) -> io::Result<()> {
        self.flush_tls_out()?;
        while self.tls.is_handshaking() {
            if !self.read_and_process()? || self.peer_close_notify {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "EOF during TLS 1.3 handshake",
                ));
            }
        }
        self.flush_tls_out()
    }

    fn alpn_protocol(&self) -> Option<&[u8]> {
        self.tls.negotiated_alpn()
    }
}

impl Read for BlazeTlsStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        loop {
            let n = self.tls.read_plaintext(buf);
            if n > 0 {
                return Ok(n);
            }
            if self.peer_close_notify {
                return Ok(0);
            }
            self.flush_tls_out()?;
            if !self.read_and_process()? {
                let tail = self.tls.read_plaintext(buf);
                return Ok(tail);
            }
        }
    }
}

impl Write for BlazeTlsStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        self.flush_tls_out()?;
        let written = self
            .tls
            .write_plaintext(buf)
            .map_err(|e| io::Error::other(format!("blaze-tls write: {e}")))?;
        // Plaintext is now encrypted into out_wire; retry EINTR or defer flush rather than
        // returning an error that would cause `write_all` to duplicate plaintext.
        match self.flush_tls_out() {
            Ok(()) => Ok(written),
            Err(e) if e.kind() == io::ErrorKind::Interrupted && written > 0 => Ok(written),
            Err(e) => Err(e),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        self.flush_tls_out()?;
        self.sock.flush()
    }
}

/// The process's native `blaze-tls` client config, built once from the OS trust store.
fn tls_client_config(alloc: Alloc<'_>) -> io::Result<Arc<BlazeTlsConfig>> {
    static CONFIG: OnceLock<Arc<BlazeTlsConfig>> = OnceLock::new();
    if let Some(cfg) = CONFIG.get() {
        return Ok(Arc::clone(cfg));
    }
    let cert_file = std::env::var_os("SSL_CERT_FILE");
    let cert_dir = std::env::var_os("SSL_CERT_DIR");
    let places = TrustPlaces {
        cert_file: cert_file.as_deref(),
        cert_dir: cert_dir.as_deref(),
    };
    let trust_roots = load_system_trust_roots(places, alloc)
        .map_err(|e| io::Error::other(format!("blaze_core::trust::system: {e}")))?;
    let mut roots = OsRootStore::empty();
    let mut last_err: Option<(usize, X509Error)> = None;
    for (index, der) in trust_roots.each().enumerate() {
        if let Err(source) = roots.add_der(der) {
            last_err = Some((index, source));
        }
    }
    if roots.is_empty() {
        if let Some((index, source)) = last_err {
            return Err(BgitError::RootCertificate { index, source }.into());
        }
        return Err(io::Error::new(
            io::ErrorKind::NotFound,
            "no OS root CA certificates found for TLS",
        ));
    }
    let mut client = TlsClientConfig::new();
    if !client.alpn.push(b"h2") || !client.alpn.push(b"http/1.1") {
        return Err(io::Error::other("TLS ALPN configuration rejected"));
    }
    Ok(Arc::clone(CONFIG.get_or_init(|| Arc::new(BlazeTlsConfig { client, roots }))))
}

// Secret wipes the inline owner. Its guard wipes the heap allocation before releasing it.
type WipedText = ScopeGuard<String, fn(String)>;
type Credential = Secret<WipedText>;

fn wiped_text(value: String) -> WipedText {
    fn wipe(value: String) {
        zeroize_slice_volatile(&mut value.into_bytes());
    }
    let cleanup: fn(String) = wipe;
    ScopeGuard::new(value, cleanup)
}

fn credential(value: String) -> Credential {
    Secret::new(wiped_text(value))
}

fn encode_basic_auth(user: &str, pass: &str, alloc: Alloc<'_>) -> Credential {
    let raw = credential(format!("{user}:{pass}"));
    let encoded = raw.expose_with(|value| BASE64_STD.encode_in(value.as_bytes(), alloc));
    let header = credential(format!("Basic {}", encoded.as_str()));
    zeroize_slice_volatile(encoded.into_bytes().as_mut_slice());
    header
}

fn encode_user_info(info: &Credential, alloc: Alloc<'_>) -> Credential {
    info.expose_with(|text| {
        let (user, pass) = text.split_once(':').unwrap_or((text.as_str(), ""));
        encode_basic_auth(user, pass, alloc)
    })
}

/// Resolves credentials for `target` without touching external `git`:
/// 1. Embedded URL `user:token@`
/// 2. `GITHUB_TOKEN` / `GH_TOKEN` env var (for `github.com`)
/// 3. `~/.git-credentials`
/// 4. `~/.config/gh/hosts.yml` (`oauth_token:` for `github.com`)
/// A credential file that does not exist is "no credentials there"; one that exists but cannot be
/// read is an error naming it.
fn read_credential_file(path: &Path) -> io::Result<Option<WipedText>> {
    match fs::read_to_string(path) {
        Ok(raw) => Ok(Some(wiped_text(raw))),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(fs_err(FsOp::ReadCredentials, path)(e)),
    }
}

fn resolve_initial_auth(target: &HttpTarget, alloc: Alloc<'_>) -> io::Result<Option<Credential>> {
    if let Some(info) = &target.creds {
        return Ok(Some(encode_user_info(info, alloc)));
    }
    let is_github = target.tls && target.port == 443 && target.host.eq_ignore_ascii_case("github.com");
    if is_github {
        if let Ok(tok) = std::env::var("GITHUB_TOKEN").or_else(|_| std::env::var("GH_TOKEN")) {
            let tok = wiped_text(tok);
            if !tok.trim().is_empty() {
                return Ok(Some(encode_basic_auth("x-access-token", tok.trim(), alloc)));
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME").map(PathBuf::from) {
        if let Some(raw) = read_credential_file(&home.join(".git-credentials"))? {
            for line in raw.lines() {
                let line = line.trim();
                if line.is_empty() || line.starts_with('#') {
                    continue;
                }
                // Lines for other schemes (ssh, a typo) are not credentials for this target,
                // as in git's credential-store; only an `http(s)://` line for this host matches.
                if let Ok(RemoteUrl::Http(cred_t)) = parse_remote_url(line) {
                    if cred_t.tls == target.tls && cred_t.port == target.port
                        && cred_t.host.eq_ignore_ascii_case(&target.host)
                    {
                        if let Some(info) = cred_t.creds {
                            return Ok(Some(encode_user_info(&info, alloc)));
                        }
                    }
                }
            }
        }
        if is_github {
            let gh_hosts = home.join(".config/gh/hosts.yml");
            if let Some(raw) = read_credential_file(&gh_hosts)? {
                let mut in_github = false;
                for line in raw.lines() {
                    let trimmed = line.trim();
                    if !line.starts_with(' ') && !line.starts_with('\t') && trimmed.ends_with(':') {
                        in_github = trimmed == "github.com:";
                        continue;
                    }
                    if in_github {
                        if let Some(rest) = trimmed.strip_prefix("oauth_token:") {
                            let tok = rest.trim().trim_matches('"').trim_matches('\'');
                            if !tok.is_empty() {
                                return Ok(Some(encode_basic_auth("x-access-token", tok, alloc)));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(None)
}

/// On HTTP 401 from `github.com`, queries `gh auth token` (reads macOS Keychain token if user is
/// signed into `gh`). `Ok(None)`: not GitHub, `gh` not installed, or `gh` has no token (it exits
/// non-zero). Any other failure to run `gh` is an error.
fn resolve_gh_cli_auth(target: &HttpTarget, alloc: Alloc<'_>) -> io::Result<Option<Credential>> {
    if !target.tls || target.port != 443 || !target.host.eq_ignore_ascii_case("github.com") {
        return Ok(None);
    }
    let out = match Command::new("gh")
        .args(["auth", "token"])
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .output()
    {
        Ok(out) => out,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(io::Error::new(e.kind(), format!("run `gh auth token`: {e}"))),
    };
    let bytes = ScopeGuard::new(out.stdout, |mut bytes| zeroize_slice_volatile(&mut bytes));
    if !out.status.success() {
        return Ok(None);
    }
    let tok = core::str::from_utf8(&bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?.trim();
    Ok(if tok.is_empty() {
        None
    } else {
        Some(encode_basic_auth("x-access-token", tok, alloc))
    })
}

// ---------------------------------------------------------------------------
// Persistent Smart HTTP/2 (blaze-h2) + TLS 1.3 + HTTP/1.1 Keep-Alive Session
// ---------------------------------------------------------------------------

struct HttpReply<'a> {
    status: u16,
    location: Option<String>,
    content_encoding: Option<String>,
    body: Scratch<'a, u8>,
}

enum LiveConn<'a> {
    H2 {
        tls: BlazeTlsStream,
        h2: H2Conn<'a>,
        epoch: StdInstant,
    },
    H1Tls(BlazeTlsStream),
    H1Plain(TcpStream),
}

/// Whether a request may be sent again on a fresh connection when the reused keep-alive
/// connection it went out on fails. The caller declares it; the transport never guesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Replay {
    /// The server changes nothing on this request (`GET /info/refs`, `POST /git-upload-pack`):
    /// sending it twice is the same as sending it once.
    Idempotent,
    /// The request changes the remote (`POST /git-receive-pack`): it is sent at most once, and a
    /// broken connection is the caller's error.
    Never,
}

/// Persistent Smart HTTP client session reusing ONE TCP + TLS 1.3 + HTTP/2 connection across
/// the entire Git Protocol v2 handshake (`info/refs` → `ls-refs` → `fetch` / `receive-pack`).
pub(crate) struct SmartHttpSession<'a> {
    pub target: HttpTarget,
    auth: Option<Credential>,
    tried_gh_cli_auth: bool,
    conn: Option<LiveConn<'a>>,
    negotiated_proto: &'static str,
    /// Requests sent again on a fresh connection after a reused one failed (see [`Replay`]).
    /// Shown in the command's summary line so a flaky remote is visible, never hidden.
    reconnects: u32,
    /// Holds the HTTP/2 connection's buffers, gzip output and auth encoding for this session.
    alloc: Alloc<'a>,
}

impl<'a> SmartHttpSession<'a> {
    pub(crate) fn new(target: HttpTarget, alloc: Alloc<'a>) -> io::Result<Self> {
        let auth = resolve_initial_auth(&target, alloc)?;
        let negotiated_proto = if target.tls { "https" } else { "http/1.1" };
        Ok(SmartHttpSession {
            target,
            auth,
            tried_gh_cli_auth: false,
            conn: None,
            negotiated_proto,
            reconnects: 0,
            alloc,
        })
    }

    pub(crate) fn proto_label(&self) -> &'static str {
        self.negotiated_proto
    }

    /// How many requests were replayed on a fresh connection (only [`Replay::Idempotent`] ones).
    pub(crate) fn reconnects(&self) -> u32 {
        self.reconnects
    }

    fn ensure_connected(&mut self) -> io::Result<()> {
        if self.conn.is_some() {
            return Ok(());
        }
        let peer = self.target.socket_addr();
        let mut connection = Err(io::Error::new(io::ErrorKind::AddrNotAvailable, format!("no address for {peer}")));
        for addr in peer.to_socket_addrs()? {
            connection = TcpStream::connect_timeout(&addr, SOCKET_TIMEOUT);
            if connection.is_ok() {
                break;
            }
        }
        let tcp = connection?;
        let socket_err = |op: SocketOp| {
            let peer = peer.clone();
            move |source: io::Error| io::Error::from(BgitError::Socket { op, peer, source })
        };
        tcp.set_nodelay(true).map_err(socket_err(SocketOp::SetNoDelay))?;
        // The timeouts bound every read and write below; a socket without them could hang forever.
        tcp.set_read_timeout(Some(SOCKET_TIMEOUT))
            .map_err(socket_err(SocketOp::SetReadTimeout))?;
        tcp.set_write_timeout(Some(SOCKET_TIMEOUT))
            .map_err(socket_err(SocketOp::SetWriteTimeout))?;

        if !self.target.tls {
            self.negotiated_proto = "http/1.1";
            self.conn = Some(LiveConn::H1Plain(tcp));
            return Ok(());
        }

        let cfg = tls_client_config(self.alloc)?;
        let tls = BlazeTlsStream::connect(cfg, &self.target.host, tcp)?;
        let alpn_h2 = tls.alpn_protocol() == Some(b"h2".as_slice());
        if alpn_h2 {
            let limits = H2Limits {
                stream_window: 16 << 20,
                conn_window: 32 << 20,
                frame_size: 64 << 10,
                out_buffer: 4 << 20,
                ..H2Limits::DEFAULT
            };
            let h2 = H2Conn::client(limits, H2Instant::ZERO, self.alloc)
                .map_err(|e| io::Error::other(format!("blaze-h2 init: {e}")))?;
            self.negotiated_proto = "h2+tls1.3";
            self.conn = Some(LiveConn::H2 { tls, h2, epoch: StdInstant::now() });
        } else {
            self.negotiated_proto = "http/1.1+tls";
            self.conn = Some(LiveConn::H1Tls(tls));
        }
        Ok(())
    }

    /// Executes one HTTP request, following redirects and asking `gh auth token` once on a 401.
    /// `replay` says whether the request may be sent again when the reused connection it went
    /// out on fails (see [`Replay`]).
    pub(crate) fn exchange(
        &mut self,
        method: &str,
        suffix_path_and_query: &str,
        content_type: Option<&str>,
        git_v2: bool,
        body: &[u8],
        replay: Replay,
    ) -> io::Result<Scratch<'a, u8>> {
        let mut redirects = 0u8;
        loop {
            let full_path = format!("{}{}", self.target.base_path, suffix_path_and_query);
            let reply = self.exchange_once(method, &full_path, content_type, git_v2, body, replay)?;
            match reply.status {
                200 => {
                    if reply
                        .content_encoding
                        .as_deref()
                        .is_some_and(|e| e.eq_ignore_ascii_case("gzip"))
                    {
                        let mut inflated = OwnVec::new_in(self.alloc);
                        let limits = DeflateLimits {
                            most_out: 512 << 20,
                            most_ratio: 1024,
                            most_header: 64 << 10,
                        };
                        gunzip(&reply.body, limits, self.alloc, &mut inflated)
                            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("gzip decode: {e}")))?;
                        let mut decoded = Scratch::new_in(self.alloc);
                        with alloc = self.alloc { decoded.try_extend_from_slice(inflated.as_slice()) }
                            .map_err(io::Error::other)?;
                        return Ok(decoded);
                    }
                    return Ok(reply.body);
                }
                301 | 302 | 303 | 307 | 308 if redirects < 5 => {
                    redirects += 1;
                    let loc = reply.location.ok_or_else(|| {
                        io::Error::new(io::ErrorKind::InvalidData, "HTTP redirect missing Location header")
                    })?;
                    if let RemoteUrl::Http(mut next_target) = parse_remote_url(&loc)? {
                        // Strip the suffix from redirected full URL to get the new `base_path`.
                        if let Some(stripped) = next_target.base_path.strip_suffix(suffix_path_and_query) {
                            next_target.base_path = stripped.to_owned();
                        } else if let Some((suffix, _)) = suffix_path_and_query.split_once('?') {
                            if let Some(stripped) = next_target.base_path.strip_suffix(suffix) {
                                next_target.base_path = stripped.to_owned();
                            }
                        }
                        if next_target.host != self.target.host
                            || next_target.port != self.target.port
                            || next_target.tls != self.target.tls
                        {
                            self.conn = None;
                            self.auth = resolve_initial_auth(&next_target, self.alloc)?;
                        }
                        self.target = next_target;
                    } else {
                        return Err(io::Error::other("unsupported non-HTTP redirect target"));
                    }
                }
                401 if !self.tried_gh_cli_auth => {
                    self.tried_gh_cli_auth = true;
                    if let Some(gh_auth) = resolve_gh_cli_auth(&self.target, self.alloc)? {
                        self.auth = Some(gh_auth);
                        continue;
                    }
                    return Err(io::Error::new(
                        io::ErrorKind::PermissionDenied,
                        format!(
                            "HTTP 401 Unauthorized from {} (set GITHUB_TOKEN / GH_TOKEN or sign in with `gh auth login`)",
                            self.target.host
                        ),
                    ));
                }
                status => {
                    // Include up to three continuation bytes before applying the display budget.
                    let text = String::from_utf8_lossy(io_prefix(&reply.body, reply.body.len().min(203))?);
                    let snippet = truncate_utf8(&text, 200);
                    return Err(io::Error::other(format!(
                        "HTTP {status} from {}{}: {}",
                        self.target.authority(),
                        remote_label(&full_path),
                        snippet.trim()
                    )));
                }
            }
        }
    }

    fn exchange_once(
        &mut self,
        method: &str,
        full_path: &str,
        content_type: Option<&str>,
        git_v2: bool,
        body: &[u8],
        replay: Replay,
    ) -> io::Result<HttpReply<'a>> {
        let was_reused = self.conn.is_some();
        let first = self.send_once(method, full_path, content_type, git_v2, body);
        let err = match first {
            Ok(reply) => return Ok(reply),
            Err(e) => e,
        };
        // A keep-alive connection the server closed while idle fails the next request on it. Only
        // a request declared idempotent goes out again, once, on a fresh connection, and the
        // replay is counted (`reconnects`, shown in the command's summary). A fresh connection's
        // failure, or a non-idempotent request's, is the caller's error.
        if !(was_reused && replay == Replay::Idempotent) {
            return Err(err);
        }
        self.reconnects = self.reconnects.checked_add(1)
            .ok_or_else(|| io::Error::other("HTTP reconnect count overflow"))?;
        self.send_once(method, full_path, content_type, git_v2, body).map_err(|again| {
            io::Error::new(
                again.kind(),
                format!(
                    "{method} {} on {}: failed on the reused connection ({err}) and again on a fresh one: {again}",
                    remote_label(full_path),
                    self.target.authority()
                ),
            )
        })
    }

    /// Sends one request on the live connection (connecting first if there is none). The
    /// connection is dropped after an error or when the server does not keep it alive.
    fn send_once(
        &mut self,
        method: &str,
        full_path: &str,
        content_type: Option<&str>,
        git_v2: bool,
        body: &[u8],
    ) -> io::Result<HttpReply<'a>> {
        self.ensure_connected()?;
        {
            let authority = self.target.authority();
            let Some(conn) = self.conn.as_mut() else {
                return Err(io::Error::other("bgit http: no connection after connecting"));
            };
            let mut send = |auth_hdr: Option<&str>| match &mut *conn {
                LiveConn::H2 { tls, h2, epoch } => h2_exchange(
                    self.alloc,
                    tls,
                    h2,
                    *epoch,
                    method,
                    &authority,
                    full_path,
                    content_type,
                    git_v2,
                    auth_hdr,
                    body,
                ),
                LiveConn::H1Tls(tls) => h1_exchange(
                    self.alloc,
                    tls,
                    method,
                    &authority,
                    full_path,
                    content_type,
                    git_v2,
                    auth_hdr,
                    body,
                ),
                LiveConn::H1Plain(tcp) => h1_exchange(
                    self.alloc,
                    tcp,
                    method,
                    &authority,
                    full_path,
                    content_type,
                    git_v2,
                    auth_hdr,
                    body,
                ),
            };
            let res = match &self.auth {
                Some(auth) => auth.expose_with(|text| send(Some(text.as_str()))),
                None => send(None),
            };
            match res {
                Ok((reply, keep_alive)) => {
                    if !keep_alive {
                        self.conn = None;
                    }
                    Ok(reply)
                }
                Err(e) => {
                    self.conn = None;
                    Err(e)
                }
            }
        }
    }
}

/// The socket's peer address for an error message; an unknown peer says why it is unknown.
fn peer_label(sock: &TcpStream) -> String {
    match sock.peer_addr() {
        Ok(addr) => addr.to_string(),
        Err(e) => format!("<peer unknown: {e}>"),
    }
}

fn h2_exchange<'a>(
    alloc: Alloc<'a>,
    tls: &mut BlazeTlsStream,
    h2: &mut H2Conn<'_>,
    epoch: StdInstant,
    method: &str,
    authority: &str,
    full_path: &str,
    content_type: Option<&str>,
    git_v2: bool,
    auth: Option<&str>,
    body: &[u8],
) -> io::Result<(HttpReply<'a>, bool)> {
    let mut fields = Scratch::with_capacity_in(6, alloc);
    fields.push_in(H2Field::new(b"user-agent", b"git/2.47.0 blaze-git/1"));
    fields.push_in(H2Field::new(b"accept", b"*/*"));
    fields.push_in(H2Field::new(b"accept-encoding", b"gzip"));
    if git_v2 {
        fields.push_in(H2Field::new(b"git-protocol", b"version=2"));
    }
    if let Some(ct) = content_type {
        fields.push_in(H2Field::new(b"content-type", ct.as_bytes()));
    }
    if let Some(a) = auth {
        fields.push_in(H2Field::sensitive(b"authorization", a.as_bytes()));
    }

    let head = H2RequestHead {
        method: method.as_bytes(),
        scheme: Some(b"https"),
        authority: Some(authority.as_bytes()),
        path: Some(full_path.as_bytes()),
        fields: fields.as_slice(),
    };
    let end_on_head = body.is_empty();
    let stream_id = h2
        .request(&head, end_on_head)
        .map_err(|e| io::Error::other(format!("h2 request: {e}")))?;

    let mut sent = 0usize;
    let mut status = 0u16;
    let mut location: Option<String> = None;
    let mut content_encoding: Option<String> = None;
    let mut resp_body = Scratch::new_in(alloc);
    let mut stream_done = false;
    let mut keep_alive = true;
    let mut tx_buf = [0u8; 32_768];
    let mut rx_buf = [0u8; 65_536];
    let mut data_buf = [0u8; 65_536];

    while !stream_done {
        // 1. Feed remaining request body chunks within flow-control window.
        let sent_before = sent;
        while sent < body.len() {
            let remaining = body.get(sent..).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "invalid HTTP/2 request offset")
            })?;
            let chunk = io_prefix(remaining, remaining.len().min(65_536))?;
            let is_last = chunk.len() == remaining.len();
            let n = h2
                .send_body(stream_id, chunk, is_last)
                .map_err(|e| io::Error::other(format!("h2 send_body: {e}")))?;
            if n == 0 {
                break;
            }
            if n > chunk.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "HTTP/2 consumed beyond request chunk"));
            }
            sent += n;
        }

        // 2. Flush all pending outbound HTTP/2 frames over TLS 1.3.
        loop {
            let n = h2.transmit(&mut tx_buf);
            if n == 0 {
                break;
            }
            tls.write_all(io_prefix(&tx_buf, n)?)?;
        }
        tls.flush()?;
        // Filling the local output buffer can stop send_body before the peer's
        // flow-control credit runs out. Retry after draining it before waiting on input.
        if sent > sent_before && sent < body.len() {
            continue;
        }

        // 3. Read incoming TLS bytes and feed into `blaze-h2`.
        let n_read = tls.read(&mut rx_buf)?;
        if n_read == 0 {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "TLS peer closed HTTP/2 stream before response completed",
            ));
        }
        let now = H2Instant::from_nanos(u64::try_from(epoch.elapsed().as_nanos()).unwrap_or(u64::MAX));
        h2.received(io_prefix(&rx_buf, n_read)?, now)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("h2 received: {e}")))?;

        // 4. Drain all HTTP/2 events and stream body bytes (emitting WINDOW_UPDATEs!).
        while let Some(ev) = h2.poll_event() {
            match ev {
                H2Event::Headers { stream, fields: hdrs, end } if stream == stream_id => {
                    for i in 0..hdrs.len() {
                        if let Some(f) = hdrs.get(i) {
                            if f.name == b":status" {
                                status = core::str::from_utf8(f.value)
                                    .ok()
                                    .and_then(|s| s.parse::<u16>().ok())
                                    .ok_or_else(|| {
                                        io::Error::new(
                                            io::ErrorKind::InvalidData,
                                            format!(
                                                "HTTP/2 :status `{}` from {authority} is not a status code",
                                                String::from_utf8_lossy(f.value)
                                            ),
                                        )
                                    })?;
                            } else if f.name == b"location" {
                                location = Some(String::from_utf8_lossy(f.value).into_owned());
                            } else if f.name == b"content-encoding" {
                                content_encoding = Some(String::from_utf8_lossy(f.value).into_owned());
                            }
                        }
                    }
                    if end {
                        stream_done = true;
                    }
                }
                H2Event::Data { stream } if stream == stream_id => {
                    while h2.stream_state(stream_id).is_some() {
                        let r = h2
                            .read(stream_id, &mut data_buf)
                            .map_err(|e| io::Error::other(format!("h2 read: {e}")))?;
                        if r == 0 {
                            break;
                        }
                        bound_transfer(resp_body.len(), r)?;
                        let bytes = io_prefix(&data_buf, r)?;
                        with alloc = alloc { resp_body.try_extend_from_slice(bytes) }.map_err(io::Error::other)?;
                    }
                }
                H2Event::End { stream } if stream == stream_id => {
                    while h2.stream_state(stream_id).is_some() {
                        let r = h2
                            .read(stream_id, &mut data_buf)
                            .map_err(|e| io::Error::other(format!("h2 read end: {e}")))?;
                        if r == 0 {
                            break;
                        }
                        bound_transfer(resp_body.len(), r)?;
                        let bytes = io_prefix(&data_buf, r)?;
                        with alloc = alloc { resp_body.try_extend_from_slice(bytes) }.map_err(io::Error::other)?;
                    }
                    stream_done = true;
                }
                H2Event::Reset { stream, code, .. } if stream == stream_id => {
                    return Err(io::Error::other(format!("HTTP/2 stream reset: {code:?}")));
                }
                H2Event::GoAway { .. } => {
                    keep_alive = false;
                }
                H2Event::Settings(_)
                | H2Event::SettingsAcked
                | H2Event::Headers { .. }
                | H2Event::Data { .. }
                | H2Event::End { .. }
                | H2Event::Reset { .. }
                | H2Event::Writable { .. }
                | H2Event::Pong { .. } => {}
            }
        }
    }

    // Flush any final SETTINGS ACK / WINDOW_UPDATE frames. A peer that never gets them may stall
    // the next request on this connection, so a failed write is the request's error (and the
    // caller drops the connection), not a silently half-acknowledged session.
    loop {
        let n = h2.transmit(&mut tx_buf);
        if n == 0 {
            break;
        }
        if let Err(source) = tls.write_all(io_prefix(&tx_buf, n)?) {
            let peer = peer_label(&tls.sock);
            return Err(BgitError::Socket { op: SocketOp::WriteH2Frames, peer, source }.into());
        }
    }
    if let Err(source) = tls.flush() {
        let peer = peer_label(&tls.sock);
        return Err(BgitError::Socket { op: SocketOp::FlushH2Frames, peer, source }.into());
    }

    Ok((
        HttpReply { status, location, content_encoding, body: resp_body },
        keep_alive && !h2.is_done(),
    ))
}

fn h1_exchange<'a, S: Read + Write>(
    alloc: Alloc<'a>,
    stream: &mut S,
    method: &str,
    authority: &str,
    full_path: &str,
    content_type: Option<&str>,
    git_v2: bool,
    auth: Option<&str>,
    body: &[u8],
) -> io::Result<(HttpReply<'a>, bool)> {
    let mut req = ScopeGuard::new(Vec::with_capacity(320), |mut bytes| zeroize_slice_volatile(&mut bytes));
    write!(
        req,
        "{method} {full_path} HTTP/1.1\r\nHost: {authority}\r\nUser-Agent: git/2.47.0 blaze-git/1\r\nAccept: */*\r\nAccept-Encoding: gzip\r\nConnection: keep-alive\r\n"
    )?;
    if git_v2 {
        req.extend_from_slice(b"Git-Protocol: version=2\r\n");
    }
    if let Some(ct) = content_type {
        write!(req, "Content-Type: {ct}\r\n")?;
    }
    if !body.is_empty() || method == "POST" {
        write!(req, "Content-Length: {}\r\n", body.len())?;
    }
    if let Some(a) = auth {
        // Reserve through the final CRLF before copying the secret. Growth would
        // otherwise release an unwiped previous allocation.
        req.try_reserve(a.len().saturating_add(b"Authorization: \r\n\r\n".len()))
            .map_err(io::Error::other)?;
        write!(req, "Authorization: {a}\r\n")?;
    }
    req.extend_from_slice(b"\r\n");
    stream.write_all(&req)?;
    stream.write_all(body)?;
    stream.flush()?;

    // Read response header byte-by-byte until `\r\n\r\n` so we never over-read a keep-alive next response.
    let mut hdr_buf = Scratch::with_capacity_in(512, alloc);
    let mut b = [0u8; 1];
    let headers = loop {
        let n = stream.read(&mut b)?;
        if n == 0 {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "EOF reading HTTP/1.1 headers"));
        }
        let [byte] = b;
        hdr_buf.push_in(byte);
        if hdr_buf.len() > 64 * 1024 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "HTTP/1.1 headers exceed 64 KiB"));
        }
        if let Some(headers) = hdr_buf.strip_suffix(b"\r\n\r\n") {
            break headers;
        }
    };

    let head = core::str::from_utf8(headers)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("non-utf8 HTTP/1.1 headers: {e}")))?;
    let status_line = head.lines().next().unwrap_or("");
    let status = status_line
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, format!("bad status line: {status_line}")))?
        .parse::<u16>()
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("bad status line: {status_line}: {e}")))?;

    let mut content_length: Option<usize> = None;
    let mut is_chunked = false;
    let mut close_conn = false;
    let mut location: Option<String> = None;
    let mut content_encoding: Option<String> = None;

    for line in head.lines().skip(1) {
        if let Some((k, v)) = line.split_once(':') {
            let kl = k.trim().to_ascii_lowercase();
            let vt = v.trim();
            match kl.as_str() {
                "content-length" => {
                    let len = vt.parse::<usize>()
                        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("bad Content-Length: {e}")))?;
                    if content_length.is_some_and(|prev| prev != len) {
                        return Err(io::Error::new(io::ErrorKind::InvalidData, "conflicting Content-Length"));
                    }
                    content_length = Some(len);
                }
                "transfer-encoding" => {
                    if is_chunked || !vt.eq_ignore_ascii_case("chunked") {
                        return Err(io::Error::new(io::ErrorKind::InvalidData, "unsupported Transfer-Encoding"));
                    }
                    is_chunked = true;
                }
                "connection" => {
                    if vt.eq_ignore_ascii_case("close") {
                        close_conn = true;
                    }
                }
                "location" => location = Some(vt.to_owned()),
                "content-encoding" => content_encoding = Some(vt.to_owned()),
                _ => {}
            }
        }
    }

    let resp_body = if is_chunked {
        if content_length.is_some() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "chunked response with Content-Length"));
        }
        read_chunked_body(stream, alloc)?
    } else if let Some(len) = content_length {
        let mut buf = Scratch::new_in(alloc);
        append_exact(stream, len, &mut buf, alloc)?;
        buf
    } else {
        close_conn = true;
        read_transfer(stream, alloc)?
    };

    Ok((
        HttpReply { status, location, content_encoding, body: resp_body },
        !close_conn,
    ))
}

// Grow only as bytes arrive, even when the declared length is within budget.
fn append_exact<'a>(r: &mut impl Read, n: usize, out: &mut Scratch<'a, u8>, alloc: Alloc<'a>) -> io::Result<()> {
    let end = bound_transfer(out.len(), n)?;
    while out.len() < end {
        let start = out.len();
        let next = start.saturating_add(64 << 10).min(end);
        with alloc = alloc { out.try_resize(next, 0) }.map_err(io::Error::other)?;
        let chunk = out.as_mut_slice().get_mut(start..).ok_or_else(transfer_limit)?;
        r.read_exact(chunk)?;
    }
    Ok(())
}

pub(crate) fn read_chunked_body<'a, R: Read>(r: &mut R, alloc: Alloc<'a>) -> io::Result<Scratch<'a, u8>> {
    let mut out = Scratch::new_in(alloc);
    let mut line = Scratch::new_in(alloc);
    let mut b = [0u8; 1];
    let mut trailers = false;
    let mut trailer_bytes = 0usize;
    loop {
        line.clear();
        let size_line = loop {
            r.read_exact(&mut b)?;
            let [byte] = b;
            with alloc = alloc { line.try_push(byte) }.map_err(|failure| io::Error::other(failure.why))?;
            if line.len() + trailer_bytes > 64 << 10 {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "HTTP chunk header or trailers exceed 64 KiB"));
            }
            if let Some(contents) = line.strip_suffix(b"\r\n") {
                break contents;
            }
        };
        if trailers {
            if size_line.is_empty() {
                break;
            }
            trailer_bytes += line.len();
            continue;
        }
        let len_s = core::str::from_utf8(size_line)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("bad chunk len utf8: {e}")))?;
        let hex = match len_s.split_once(';') {
            Some((size, _)) => size.trim_end_matches([' ', '\t']),
            None => len_s,
        };
        if !hex.as_bytes().iter().all(u8::is_ascii_hexdigit) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid HTTP chunk size"));
        }
        let n = usize::from_str_radix(hex, 16)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("bad chunk hex: {e}")))?;
        if n == 0 {
            trailers = true;
            continue;
        }
        append_exact(r, n, &mut out, alloc)?;
        let mut crlf = [0u8; 2];
        r.read_exact(&mut crlf)?;
        if crlf != *b"\r\n" {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "missing CRLF after HTTP chunk"));
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Native SSH Protocol v2 Session (`git@github.com:org/repo.git` & `ssh://...`)
// ---------------------------------------------------------------------------

/// Single persistent SSH stdio session speaking Git Protocol v2 (`GIT_PROTOCOL=version=2`).
pub(crate) struct SshSession {
    child: Child,
    stdout: ChildStdout,
}

impl SshSession {
    pub(crate) fn connect(target: &SshTarget, service: &str, git_v2: bool) -> io::Result<Self> {
        let mut cmd = Command::new("ssh");
        cmd.args(["-o", "ConnectTimeout=60", "-o", "ServerAliveInterval=30", "-o", "ServerAliveCountMax=2"]);
        if git_v2 {
            cmd.env("GIT_PROTOCOL", "version=2");
            cmd.args(["-o", "SendEnv=GIT_PROTOCOL"]);
        }
        if let Some(port) = target.port {
            cmd.args(["-p", &port.to_string()]);
        }
        let escaped_path = target.repo_path.replace('\'', "'\\''");
        let remote_cmd = format!("{service} '{escaped_path}'");
        cmd.arg(&target.destination)
            .arg(remote_cmd)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit());
        let mut child = cmd.spawn().map_err(|e| {
            io::Error::other(format!("failed to spawn ssh to {}: {e}", target.destination))
        })?;
        let Some(stdout) = child.stdout.take() else {
            drop(child.stdin.take());
            child.wait()?;
            return Err(io::Error::new(io::ErrorKind::BrokenPipe, "SSH stdout was not piped"));
        };
        Ok(SshSession { child, stdout })
    }

    /// Reads raw Git pkt-line stream until `0000` flush (preserving `0001` delim & `0002` end).
    pub(crate) fn read_pkt_until_flush<'a>(&mut self, alloc: Alloc<'a>) -> io::Result<Scratch<'a, u8>> {
        read_pkt_request(&mut self.stdout, alloc)?.ok_or_else(|| {
            io::Error::new(io::ErrorKind::UnexpectedEof, "SSH closed before pkt-line response")
        })
    }

    pub(crate) fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        let stdin = self.child.stdin.as_mut().ok_or_else(|| {
            io::Error::new(io::ErrorKind::BrokenPipe, "SSH input already closed")
        })?;
        stdin.write_all(bytes)?;
        stdin.flush()
    }

    pub(crate) fn read_to_end<'a>(&mut self, alloc: Alloc<'a>) -> io::Result<Scratch<'a, u8>> {
        // receive-pack waits for the last request byte before reporting ref status.
        drop(self.child.stdin.take());
        read_transfer(&mut self.stdout, alloc)
    }

    /// Gracefully terminates the Protocol v2 SSH session with a final flush packet.
    pub(crate) fn finish(mut self, send_flush: bool) -> io::Result<()> {
        // The flush-pkt tells the remote we are done. If ssh already exited the write fails with
        // a broken pipe; the exit status below is then the real cause, so both are reported.
        let sent = if send_flush {
            self.write_all(b"0000")
        } else {
            Ok(())
        };
        drop(self.child.stdin.take());
        drop(self.stdout);
        let status = self.child.wait()?;
        match (status.success(), sent) {
            (true, Ok(())) => Ok(()),
            (true, Err(e)) => Err(io::Error::new(e.kind(), format!("ssh: send final flush-pkt: {e}"))),
            (false, Ok(())) => Err(io::Error::other(format!("ssh exited with {status}"))),
            (false, Err(e)) => Err(io::Error::other(format!(
                "ssh exited with {status} (sending the final flush-pkt failed: {e})"
            ))),
        }
    }
}
