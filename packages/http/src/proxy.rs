//! Proxies, sans-IO: which proxy a connection to an origin goes through ([`Proxies`], read from
//! the variables curl and cargo read by [`Proxies::from_vars`]), and the handshake that opens a
//! tunnel through one to the origin ([`Handshake`]): HTTP `CONNECT` (RFC 9110 section 9.3.6),
//! SOCKS5 (RFC 1928, with RFC 1929's user and password) and SOCKS4 and 4a. A plain `http`
//! request through an HTTP proxy needs no tunnel: it is sent to the proxy in absolute form (RFC
//! 9112 section 3.2.2), as curl sends it ([`crate::Client`] does that).
//!
//! # What is read
//!
//! As curl reads it, with cargo's `http.proxy` over it:
//!
//! - `CARGO_HTTP_PROXY`, set, is every request's proxy; set and empty, none is (cargo's way to
//!   turn the inherited ones off). `no_proxy` still holds.
//! - Otherwise `https_proxy`, then `HTTPS_PROXY`, for an `https` origin; `http_proxy`, then
//!   `HTTP_PROXY`, for an `http` one; `all_proxy`, then `ALL_PROXY`, for either when its own is
//!   not set. The lower-case name wins; an empty value is not set.
//! - Under CGI (`REQUEST_METHOD` set) `HTTP_PROXY` is the request's `Proxy` header, not
//!   configuration (httpoxy), so only `http_proxy` is read; on Windows, where names are
//!   case-insensitive and `http_proxy` is that same variable, neither is. curl reads no
//!   `HTTP_PROXY` at all; it is read here outside CGI, as cargo's and most clients read it.
//! - `no_proxy`, then `NO_PROXY`: names, addresses and CIDR ranges, split by commas or spaces,
//!   asked directly. A name is itself and its subdomains (a leading `.` or `*.` says the same).
//!   Names and individual addresses may specify a port (bracket IPv6 before a port).
//!   `*` is every origin.
//!
//! The variables come in through the caller's `get` ([`Proxies::from_vars`]), which lends each
//! value as a [`Var`]: the core never reads the environment (crate::proxy_env, the driver, does).
//!
//! A proxy is `[scheme://][user[:password]@]host[:port]`: `http` when no scheme is said, the
//! port curl's 1080 when none is, the user and password percent-decoded.
//!
//! # What is refused
//!
//! Each naming the variable and never its value, which may hold a password ([`ProxyError`],
//! its reason a [`ProxyWhy`]): a variable that is not Unicode, a value that is not an address,
//! a scheme curl does not know, an `https://` proxy (TLS to the proxy itself, which this client
//! does not speak), a password for SOCKS4 (which has none), a SOCKS5 user or password past 255
//! bytes, and a `NO_PROXY` range that does not parse. None is dropped for going direct: a proxy
//! named is a proxy used. Each trimmed variable, including the entire bypass list, is
//! limited to the client's HTTP head budget (64 KiB) before copying or decoding.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;
// Spelled whole: the address type only, no IO; the `sans-io-core` lint reads a grouped `net::`
// as a bare (std's) head.
use core::net::IpAddr;

use blaze_own::{AllocFailure, SharedAlloc, String};
use blaze_url::{HostPort, HostPortWhy};

use crate::Scratch;

/// A proxy's port when its address names none: curl's.
pub const DEFAULT_PORT: u16 = 1080;

/// How a proxy is spoken to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProxyKind {
    /// `http://`, or no scheme: `CONNECT` for an `https` origin, absolute form for an `http` one.
    Http,
    /// `socks5h://` (`remote_dns`: the proxy resolves the origin's name), or `socks5://` (the
    /// name is resolved here and the proxy given an address).
    Socks5 { remote_dns: bool },
    /// `socks4a://` (`remote_dns`), or `socks4://` (resolved here, to an IPv4 address).
    Socks4 { remote_dns: bool },
}

impl ProxyKind {
    /// Its scheme, as a message says it.
    pub fn scheme(self) -> &'static str {
        match self {
            ProxyKind::Http => "http",
            ProxyKind::Socks5 { remote_dns: true } => "socks5h",
            ProxyKind::Socks5 { remote_dns: false } => "socks5",
            ProxyKind::Socks4 { remote_dns: true } => "socks4a",
            ProxyKind::Socks4 { remote_dns: false } => "socks4",
        }
    }

    /// Whether the origin's name is resolved here, not by the proxy.
    fn local_dns(self) -> bool {
        matches!(
            self,
            ProxyKind::Socks5 { remote_dns: false } | ProxyKind::Socks4 { remote_dns: false }
        )
    }
}

/// A proxy's user and password, percent-decoded. Never in a message or a `Debug`.
#[derive(Clone, PartialEq, Eq)]
pub struct Credentials<'a> {
    pub user: String<SharedAlloc<'a>>,
    /// `None` when the address said none (`user@host`).
    pub password: Option<String<SharedAlloc<'a>>>,
}

impl Credentials<'_> {
    fn check_socks4(&self) -> Result<(), ProxyWhy> {
        if self.password.is_some() {
            return Err(ProxyWhy::Socks4Password);
        }
        // A NUL would terminate USERID early and turn the suffix into the SOCKS4a host.
        if self.user.as_bytes().contains(&0) {
            return Err(ProxyWhy::Socks4Nul);
        }
        Ok(())
    }

    /// `Proxy-Authorization`'s value, in `alloc`: `Basic` with `user:password` (RFC 7617).
    pub fn basic<'b>(&self, alloc: SharedAlloc<'b>) -> Result<String<SharedAlloc<'b>>, TunnelWhy> {
        let password = self.password.as_deref().unwrap_or_default();
        let size = self.user.len().saturating_add(password.len()).saturating_add(1);
        let encoded = blaze_base64::STANDARD.encoded_len(size).ok_or(TunnelWhy::BudgetExceeded)?;
        let total = encoded.saturating_add(b"Basic ".len());
        check_budget(total)?;
        // RFC 7617 splits at the first colon, including one decoded from %3A.
        if self.user.contains(':') {
            return Err(TunnelWhy::Credentials(ProxyWhy::BasicUserColon));
        }
        if self.user.bytes().chain(password.bytes()).any(|byte| byte.is_ascii_control()) {
            return Err(TunnelWhy::Credentials(ProxyWhy::BasicControl));
        }
        let mut pair = Scratch::new(alloc);
        pair.try_reserve(size).map_err(TunnelWhy::Alloc)?;
        pair.try_extend_from_slice(self.user.as_bytes()).map_err(TunnelWhy::Alloc)?;
        pair.try_push(b':').map_err(TunnelWhy::Alloc)?;
        pair.try_extend_from_slice(password.as_bytes()).map_err(TunnelWhy::Alloc)?;
        // Reserve the exact encoded size before the infallible encoder runs.
        let mut value = String::try_with_capacity_in(total, alloc).map_err(TunnelWhy::Alloc)?;
        value.try_push_str("Basic ").map_err(TunnelWhy::Alloc)?;
        blaze_base64::STANDARD.encode_append(pair.as_slice(), &mut value);
        Ok(value)
    }
}

/// A proxy: how it is spoken to, where it is, and who asks.
#[derive(Clone, PartialEq, Eq)]
pub struct Proxy<'a> {
    pub kind: ProxyKind,
    /// As the socket takes it: an IPv6 address without its brackets.
    pub host: String<SharedAlloc<'a>>,
    pub port: u16,
    pub auth: Option<Credentials<'a>>,
}

impl Proxy<'_> {
    fn try_clone_in<'b>(&self, alloc: SharedAlloc<'b>) -> Result<Proxy<'b>, AllocFailure> {
        Ok(Proxy {
            kind: self.kind,
            host: self.host.try_clone_in(alloc)?,
            port: self.port,
            auth: match &self.auth {
                Some(auth) => Some(Credentials {
                    user: auth.user.try_clone_in(alloc)?,
                    password: auth.password.as_ref().map(|p| p.try_clone_in(alloc)).transpose()?,
                }),
                None => None,
            },
        })
    }

    /// A caller can supply a proxy directly, bypassing the variable reader. Bound its
    /// owned fields before cloning it or encoding the authorization field.
    pub(crate) fn check_size(&self) -> Result<(), TunnelWhy> {
        check_budget(self.host.len())?;
        let _ = tunnel_host(&self.host, self.port)?;
        if let Some(auth) = &self.auth {
            let password = auth.password.as_deref().unwrap_or_default();
            let pair = auth.user.len().saturating_add(password.len()).saturating_add(1);
            match self.kind {
                ProxyKind::Http => {
                    let encoded = blaze_base64::STANDARD.encoded_len(pair).ok_or(TunnelWhy::BudgetExceeded)?;
                    check_budget(encoded.saturating_add(b"Basic ".len()))?;
                }
                ProxyKind::Socks4 { .. } => {
                    check_budget(pair)?;
                    auth.check_socks4().map_err(TunnelWhy::Credentials)?;
                }
                ProxyKind::Socks5 { .. } => {
                    if auth.user.len() > 255 || password.len() > 255 {
                        return Err(TunnelWhy::Socks5UserTooLong);
                    }
                }
            }
        }
        Ok(())
    }

    /// `host:port`, an IPv6 host in brackets, in `alloc`: how a message names it.
    pub fn at<'b>(&self, alloc: SharedAlloc<'b>) -> Result<String<SharedAlloc<'b>>, TunnelWhy> {
        let _ = tunnel_host(&self.host, self.port)?;
        authority(&self.host, self.port, alloc)
    }
}

/// The credentials left out: a `Config`'s `Debug` must not print a password.
impl fmt::Debug for Proxy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Proxy")
            .field("kind", &self.kind)
            .field("host", &tunnel_host(&self.host, self.port).map(|_| self.host.as_str()).unwrap_or("<invalid>"))
            .field("port", &self.port)
            .field("auth", &self.auth.as_ref().map(|_| "<redacted>"))
            .finish()
    }
}

/// A variable's value as the environment holds it: its text, or that it is not Unicode. Lent
/// by the driver for one call of the callback [`Proxies::from_vars`] hands it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Var<'v> {
    Text(&'v str),
    NotUnicode,
}

impl fmt::Debug for Var<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Var::Text(_) => "Text(<redacted>)",
            Var::NotUnicode => "NotUnicode",
        })
    }
}

/// The proxies a client's connections go through, by the origin's scheme, and the origins
/// that go direct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proxies<'a> {
    /// For `http://` origins.
    pub http: Option<Proxy<'a>>,
    /// For `https://` origins.
    pub https: Option<Proxy<'a>>,
    pub no_proxy: NoProxy<'a>,
}

impl<'a> Proxies<'a> {
    /// No proxy: every connection direct. Nothing is allocated in `alloc` until a `no_proxy`
    /// list is read into it.
    pub fn none(alloc: SharedAlloc<'a>) -> Proxies<'a> {
        Proxies { http: None, https: None, no_proxy: NoProxy::new(alloc) }
    }

    /// The proxy a connection to `host` (an IPv6 address without its brackets), over `https`
    /// or plain `http`, goes through on the scheme's default port.
    pub fn of(&self, https: bool, host: &str) -> Option<&Proxy<'a>> {
        self.of_port(https, host, if https { 443 } else { 80 })
    }

    pub(crate) fn of_port(&self, https: bool, host: &str, port: u16) -> Option<&Proxy<'a>> {
        let proxy = if https { self.https.as_ref() } else { self.http.as_ref() }?;
        (!self.no_proxy.matches_port(host, Some(port))).then_some(proxy)
    }

    /// The proxies the variables `get` reads name, as curl and cargo read them (the module's
    /// documentation), held in `alloc`. `get(name, put)` calls `put` once with the variable's
    /// value, `None` when it is not set. `windows`: variable names are case-insensitive, so
    /// `http_proxy` is CGI's `HTTP_PROXY` too.
    pub fn from_vars(
        get: impl Fn(&str, &mut dyn FnMut(Option<Var<'_>>)),
        windows: bool,
        alloc: SharedAlloc<'a>,
    ) -> Result<Proxies<'a>, ProxyError> {
        let read = |var: &'static str| -> Result<Option<String<SharedAlloc<'a>>>, ProxyError> {
            let mut got: Result<Option<String<SharedAlloc<'a>>>, ProxyError> = Ok(None);
            get(var, &mut |value: Option<Var<'_>>| {
                got = match value {
                    None => Ok(None),
                    Some(Var::NotUnicode) => Err(ProxyError { var, why: ProxyWhy::NotUnicode }),
                    // One per proxy variable set, read once as a client is made.
                    Some(Var::Text(text)) => {
                        let value = text.trim();
                        if within_budget(value.len()) {
                            String::try_from_str_in(value, alloc).map(Some)
                                .map_err(|why| ProxyError { var, why: ProxyWhy::Alloc(why) })
                        } else {
                            Err(ProxyError { var, why: ProxyWhy::ValueTooLong })
                        }
                    }
                };
            });
            got
        };
        let first = |vars: &[&'static str]| -> Result<Option<(&'static str, String<SharedAlloc<'a>>)>, ProxyError> {
            for &var in vars {
                if let Some(value) = read(var)?.filter(|it| !it.is_empty()) {
                    return Ok(Some((var, value)));
                }
            }
            Ok(None)
        };
        let no_proxy = match first(&["no_proxy", "NO_PROXY"])? {
            Some((var, value)) => NoProxy::parse(var, &value, alloc)?,
            None => NoProxy::new(alloc),
        };
        // Its presence, empty or not, is what counts: empty turns the inherited ones off.
        if let Some(cargo) = read("CARGO_HTTP_PROXY")? {
            if cargo.is_empty() {
                return Ok(Proxies { http: None, https: None, no_proxy });
            }
            let proxy = parse_proxy("CARGO_HTTP_PROXY", &cargo, alloc)?;
            // The one proxy, for each scheme, once as a client is made.
            let http = proxy.try_clone_in(alloc)
                .map_err(|why| ProxyError { var: "CARGO_HTTP_PROXY", why: ProxyWhy::Alloc(why) })?;
            return Ok(Proxies { http: Some(http), https: Some(proxy), no_proxy });
        }
        let mut cgi = false;
        get("REQUEST_METHOD", &mut |value: Option<Var<'_>>| cgi = value.is_some());
        let http_vars: &[&'static str] = match (cgi, windows) {
            (false, true | false) => &["http_proxy", "HTTP_PROXY"],
            (true, false) => &["http_proxy"],
            (true, true) => &[],
        };
        let all = first(&["all_proxy", "ALL_PROXY"])?;
        let http = first(http_vars)?;
        let https = first(&["https_proxy", "HTTPS_PROXY"])?;
        let parse = |said: Option<&(&'static str, String<SharedAlloc<'a>>)>| match said {
            Some((var, value)) => parse_proxy(*var, value, alloc).map(Some),
            None => Ok(None),
        };
        Ok(Proxies {
            http: parse(http.as_ref().or(all.as_ref()))?,
            https: parse(https.as_ref().or(all.as_ref()))?,
            no_proxy,
        })
    }
}

/// The origins asked directly (`no_proxy`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoProxy<'a> {
    /// `*`: every origin.
    all: bool,
    entries: crate::Scratch<'a, (Bypass<'a>, Option<u16>)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Bypass<'a> {
    /// A name and its subdomains, in lower case, with no leading or trailing dot.
    Name(String<SharedAlloc<'a>>),
    /// The addresses whose first `bits` are `net`'s: an address alone is all of its bits.
    Range { net: IpAddr, bits: u8 },
}

impl<'a> NoProxy<'a> {
    /// None: every origin through its proxy. Allocates nothing.
    fn new(alloc: SharedAlloc<'a>) -> NoProxy<'a> {
        NoProxy { all: false, entries: crate::Scratch::new(alloc) }
    }

    /// `value`, as `var` said it, its names in `alloc`.
    fn parse(var: &'static str, value: &str, alloc: SharedAlloc<'a>) -> Result<NoProxy<'a>, ProxyError> {
        let mut no = NoProxy::new(alloc);
        // The entry's place in the list, counting from 1, for a message that never quotes it.
        let mut nth = 0usize;
        for entry in value.split(|c: char| c == ',' || c.is_ascii_whitespace()) {
            let entry = entry.trim();
            if entry.is_empty() {
                continue;
            }
            nth = nth.saturating_add(1);
            if entry == "*" {
                no.all = true;
                continue;
            }
            // Never split the final group of an unbracketed IPv6 address off as a port.
            let invalid = |why| ProxyError { var, why: ProxyWhy::HostPort(why) };
            let (entry, port) = match entry.rsplit_once(':') {
                Some((host, digits)) if !host.contains(':') || host.ends_with(']') => {
                    let port = digits.parse::<u16>().map_err(|_| invalid(HostPortWhy::BadPort))?;
                    if port == 0 || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
                        return Err(invalid(HostPortWhy::BadPort));
                    }
                    (host, Some(port))
                }
                Some(_) | None => (entry, None),
            };
            let bare = entry.strip_prefix('[').and_then(|it| it.strip_suffix(']')).unwrap_or(entry);
            let bypass = if let Some((net, bits)) = bare.split_once('/') {
                if port.is_some() {
                    return Err(ProxyError { var, why: ProxyWhy::NotRange { nth } });
                }
                let net = net.strip_prefix('[').and_then(|it| it.strip_suffix(']')).unwrap_or(net);
                let (Ok(net), Ok(bits)) = (net.parse::<IpAddr>(), bits.parse::<u8>()) else {
                    return Err(ProxyError { var, why: ProxyWhy::NotRange { nth } });
                };
                let most = if net.is_ipv4() { 32 } else { 128 };
                if bits > most {
                    return Err(ProxyError { var, why: ProxyWhy::RangeBits { nth, most } });
                }
                Bypass::Range { net, bits }
            } else if let Ok(address) = bare.strip_suffix('.').unwrap_or(bare).parse::<IpAddr>() {
                Bypass::Range { net: address, bits: if address.is_ipv4() { 32 } else { 128 } }
            } else {
                let name = entry.strip_prefix("*.").or_else(|| entry.strip_prefix('.')).unwrap_or(entry);
                let name = name.strip_suffix('.').unwrap_or(name);
                HostPort::new(name, port.unwrap_or(80)).map_err(|e| invalid(e.why))?;
                // One per `no_proxy` name, read once as a client is made.
                let mut lower = String::try_from_str_in(name, alloc)
                    .map_err(|why| ProxyError { var, why: ProxyWhy::Alloc(why) })?;
                lower.make_ascii_lowercase();
                Bypass::Name(lower)
            };
            no.entries.try_push((bypass, port)).map_err(|why| ProxyError { var, why: ProxyWhy::Alloc(why) })?;
        }
        Ok(no)
    }

    /// Whether `host` is asked directly. A port-specific rule requires an explicit port.
    pub fn matches(&self, host: &str) -> bool {
        if let Ok(at) = HostPort::parse(host) {
            return self.matches_port(at.host(), Some(at.port()));
        }
        self.matches_port(host, None)
    }

    fn matches_port(&self, host: &str, port: Option<u16>) -> bool {
        if self.all {
            return true;
        }
        let host = host.strip_prefix('[').and_then(|it| it.strip_suffix(']')).unwrap_or(host);
        let host = host.strip_suffix('.').unwrap_or(host);
        let address = host.parse::<IpAddr>();
        self.entries.as_slice().iter().any(|(entry, required)| {
            if required.is_some() && *required != port {
                return false;
            }
            match (entry, &address) {
                (Bypass::Range { net, bits }, Ok(address)) => within(*address, *net, *bits),
                (Bypass::Range { .. }, Err(_)) | (Bypass::Name(_), Ok(_)) => false,
                (Bypass::Name(name), Err(_)) => {
                    host.eq_ignore_ascii_case(name)
                        || host.len().checked_sub(name.len()).is_some_and(|start| {
                            host.as_bytes().get(..start).is_some_and(|prefix| prefix.ends_with(b"."))
                                && host.get(start..).is_some_and(|suffix| suffix.eq_ignore_ascii_case(name))
                        })
                }
            }
        })
    }
}

/// Whether `address`'s first `bits` are `net`'s, both of one family.
fn within(address: IpAddr, net: IpAddr, bits: u8) -> bool {
    match (address, net) {
        (IpAddr::V4(address), IpAddr::V4(net)) => {
            (u32::from(address) ^ u32::from(net)).leading_zeros() >= u32::from(bits)
        }
        (IpAddr::V6(address), IpAddr::V6(net)) => {
            (u128::from(address) ^ u128::from(net)).leading_zeros() >= u32::from(bits)
        }
        (IpAddr::V4(_), IpAddr::V6(_)) | (IpAddr::V6(_), IpAddr::V4(_)) => false,
    }
}

/// A proxy variable that can't be used: `var` names it, and `why` never holds its value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProxyError {
    pub var: &'static str,
    pub why: ProxyWhy,
}

/// Why a proxy variable can't be used; none quotes its value, which may hold a password.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProxyWhy {
    /// Storage for proxy configuration was refused.
    Alloc(AllocFailure),
    /// The trimmed variable exceeds the client head budget.
    ValueTooLong,
    /// Its value is not Unicode.
    NotUnicode,
    /// The `no_proxy` entry `nth` (counting from 1) has a `/` and is no address range.
    NotRange { nth: usize },
    /// The `no_proxy` entry `nth` names more bits than the `most` of its address.
    RangeBits { nth: usize, most: u8 },
    /// An `https://` proxy: TLS to the proxy itself.
    HttpsProxy,
    /// A scheme that is none of http, socks4, socks4a, socks5 and socks5h.
    Scheme,
    /// No host after the scheme and the user part.
    NoHost,
    /// The host and port are no [`HostPort`]: why.
    HostPort(HostPortWhy),
    /// The user or password is not UTF-8 once percent-decoded.
    NotUtf8(core::str::Utf8Error),
    /// A colon in an HTTP Basic user would change the password boundary.
    BasicUserColon,
    /// HTTP Basic credentials cannot contain control bytes.
    BasicControl,
    /// A password for SOCKS4, which has none.
    Socks4Password,
    /// A user with a NUL in it, which SOCKS4 can't send.
    Socks4Nul,
    /// A user or password past the 255 bytes SOCKS5 can send.
    Socks5TooLong,
}

impl fmt::Display for ProxyWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProxyWhy::Alloc(why) => write!(f, "proxy configuration: {why}"),
            ProxyWhy::ValueTooLong => write!(f, "its value exceeds {} bytes", crate::client::ANSWER.most_head),
            ProxyWhy::NotUnicode => f.write_str("it is not Unicode"),
            ProxyWhy::NotRange { nth } => write!(f, "its entry {nth} is no address range (address/bits)"),
            ProxyWhy::RangeBits { nth, most } => {
                write!(f, "its entry {nth} has more than the {most} bits of its address")
            }
            ProxyWhy::HttpsProxy => f.write_str(
                "an https:// proxy (TLS to the proxy itself) is not one this client speaks: name it http://",
            ),
            ProxyWhy::Scheme => f.write_str("its scheme is no proxy scheme (http, socks4, socks4a, socks5 or socks5h)"),
            ProxyWhy::NoHost => f.write_str("it names no host"),
            ProxyWhy::HostPort(why) => write!(f, "its host and port {}", why.says()),
            ProxyWhy::NotUtf8(why) => write!(f, "its percent-decoded user or password is not UTF-8: {why}"),
            ProxyWhy::BasicUserColon => f.write_str("the HTTP proxy user contains a colon"),
            ProxyWhy::BasicControl => f.write_str("the HTTP proxy user or password contains a control byte"),
            ProxyWhy::Socks4Password => f.write_str(
                "SOCKS4 has no password, only a user: name it socks5:// or socks5h:// for a user and password",
            ),
            ProxyWhy::Socks4Nul => f.write_str("its user has a NUL in it, which SOCKS4 can't send"),
            ProxyWhy::Socks5TooLong => f.write_str("its user or password is past the 255 bytes SOCKS5 can send"),
        }
    }
}

impl fmt::Display for ProxyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the proxy variable {}: {}", self.var, self.why)
    }
}

impl core::error::Error for ProxyError {}

/// `value`, the proxy `var` names (the module's documentation), its host and credentials in
/// `alloc`.
fn parse_proxy<'a>(var: &'static str, value: &str, alloc: SharedAlloc<'a>) -> Result<Proxy<'a>, ProxyError> {
    let refuse = |why: ProxyWhy| ProxyError { var, why };
    let (scheme, rest) = match value.split_once("://") {
        Some((scheme, rest)) => (scheme, rest),
        None => ("http", value),
    };
    let kind = if scheme.eq_ignore_ascii_case("http") {
        ProxyKind::Http
    } else if scheme.eq_ignore_ascii_case("socks5h") {
        ProxyKind::Socks5 { remote_dns: true }
    } else if scheme.eq_ignore_ascii_case("socks5") {
        ProxyKind::Socks5 { remote_dns: false }
    } else if scheme.eq_ignore_ascii_case("socks4a") {
        ProxyKind::Socks4 { remote_dns: true }
    } else if scheme.eq_ignore_ascii_case("socks4") {
        ProxyKind::Socks4 { remote_dns: false }
    } else if scheme.eq_ignore_ascii_case("https") {
        return Err(refuse(ProxyWhy::HttpsProxy));
    } else {
        return Err(refuse(ProxyWhy::Scheme));
    };
    // `[user[:password]@]host[:port]`, a path, query or fragment after it dropped as curl
    // drops them. The messages never quote the value: it may hold a password.
    let rest = rest.split(['/', '?', '#']).next().unwrap_or_default();
    let (userinfo, at) = match rest.rsplit_once('@') {
        Some((userinfo, at)) => (Some(userinfo), at),
        None => (None, rest),
    };
    if at.is_empty() {
        return Err(refuse(ProxyWhy::NoHost));
    }
    // A port said (`:80`) is kept as said; none is curl's.
    let checked = match HostPort::parse(at) {
        Err(e) if e.why == HostPortWhy::NoPort => HostPort::new(at, DEFAULT_PORT),
        parsed @ (Ok(_) | Err(_)) => parsed,
    };
    let checked = checked.map_err(|e| refuse(ProxyWhy::HostPort(e.why)))?;
    // One per proxy variable set, the host the driver resolves (an IPv6 one bare).
    let bare = checked.host().strip_prefix('[').and_then(|it| it.strip_suffix(']')).unwrap_or(checked.host());
    let host = String::try_from_str_in(bare, alloc).map_err(|why| refuse(ProxyWhy::Alloc(why)))?;
    let port = checked.port();
    let decode = |part: &str| percent_decoded(part, alloc).map_err(refuse);
    let (user, password) = match userinfo.map(|it| it.split_once(':').map_or((it, None), |(user, password)| (user, Some(password)))) {
        Some((user, None)) => (decode(user)?, None),
        Some((user, Some(password))) => (decode(user)?, Some(decode(password)?)),
        None => (String::new_in(alloc), None),
    };
    let auth = (!user.is_empty() || password.is_some()).then_some(Credentials { user, password });
    if let Some(auth) = &auth {
        match kind {
            ProxyKind::Socks4 { .. } => auth.check_socks4().map_err(refuse)?,
            ProxyKind::Socks5 { .. }
                if auth.user.len() > 255
                    || auth.password.as_ref().is_some_and(|it| it.len() > 255) =>
            {
                return Err(refuse(ProxyWhy::Socks5TooLong));
            }
            ProxyKind::Http | ProxyKind::Socks5 { .. } => {}
        }
    }
    Ok(Proxy { kind, host, port, auth })
}

/// `part` with each `%XX` (two hex digits) made the byte it names, a `%` not so followed kept
/// as it is (as the WHATWG URL standard decodes), in `alloc`; an error for invalid UTF-8.
fn percent_decoded<'a>(part: &str, alloc: SharedAlloc<'a>) -> Result<String<SharedAlloc<'a>>, ProxyWhy> {
    if !part.contains('%') {
        return String::try_from_str_in(part, alloc).map_err(ProxyWhy::Alloc);
    }
    let mut bytes = part.as_bytes();
    // One per proxy credential, read once as a client is made.
    let mut out = Scratch::new(alloc);
    out.try_reserve(part.len()).map_err(ProxyWhy::Alloc)?;
    while let Some((&byte, tail)) = bytes.split_first() {
        if let [b'%', a, b, rest @ ..] = bytes {
            if let (Some(high), Some(low)) = (blaze_hex::nibble(*a), blaze_hex::nibble(*b)) {
                out.try_push((high << 4) | low).map_err(ProxyWhy::Alloc)?;
                bytes = rest;
                continue;
            }
        }
        out.try_push(byte).map_err(ProxyWhy::Alloc)?;
        bytes = tail;
    }
    let text = core::str::from_utf8(out.as_slice()).map_err(ProxyWhy::NotUtf8)?;
    String::try_from_str_in(text, alloc).map_err(ProxyWhy::Alloc)
}

/// Validate a socket host before using it in an authority or a diagnostic.
fn tunnel_host(host: &str, port: u16) -> Result<Option<IpAddr>, TunnelWhy> {
    match host.parse::<IpAddr>() {
        Ok(ip) if port != 0 => Ok(Some(ip)),
        Err(_) if !host.contains(['[', ']'])
            && HostPort::new(host.strip_suffix('.').unwrap_or(host), port).is_ok() => Ok(None),
        Ok(_) | Err(_) => Err(TunnelWhy::ConnectAnswer(blaze_h1::Error {
            at: 0,
            why: blaze_h1::Why::Host,
        })),
    }
}

/// `host:port`, an IPv6 host in brackets, in `alloc`.
fn authority<'b>(host: &str, port: u16, alloc: SharedAlloc<'b>) -> Result<String<SharedAlloc<'b>>, TunnelWhy> {
    use core::fmt::Write;
    // At most two brackets, a colon and five decimal digits.
    let mut out = String::try_with_capacity_in(host.len().saturating_add(8), alloc).map_err(TunnelWhy::Alloc)?;
    if host.contains(':') {
        write!(&mut out, "[{host}]:{port}")
    } else {
        write!(&mut out, "{host}:{port}")
    }.map_err(TunnelWhy::Format)?;
    Ok(out)
}

/// Why a tunnel through a proxy did not open. None names the proxy or the origin: the client's
/// error names both ([`crate::client::IoWhy::Tunnel`] and its [`crate::Kind::Io`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TunnelWhy {
    /// Directly supplied credentials cannot be represented by the proxy protocol.
    Credentials(ProxyWhy),
    /// Formatting the proxy or CONNECT authority failed.
    Format(fmt::Error),
    /// Storage for the proxy handshake was refused.
    Alloc(AllocFailure),
    /// Proxy configuration or handshake data exceeds the client budget.
    BudgetExceeded,
    /// The origin's name resolves to no address a `kind` proxy can be given (an IPv4 one, for
    /// SOCKS4).
    NoAddress { kind: ProxyKind },
    /// The proxy sent bytes before it was asked anything.
    EarlyBytes,
    /// The proxy answered `CONNECT` with what is no HTTP head: blaze-h1's why.
    ConnectAnswer(blaze_h1::Error),
    /// The proxy answered `CONNECT` with `status`, not 2xx.
    ConnectRefused { status: u16 },
    /// A reply whose version is `version`, not SOCKS `expected`'s.
    NotSocks { expected: u8, version: u8 },
    /// The SOCKS5 proxy takes none of the ways in offered (`with_user`: a user and password
    /// were offered too).
    Socks5NoWayIn { with_user: bool },
    /// The SOCKS5 proxy picked `method`, a way in that was not offered.
    Socks5Unasked { method: u8 },
    /// The SOCKS5 proxy asks for a user and password, and none was given.
    Socks5WantsUser,
    /// The SOCKS5 proxy refused the user and password (`status`).
    Socks5UserRefused { status: u8 },
    /// The user or password is past the 255 bytes SOCKS5 can send.
    Socks5UserTooLong,
    /// The origin's name is past the 255 bytes SOCKS5 can send.
    Socks5NameTooLong,
    /// The SOCKS5 proxy refused to connect to the origin (`reply`, RFC 1928 section 6).
    Socks5Refused { reply: u8 },
    /// The SOCKS5 proxy replied with an address of no kind there is (`kind`).
    Socks5AddressKind { kind: u8 },
    /// The origin is an IPv6 address, which a SOCKS4 proxy can't be given.
    Socks4Ipv6,
    /// The SOCKS4 proxy refused to connect to the origin (`reply`).
    Socks4Refused { reply: u8 },
    /// The proxy closed the connection before the tunnel was open.
    Closed,
}

impl fmt::Display for TunnelWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            TunnelWhy::NoAddress { kind } => {
                let socks4 = matches!(kind, ProxyKind::Socks4 { .. });
                write!(
                    f,
                    "the origin's name resolves to no {}address, which a {}:// proxy is given in place of the name (socks{}:// gives it the name)",
                    if socks4 { "IPv4 " } else { "" },
                    kind.scheme(),
                    if socks4 { "4a" } else { "5h" },
                )
            }
            TunnelWhy::Credentials(why) => write!(f, "invalid proxy credentials: {why}"),
            TunnelWhy::Format(why) => write!(f, "formatting the proxy authority: {why}"),
            TunnelWhy::Alloc(why) => write!(f, "proxy handshake: {why}"),
            TunnelWhy::BudgetExceeded => write!(f, "proxy data exceeds {} bytes", crate::client::ANSWER.most_head),
            TunnelWhy::EarlyBytes => f.write_str("it sent bytes before it was asked anything"),
            TunnelWhy::ConnectAnswer(why) if why.why == blaze_h1::Why::Host => {
                f.write_str("the proxy or tunnel destination has an invalid host or port")
            }
            TunnelWhy::ConnectAnswer(why) => write!(f, "it answered CONNECT with {why}"),
            TunnelWhy::ConnectRefused { status } => {
                let hint = match status {
                    407 => " (it wants credentials: name them in the proxy's address, http://user:password@host:port)",
                    _ => "",
                };
                write!(f, "it refused to tunnel to the origin: {status}{hint}")
            }
            TunnelWhy::NotSocks { expected: 0, version } => {
                write!(f, "its SOCKS5 reserved byte is {version:#04x}, expected zero")
            }
            TunnelWhy::NotSocks { expected: 1, version } => {
                write!(f, "its SOCKS5 authentication version is {version:#04x}, expected one")
            }
            TunnelWhy::NotSocks { expected, version } => {
                write!(f, "it is not a SOCKS{expected} proxy: its reply's version is {version:#04x}")
            }
            TunnelWhy::Socks5NoWayIn { with_user } => write!(
                f,
                "it takes none of the SOCKS5 ways in asked ({})",
                if with_user {
                    "none, and a user and password"
                } else {
                    "none: it may want a user and password, socks5h://user:password@host:port"
                },
            ),
            TunnelWhy::Socks5Unasked { method } => {
                write!(f, "it picked a SOCKS5 way in that was not asked: {method:#04x}")
            }
            TunnelWhy::Socks5WantsUser => f.write_str("it asks for a SOCKS5 user and password"),
            TunnelWhy::Socks5UserRefused { status } => {
                write!(f, "it refused the SOCKS5 user and password ({status:#04x})")
            }
            TunnelWhy::Socks5UserTooLong => {
                f.write_str("the user or password for it is past the 255 bytes SOCKS5 can send")
            }
            TunnelWhy::Socks5NameTooLong => {
                f.write_str("the origin's name is past the 255 bytes SOCKS5 can send")
            }
            TunnelWhy::Socks5Refused { reply } => {
                write!(f, "it refused to connect to the origin over SOCKS5: {}", socks5_says(reply))
            }
            TunnelWhy::Socks5AddressKind { kind } => {
                write!(f, "it replied over SOCKS5 with an address of no kind there is: {kind:#04x}")
            }
            TunnelWhy::Socks4Ipv6 => f.write_str("it is a SOCKS4 proxy, which can't be given an IPv6 address"),
            TunnelWhy::Socks4Refused { reply } => {
                let says = match reply {
                    0x5b => "rejected or failed",
                    0x5c => "it can't reach the client's identd",
                    0x5d => "the client's identd does not confirm its user",
                    _ => "an answer SOCKS4 has no meaning for",
                };
                write!(f, "it refused to connect to the origin over SOCKS4: {says} ({reply:#04x})")
            }
            TunnelWhy::Closed => f.write_str("it closed the connection before the tunnel to the origin was open"),
        }
    }
}

impl core::error::Error for TunnelWhy {}

fn over_budget() -> TunnelWhy {
    let most = crate::client::ANSWER.most_head;
    TunnelWhy::ConnectAnswer(blaze_h1::Error {
        at: u64::from(most),
        why: blaze_h1::Why::HeadOver { most },
    })
}

fn within_budget(bytes: usize) -> bool {
    u32::try_from(bytes).is_ok_and(|n| n <= crate::client::ANSWER.most_head)
}

fn check_budget(bytes: usize) -> Result<(), TunnelWhy> {
    within_budget(bytes).then_some(()).ok_or(TunnelWhy::BudgetExceeded)
}

/// Where a tunnel's handshake is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    /// Waiting for the origin's addresses, to name it to the proxy by one (`socks4://`,
    /// `socks5://`).
    Resolving,
    /// `CONNECT` sent, its answer's head awaited.
    Connect { taken: u32 },
    /// SOCKS5's greeting sent, the method the proxy picks awaited.
    Socks5Method,
    /// RFC 1929's user and password sent, their verdict awaited.
    Socks5Auth,
    /// SOCKS5's connect sent, its reply awaited.
    Socks5Reply,
    /// SOCKS4's connect sent, its 8-byte reply awaited.
    Socks4Reply,
    /// The tunnel is open: what follows is the origin's.
    Done,
    Failed(TunnelWhy),
}

/// A tunnel being opened through a proxy to an origin: bytes for the proxy come out
/// ([`Handshake::outgoing`]), its answers go in ([`Handshake::received`]), and once it is open
/// the connection is the origin's, its TLS (for `https`) spoken inside it.
pub struct Handshake<'a> {
    proxy: Proxy<'a>,
    /// The origin, as the socket takes it, and its port.
    host: String<SharedAlloc<'a>>,
    port: u16,
    /// The origin's address, when it is one or was resolved: it is named by it, not its name.
    address: Option<IpAddr>,
    state: State,
    /// What came from the proxy and is not read yet.
    input: Scratch<'a, u8>,
    /// What is to go to the proxy.
    output: Scratch<'a, u8>,
    /// Where its buffers and the origin's first bytes are kept (the client's).
    alloc: SharedAlloc<'a>,
}

impl<'a> Handshake<'a> {
    /// A tunnel through `proxy` to `host` (an IPv6 address without its brackets) at `port`,
    /// its state in `alloc`. What to send first is ready at once, unless the origin's name
    /// must be resolved first ([`Handshake::resolving`], then [`Handshake::resolved`]).
    pub fn new(proxy: &Proxy<'a>, host: &str, port: u16, alloc: SharedAlloc<'a>) -> Result<Handshake<'a>, TunnelWhy> {
        proxy.check_size()?;
        if host.len() > 255 && matches!(proxy.kind, ProxyKind::Socks5 { remote_dns: true }) {
            return Err(TunnelWhy::Socks5NameTooLong);
        }
        let address = tunnel_host(host, port)?;
        let mut it = Handshake {
            // One per connection through a proxy, the proxy it goes through.
            proxy: proxy.try_clone_in(alloc).map_err(TunnelWhy::Alloc)?,
            // One per connection through a proxy, the origin it leads to.
            host: String::try_from_str_in(host, alloc).map_err(TunnelWhy::Alloc)?,
            port,
            address,
            state: State::Resolving,
            // Empty until the proxy answers; a few bytes, once per connection.
            input: Scratch::new(alloc),
            // One per connection through a proxy, its handshake's bytes.
            output: Scratch::new(alloc),
            alloc,
        };
        if !(proxy.kind.local_dns() && address.is_none()) {
            it.open()?;
        }
        Ok(it)
    }

    /// The proxy it goes through.
    pub fn proxy(&self) -> &Proxy<'a> {
        &self.proxy
    }

    /// Whether it waits for the origin's addresses ([`Handshake::resolved`]) before anything
    /// is sent.
    pub fn resolving(&self) -> bool {
        self.state == State::Resolving
    }

    /// The origin's name resolved to `addresses`: it is named to the proxy by the first (the
    /// first IPv4 one, for SOCKS4).
    pub fn resolved(&mut self, addresses: &[IpAddr]) -> Result<(), TunnelWhy> {
        if !self.resolving() {
            return Err(TunnelWhy::EarlyBytes);
        }
        let socks4 = matches!(self.proxy.kind, ProxyKind::Socks4 { .. });
        let picked =
            if socks4 { addresses.iter().find(|it| it.is_ipv4()) } else { addresses.first() };
        let Some(address) = picked.copied() else {
            return Err(TunnelWhy::NoAddress { kind: self.proxy.kind });
        };
        self.address = Some(address);
        if let Err(why) = self.open() {
            self.output.clear();
            self.state = State::Failed(why);
            return Err(why);
        }
        Ok(())
    }

    /// Take the next message for the proxy, empty while awaiting a reply.
    pub fn outgoing(&mut self) -> Scratch<'a, u8> {
        core::mem::replace(&mut self.output, Scratch::new(self.alloc))
    }

    /// Takes `bytes` from the proxy: `Some` with what came after the handshake (the origin's
    /// first bytes, usually none) once the tunnel is open, `None` while it waits for more.
    pub fn received(&mut self, bytes: &[u8]) -> Result<Option<Scratch<'a, u8>>, TunnelWhy> {
        let result = self.advance(bytes);
        if let Err(why) = &result {
            self.output.clear();
            self.state = State::Failed(*why);
        }
        result
    }

    fn advance(&mut self, bytes: &[u8]) -> Result<Option<Scratch<'a, u8>>, TunnelWhy> {
        if !self.output.is_empty() && !bytes.is_empty() {
            return Err(TunnelWhy::EarlyBytes);
        }
        let mut rest = bytes;
        match self.state {
            State::Failed(why) => return Err(why),
            State::Resolving => return Err(TunnelWhy::EarlyBytes),
            State::Socks5Method | State::Socks5Auth => {
                if bytes.len() > 2usize.checked_sub(self.input.len()).ok_or(TunnelWhy::EarlyBytes)? {
                    return Err(TunnelWhy::EarlyBytes);
                }
                self.input.try_extend_from_slice(bytes).map_err(TunnelWhy::Alloc)?;
                rest = &[];
            }
            State::Socks5Reply | State::Socks4Reply => {
                // Longest reply: domain length, 255 bytes and port after four octets.
                let room = 262usize.checked_sub(self.input.len()).ok_or(TunnelWhy::EarlyBytes)?;
                let take = bytes.len().min(room);
                self.input.try_extend_from_slice(bytes.get(..take).ok_or(TunnelWhy::EarlyBytes)?).map_err(TunnelWhy::Alloc)?;
                rest = bytes.get(take..).ok_or(TunnelWhy::EarlyBytes)?;
            }
            State::Connect { .. } | State::Done => {}
        }
        loop {
            match self.state {
                State::Failed(why) => return Err(why),
                State::Resolving => return Err(TunnelWhy::EarlyBytes),
                State::Done => {
                    // At most one driver receive of origin data accompanies the reply.
                    check_budget(self.input.len().saturating_add(rest.len()))?;
                    self.input.try_extend_from_slice(rest).map_err(TunnelWhy::Alloc)?;
                    let rest = core::mem::replace(&mut self.input, Scratch::new(self.alloc));
                    return Ok(Some(rest));
                }
                State::Connect { mut taken } => {
                    // Count interim and final heads together. Each byte enters the buffer once.
                    let most = crate::client::ANSWER.most_head;
                    while !self.input.as_slice().ends_with(b"\r\n\r\n") {
                        if taken >= most {
                            return Err(over_budget());
                        }
                        let Some((&byte, tail)) = rest.split_first() else {
                            self.state = State::Connect { taken };
                            return Ok(None);
                        };
                        if (byte == b'\n') != (self.input.as_slice().last() == Some(&b'\r'))
                            || (byte.is_ascii_control() && !matches!(byte, b'\t' | b'\r' | b'\n'))
                        {
                            return Err(TunnelWhy::ConnectAnswer(blaze_h1::Error {
                                at: u64::from(taken),
                                why: blaze_h1::Why::HeaderLine,
                            }));
                        }
                        self.input.try_push(byte).map_err(TunnelWhy::Alloc)?;
                        rest = tail;
                        taken = taken.saturating_add(1);
                    }
                    // Validate framing fields as received. On 2xx the tunnel starts
                    // immediately after the head, regardless of any declared length.
                    let mut head = blaze_h1::Response::new_in(crate::client::ANSWER, false, self.alloc);
                    head.feed_head(self.input.as_slice()).map_err(TunnelWhy::ConnectAnswer)?;
                    self.input.clear();
                    if !head.has_head() {
                        self.state = State::Connect { taken };
                        continue;
                    }
                    let status = head.status();
                    if !(200..300).contains(&status) {
                        return Err(TunnelWhy::ConnectRefused { status });
                    }
                    self.state = State::Done;
                }
                State::Socks5Method => {
                    let &[version, method] = self.input.as_slice() else { return Ok(None) };
                    if version != 5 {
                        return Err(TunnelWhy::NotSocks { expected: 5, version });
                    }
                    self.input.clear();
                    match method {
                        0 => self.socks5_connect()?,
                        2 if self.proxy.auth.is_some() => self.socks5_auth()?,
                        0xff => return Err(TunnelWhy::Socks5NoWayIn { with_user: self.proxy.auth.is_some() }),
                        other => return Err(TunnelWhy::Socks5Unasked { method: other }),
                    }
                    return Ok(None);
                }
                State::Socks5Auth => {
                    let &[version, status] = self.input.as_slice() else { return Ok(None) };
                    if version != 1 {
                        return Err(TunnelWhy::NotSocks { expected: 1, version });
                    }
                    self.input.clear();
                    if status != 0 {
                        return Err(TunnelWhy::Socks5UserRefused { status });
                    }
                    self.socks5_connect()?;
                    return Ok(None);
                }
                State::Socks5Reply => {
                    let &[version, reply, reserved, kind, first, ..] = self.input.as_slice() else {
                        return Ok(None);
                    };
                    if version != 5 {
                        return Err(TunnelWhy::NotSocks { expected: 5, version });
                    }
                    if reply != 0 {
                        return Err(TunnelWhy::Socks5Refused { reply });
                    }
                    if reserved != 0 {
                        return Err(TunnelWhy::NotSocks { expected: 0, version: reserved });
                    }
                    // Its version, reply, a reserved byte and the address's kind, then the
                    // address it bound and that address's port.
                    let len = match kind {
                        1 => 4 + 4 + 2,
                        4 => 4 + 16 + 2,
                        3 if first != 0 => usize::from(first).checked_add(7)
                            .ok_or(TunnelWhy::Socks5AddressKind { kind })?,
                        other => return Err(TunnelWhy::Socks5AddressKind { kind: other }),
                    };
                    if self.input.len() < len {
                        return Ok(None);
                    }
                    self.input.discard_prefix(len);
                    self.state = State::Done;
                }
                State::Socks4Reply => {
                    let &[version, reply, _, _, _, _, _, _, ..] = self.input.as_slice() else {
                        return Ok(None);
                    };
                    if version != 0 {
                        return Err(TunnelWhy::NotSocks { expected: 4, version });
                    }
                    if reply != 0x5a {
                        return Err(TunnelWhy::Socks4Refused { reply });
                    }
                    self.input.discard_prefix(8);
                    self.state = State::Done;
                }
            }
        }
    }

    /// Why the proxy closing the connection now fails it.
    pub fn closed(&self) -> TunnelWhy {
        TunnelWhy::Closed
    }

    /// The first message, now that the origin can be named.
    fn open(&mut self) -> Result<(), TunnelWhy> {
        match self.proxy.kind {
            ProxyKind::Http => {
                let to = authority(&self.host, self.port, self.alloc)?;
                self.output.try_extend_from_slice(b"CONNECT ").map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(to.as_bytes()).map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(b" HTTP/1.1\r\nhost: ").map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(to.as_bytes()).map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(b"\r\n").map_err(TunnelWhy::Alloc)?;
                if let Some(auth) = &self.proxy.auth {
                    let prefix = b"proxy-authorization: ";
                    let basic = auth.basic(self.alloc)?;
                    check_budget(self.output.len().saturating_add(prefix.len())
                        .saturating_add(basic.len()).saturating_add(4))?;
                    self.output.try_extend_from_slice(prefix).map_err(TunnelWhy::Alloc)?;
                    self.output.try_extend_from_slice(basic.as_bytes()).map_err(TunnelWhy::Alloc)?;
                    self.output.try_extend_from_slice(b"\r\n").map_err(TunnelWhy::Alloc)?;
                }
                self.output.try_extend_from_slice(b"\r\n").map_err(TunnelWhy::Alloc)?;
                self.state = State::Connect { taken: 0 };
            }
            ProxyKind::Socks5 { .. } => {
                // Version 5, then the ways in offered: none, and a user and password when there
                // is one.
                if self.proxy.auth.is_some() {
                    self.output.try_extend_from_slice(&[5, 2, 0, 2]).map_err(TunnelWhy::Alloc)?;
                } else {
                    self.output.try_extend_from_slice(&[5, 1, 0]).map_err(TunnelWhy::Alloc)?;
                }
                self.state = State::Socks5Method;
            }
            ProxyKind::Socks4 { .. } => {
                // SOCKS4a names the origin by `0.0.0.x` (x not 0) and its name after the user.
                let (ip, name) = match self.address {
                    Some(IpAddr::V4(ip)) => (ip.octets(), None),
                    Some(IpAddr::V6(_)) => return Err(TunnelWhy::Socks4Ipv6),
                    None => ([0, 0, 0, 1], Some(self.host.as_bytes())),
                };
                // Eight fixed bytes, the NUL-terminated user and an optional terminated name.
                let user = self.proxy.auth.as_ref().map_or(0, |auth| auth.user.len());
                let extra = name.map_or(0, |host| host.len().saturating_add(1));
                check_budget(9usize.saturating_add(user).saturating_add(extra))?;
                self.output.try_extend_from_slice(&[4, 1]).map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(&self.port.to_be_bytes()).map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(&ip).map_err(TunnelWhy::Alloc)?;
                if let Some(auth) = &self.proxy.auth {
                    self.output.try_extend_from_slice(auth.user.as_bytes()).map_err(TunnelWhy::Alloc)?;
                }
                self.output.try_push(0).map_err(TunnelWhy::Alloc)?;
                if let Some(name) = name {
                    self.output.try_extend_from_slice(name).map_err(TunnelWhy::Alloc)?;
                    self.output.try_push(0).map_err(TunnelWhy::Alloc)?;
                }
                self.state = State::Socks4Reply;
            }
        }
        Ok(())
    }

    /// RFC 1929's user and password, the way in the SOCKS5 proxy picked.
    fn socks5_auth(&mut self) -> Result<(), TunnelWhy> {
        let Some(auth) = &self.proxy.auth else {
            return Err(TunnelWhy::Socks5WantsUser);
        };
        let user = auth.user.as_bytes();
        let password = auth.password.as_deref().unwrap_or_default().as_bytes();
        let (Ok(user_len), Ok(password_len)) =
            (u8::try_from(user.len()), u8::try_from(password.len()))
        else {
            return Err(TunnelWhy::Socks5UserTooLong);
        };
        self.output.try_extend_from_slice(&[1, user_len]).map_err(TunnelWhy::Alloc)?;
        self.output.try_extend_from_slice(user).map_err(TunnelWhy::Alloc)?;
        self.output.try_push(password_len).map_err(TunnelWhy::Alloc)?;
        self.output.try_extend_from_slice(password).map_err(TunnelWhy::Alloc)?;
        self.state = State::Socks5Auth;
        Ok(())
    }

    /// SOCKS5's connect: the origin by its address, else by its name.
    fn socks5_connect(&mut self) -> Result<(), TunnelWhy> {
        self.output.try_extend_from_slice(&[5, 1, 0]).map_err(TunnelWhy::Alloc)?;
        match self.address {
            Some(IpAddr::V4(ip)) => {
                self.output.try_push(1).map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(&ip.octets()).map_err(TunnelWhy::Alloc)?;
            }
            Some(IpAddr::V6(ip)) => {
                self.output.try_push(4).map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(&ip.octets()).map_err(TunnelWhy::Alloc)?;
            }
            None => {
                let name = self.host.as_bytes();
                let Ok(len) = u8::try_from(name.len()) else {
                    return Err(TunnelWhy::Socks5NameTooLong);
                };
                self.output.try_extend_from_slice(&[3, len]).map_err(TunnelWhy::Alloc)?;
                self.output.try_extend_from_slice(name).map_err(TunnelWhy::Alloc)?;
            }
        }
        self.output.try_extend_from_slice(&self.port.to_be_bytes()).map_err(TunnelWhy::Alloc)?;
        self.state = State::Socks5Reply;
        Ok(())
    }
}

/// A SOCKS5 reply's code, as RFC 1928 section 6 says it.
fn socks5_says(reply: u8) -> &'static str {
    match reply {
        1 => "general failure",
        2 => "its rules do not allow the connection",
        3 => "the network is unreachable",
        4 => "the host is unreachable",
        5 => "the connection was refused",
        6 => "the TTL expired",
        7 => "it does not take the command (CONNECT)",
        8 => "it does not take the address's kind",
        _ => "a reply RFC 1928 has no meaning for",
    }
}

#[cfg(test)]
mod tests {
    use super::{Handshake, NoProxy, Proxies, ProxyWhy, TunnelWhy, Var, parse_proxy};
    use crate::{must_ok, must_some};
    use blaze_own::{String, testing::heap};

    #[test]
    fn no_proxy_respects_ports_and_label_boundaries() {
        let alloc = heap().shared();
        let proxy = must_ok(parse_proxy("all_proxy", "proxy.test", alloc), "parse default proxy");
        let no_proxy = must_ok(NoProxy::parse(
            "NO_PROXY", "  *.Example.test.:443,\t[::1]:8080 , 192.0.2.1:80,::2", alloc,
        ), "parse proxy exclusions");
        let proxies = Proxies { http: Some(proxy.clone()), https: Some(proxy), no_proxy };
        assert!(proxies.of(true, "a.EXAMPLE.test").is_none());
        assert!(proxies.of(false, "example.test").is_some());
        assert!(proxies.of(true, "evil-example.test").is_some());
        assert!(proxies.of_port(true, "example.test", 8443).is_some());
        assert!(proxies.of_port(false, "::1", 8080).is_none());
        assert!(proxies.of_port(false, "[::1]", 8081).is_some());
        assert!(proxies.of(false, "::2").is_none());
        assert!(proxies.of(false, "192.0.2.1").is_none());
        assert!(proxies.of(true, "192.0.2.1").is_some());
        assert!(proxies.no_proxy.matches("[::1]:8080"));
        assert!(!proxies.no_proxy.matches("[::1]"));
        for rule in ["*example.test", "**.example.test", "example.test:0", "[::1]:65536"] {
            assert!(NoProxy::parse("NO_PROXY", rule, alloc).is_err());
        }
    }

    #[test]
    fn proxy_diagnostics_hide_credentials_even_before_parsing() {
        let alloc = heap().shared();
        let raw = "http://hidden:secret@proxy.test";
        let mut proxy = must_ok(parse_proxy("https_proxy", raw, alloc), "parse authenticated proxy");
        let var = Var::Text(raw);
        let debug = blaze_own::text::format(alloc, core::format_args!("{var:?} {proxy:?}"));
        assert!(!debug.contains("hidden") && !debug.contains("secret"));
        proxy.host = String::from_str_in(raw, alloc);
        assert!(!blaze_own::text::format(alloc, core::format_args!("{proxy:?}")).contains("secret"));
        assert!(proxy.at(alloc).is_err());
        assert!(Handshake::new(&proxy, "example.test", 443, alloc).is_err());
    }

    #[test]
    fn basic_auth_rejects_decoded_controls_before_connect() {
        let alloc = heap().shared();
        let proxy = must_ok(parse_proxy("https_proxy", "a%3Ab:p@proxy.test", alloc), "parse encoded username");
        let auth = must_some(proxy.auth, "proxy credentials");
        assert_eq!(auth.basic(alloc), Err(TunnelWhy::Credentials(ProxyWhy::BasicUserColon)));
        let proxy = must_ok(parse_proxy("https_proxy", "a:b%3Ac@proxy.test", alloc), "parse encoded password");
        assert!(must_some(proxy.auth, "proxy credentials").basic(alloc).is_ok());
        for raw in ["a%00b:p@proxy.test", "a:p%0D%0A@proxy.test", "a:%7F@proxy.test"] {
            let proxy = must_ok(parse_proxy("https_proxy", raw, alloc), "parse encoded credentials");
            let auth = must_some(proxy.auth.as_ref(), "proxy credentials");
            assert_eq!(auth.basic(alloc), Err(TunnelWhy::Credentials(ProxyWhy::BasicControl)));
            assert!(Handshake::new(&proxy, "example.test", 443, alloc).is_err());
        }
    }

    #[test]
    fn connect_rejects_controls_before_buffering_a_whole_line() {
        let alloc = heap().shared();
        let proxy = must_ok(parse_proxy("https_proxy", "proxy.test", alloc), "parse HTTPS proxy");
        for byte in [0, 1, 11, 31, 127] {
            let mut tunnel = must_ok(Handshake::new(&proxy, "example.test", 443, alloc), "start CONNECT");
            assert!(!tunnel.outgoing().is_empty());
            assert!(must_ok(tunnel.received(b"HTTP/1.1 200 OK\r\nX: "), "receive partial header").is_none());
            assert!(tunnel.received(&[byte]).is_err());
            assert!(tunnel.received(b"\r\n\r\n").is_err());
        }
    }

    #[test]
    fn connect_keeps_one_head_budget_and_rejects_ambiguous_framing() {
        let alloc = heap().shared();
        let proxy = must_ok(parse_proxy("https_proxy", "proxy.test", alloc), "parse HTTPS proxy");
        let mut tunnel = must_ok(Handshake::new(&proxy, "example.test", 443, alloc), "start CONNECT");
        assert!(!tunnel.outgoing().is_empty());
        let ambiguous = b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nTransfer-Encoding: chunked\r\n\r\n";
        assert!(tunnel.received(ambiguous).is_err());

        let mut tunnel = must_ok(Handshake::new(&proxy, "example.test", 443, alloc), "restart CONNECT");
        assert!(!tunnel.outgoing().is_empty());
        let interim = b"HTTP/1.1 103 Early Hints\r\n\r\n";
        let most = must_ok(usize::try_from(crate::client::ANSWER.most_head), "header limit fits usize");
        for _ in 0..most.saturating_sub(1) / interim.len() {
            assert!(must_ok(tunnel.received(interim), "receive interim response").is_none());
        }
        assert!(tunnel.received(b"HTTP/1.1 200 Connection Established\r\n\r\n").is_err());
    }
}
