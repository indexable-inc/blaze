//! A host and a port, checked as it is made ([`HostPort`]); the check is a `const fn`
//! ([`refused`]) so bstd's `host!` runs it as the crate compiles ([`check_literal`]).

use core::cmp::Ordering;
use core::fmt::{self, Write};
use core::net::SocketAddr;

use blaze_own::FixedString;

/// The most bytes in a host name (RFC 1035 section 2.3.4, without the root's dot).
pub const HOST_MOST: usize = 253;

/// The most bytes of what was given a [`HostPortError`] keeps: a host at its longest, `:` and
/// a port, and room for a little more; past it the text is cut ([`FixedString::is_refused`]).
pub const GIVEN_MOST: usize = HOST_MOST + 16;

/// A host and a port: a DNS name (labels of letters, digits and `-`, each 1 to 63 bytes and
/// neither starting nor ending in `-`), an IPv4 address, or an IPv6 address in brackets; then
/// a port from 1. A numeric final label (decimal or hexadecimal) requires the whole host
/// to be canonical dotted-decimal IPv4, with four octets and no leading zeros.
/// Made by [`HostPort::new`], [`HostPort::parse`] or, for a literal, bstd's
/// `host!` as the crate compiles. The host is held inline (at most [`HOST_MOST`] bytes, the
/// check's own bound): making one allocates nothing.
#[derive(Clone, PartialEq, Eq, Hash)] // clone: a copy of the inline host
pub struct HostPort {
    host: FixedString<HOST_MOST>,
    port: u16,
}

/// Ordered by host, then port.
impl PartialOrd for HostPort {
    fn partial_cmp(&self, other: &HostPort) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for HostPort {
    fn cmp(&self, other: &HostPort) -> Ordering {
        (self.host(), self.port).cmp(&(other.host(), other.port))
    }
}

/// What [`HostPort::new`] or [`HostPort::parse`] refused.
#[derive(Clone, PartialEq, Eq)] // clone: an error
pub struct HostPortError {
    /// What was given: `host:port`, or the host and port joined so; cut past [`GIVEN_MOST`]
    /// bytes ([`FixedString::is_refused`] says so). Omitted from diagnostics because it may
    /// contain proxy credentials.
    pub given: FixedString<GIVEN_MOST>,
    pub why: HostPortWhy,
}

/// `raw` as an error's given text, cut where it stops fitting.
fn given_str(raw: &str) -> FixedString<GIVEN_MOST> {
    let mut given = FixedString::new();
    // A cut is kept and marked (`is_refused`), and shown as cut by `HostPortError`'s Display.
    let _ = given.try_push_str(raw);
    given
}

/// `host:port` as an error's given text, cut where it stops fitting.
fn given_host_port(host: &str, port: u16) -> FixedString<GIVEN_MOST> {
    let mut given = FixedString::new();
    // FixedString records the full needed length and cut mark across all writes.
    let _ = given.try_push_str(host);
    let _ = given.try_push_str(":");
    let _ = write!(given, "{port}");
    given
}

/// `host`, which [`refused_host`] passed, inline: it is at most [`HOST_MOST`] bytes.
fn inline_host(host: &str) -> Result<FixedString<HOST_MOST>, HostPortWhy> {
    let mut inline = FixedString::new();
    inline.try_push_str(host).map_err(|_| HostPortWhy::HostTooLong)?;
    Ok(inline)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostPortWhy {
    EmptyHost,
    /// More than [`HOST_MOST`] bytes.
    HostTooLong,
    /// A DNS label is malformed or a numeric host is not dotted-decimal IPv4.
    BadLabel,
    /// A byte that is in no host name or address.
    BadByte,
    /// A malformed bracketed IPv6 address.
    BadBrackets,
    /// No `:port` after the host.
    NoPort,
    /// The port is not a number from 1 to 65535.
    BadPort,
}

impl HostPortWhy {
    /// What is wrong, as a message says it after the name it is about; it never quotes the
    /// name (a proxy's address may hold a password).
    pub const fn says(self) -> &'static str {
        match self {
            HostPortWhy::EmptyHost => "has no host",
            HostPortWhy::HostTooLong => "has a host longer than 253 bytes",
            HostPortWhy::BadLabel => {
                "has a malformed DNS label or a noncanonical IPv4 address"
            }
            HostPortWhy::BadByte => {
                "has a byte that is no letter, digit, `-` or `.` in its host name"
            }
            HostPortWhy::BadBrackets => "has a malformed bracketed IPv6 address",
            HostPortWhy::NoPort => "has no `:port` after its host",
            HostPortWhy::BadPort => "has a port that is not a number from 1 to 65535",
        }
    }
}

impl fmt::Debug for HostPortError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostPortError").field("why", &self.why).finish_non_exhaustive()
    }
}

impl fmt::Display for HostPortError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "host and port {}", self.why.says())?;
        if self.given.is_refused() {
            write!(f, " [the given text was cut: it was {} bytes]", self.given.needed())?;
        }
        Ok(())
    }
}

impl core::error::Error for HostPortError {}

/// Four decimal octets, alone or occupying the final two IPv6 groups.
#[blaze::pure]
const fn ipv4_tail(bytes: &[u8], mut at: usize, end: usize) -> bool {
    let mut octets = 0;
    while at < end {
        let start = at;
        let mut value = 0u16;
        while at < end && bytes[at].is_ascii_digit() {
            value = value * 10 + (bytes[at] - b'0') as u16;
            if value > 255 || (at > start && bytes[start] == b'0') {
                return false;
            }
            at += 1;
        }
        if at == start {
            return false;
        }
        octets += 1;
        if at == end {
            return octets == 4;
        }
        if bytes[at] != b'.' || octets == 4 {
            return false;
        }
        at += 1;
    }
    false
}

/// Count explicit 16-bit groups. A single `::` must supply at least one missing group.
#[blaze::pure]
const fn bracketed_ipv6(bytes: &[u8]) -> bool {
    if bytes.len() < 4 || bytes[0] != b'[' || bytes[bytes.len() - 1] != b']' {
        return false;
    }
    let end = bytes.len() - 1;
    let mut at = 1;
    let mut compressed = false;
    if bytes[at] == b':' {
        if bytes[at + 1] != b':' {
            return false;
        }
        compressed = true;
        at += 2;
    }
    let mut groups = 0;
    while at < end {
        let start = at;
        while at < end && bytes[at].is_ascii_hexdigit() {
            at += 1;
        }
        if at == start || at - start > 4 {
            return false;
        }
        if at < end && bytes[at] == b'.' {
            if !ipv4_tail(bytes, start, end) {
                return false;
            }
            groups += 2;
            break;
        }
        groups += 1;
        if at == end {
            break;
        }
        if bytes[at] != b':' || at + 1 == end {
            return false;
        }
        at += 1;
        if bytes[at] == b':' {
            if compressed {
                return false;
            }
            compressed = true;
            at += 1;
        }
    }
    if compressed { groups < 8 } else { groups == 8 }
}

/// WHATWG treats a numeric last label as IPv4, including a bare `0x` prefix.
#[blaze::pure]
const fn numeric_label(bytes: &[u8], start: usize) -> bool {
    let hex = bytes.len() - start >= 2 && bytes[start] == b'0'
        && (bytes[start + 1] == b'x' || bytes[start + 1] == b'X');
    let mut i = if hex { start + 2 } else { start };
    while i < bytes.len() {
        let digit = if hex { bytes[i].is_ascii_hexdigit() } else { bytes[i].is_ascii_digit() };
        if !digit {
            return false;
        }
        i += 1;
    }
    true
}

/// Check a DNS name, dotted-decimal IPv4, or an IPv6 address in brackets.
/// Shared by run time and bstd's `host!`.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn refused_host(host: &str) -> Option<HostPortWhy> {
    let bytes = host.as_bytes();
    if bytes.is_empty() {
        return Some(HostPortWhy::EmptyHost);
    }
    if bytes.len() > HOST_MOST {
        return Some(HostPortWhy::HostTooLong);
    }
    if bytes[0] == b'[' {
        if !bracketed_ipv6(bytes) {
            return Some(HostPortWhy::BadBrackets);
        }
        return None;
    }
    // Each `.`-separated label, from `start` to the dot (or the end) at `at`.
    let (mut start, mut at) = (0, 0);
    while at <= bytes.len() {
        if at == bytes.len() || bytes[at] == b'.' {
            let len = at - start;
            if len == 0 || len > 63 || bytes[start] == b'-' || bytes[at - 1] == b'-' {
                return Some(HostPortWhy::BadLabel);
            }
            // Never pass a legacy shorthand, octal or hexadecimal address to DNS.
            if at == bytes.len() && numeric_label(bytes, start) && !ipv4_tail(bytes, 0, at) {
                return Some(HostPortWhy::BadLabel);
            }
            start = at + 1;
        } else if !(bytes[at].is_ascii_alphanumeric() || bytes[at] == b'-') {
            return Some(HostPortWhy::BadByte);
        }
        at += 1;
    }
    None
}

/// Where `raw` (`host:port`) splits: the index of the `:` before the port, or why there is
/// none. The port is after the last `:`, so `[::1]:443` splits after its `]`.
const fn split(raw: &str) -> Result<usize, HostPortWhy> {
    let bytes = raw.as_bytes();
    let mut at = bytes.len();
    while at > 0 {
        at -= 1;
        match bytes[at] {
            b':' => {
                // A `:` inside brackets is the address's, not the port's.
                if bytes[0] == b'[' && (at == 0 || bytes[at - 1] != b']') {
                    return Err(HostPortWhy::NoPort);
                }
                return Ok(at);
            }
            b']' => return Err(HostPortWhy::NoPort),
            _ => {}
        }
    }
    Err(HostPortWhy::NoPort)
}

/// The port `digits` spell, from 1 to 65535.
const fn port_of(digits: &[u8]) -> Result<u16, HostPortWhy> {
    if digits.is_empty() || digits.len() > 5 {
        return Err(HostPortWhy::BadPort);
    }
    let (mut port, mut at) = (0u32, 0);
    while at < digits.len() {
        if !digits[at].is_ascii_digit() {
            return Err(HostPortWhy::BadPort);
        }
        port = port * 10 + (digits[at] - b'0') as u32;
        at += 1;
    }
    if port == 0 || port > u16::MAX as u32 {
        return Err(HostPortWhy::BadPort);
    }
    Ok(port as u16)
}

/// Check the parts once for both literal and runtime parsing.
#[blaze::pure(trusted = "slice::split_at returns sub-slices without mutating state")]
#[blaze::noalloc]
#[blaze::nonblocking]
const fn checked_parts(raw: &str) -> Result<(&str, u16), HostPortWhy> {
    let colon = match split(raw) {
        Ok(colon) => colon,
        Err(why) => return Err(why),
    };
    if colon >= raw.len() {
        return Err(HostPortWhy::NoPort);
    }
    let (host, [b':', digits @ ..]) = raw.as_bytes().split_at(colon) else {
        return Err(HostPortWhy::NoPort);
    };
    let host = match core::str::from_utf8(host) {
        Ok(host) => host,
        Err(_) => return Err(HostPortWhy::BadByte),
    };
    if let Some(why) = refused_host(host) {
        return Err(why);
    }
    match port_of(digits) {
        Ok(port) => Ok((host, port)),
        Err(why) => Err(why),
    }
}

/// Why `raw` (`host:port`) is none, if it is not: [`HostPort::parse`]'s rule, as a `const fn`.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn refused(raw: &str) -> Option<HostPortWhy> {
    match checked_parts(raw) {
        Ok(_) => None,
        Err(why) => Some(why),
    }
}

/// [`refused`], as a compile-time panic: what bstd's `host!` evaluates in a `const`.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn check_literal(raw: &str) {
    if let Some(why) = refused(raw) {
        panic!("{}", why.says());
    }
}

impl HostPort {
    /// `host` and `port`, checked.
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn new(host: &str, port: u16) -> Result<HostPort, HostPortError> {
        let why = match refused_host(host) {
            Some(why) => Some(why),
            None if port == 0 => Some(HostPortWhy::BadPort),
            None => None,
        };
        if let Some(why) = why {
            return Err(HostPortError { given: given_host_port(host, port), why });
        }
        let host = inline_host(host).map_err(|why| HostPortError { given: given_host_port(host, port), why })?;
        Ok(HostPort { host, port })
    }

    /// `host:port`, checked: `api.stripe.com:443`, `127.0.0.1:8080`, `[::1]:443`.
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn parse(raw: &str) -> Result<HostPort, HostPortError> {
        let refuse = |why| HostPortError { given: given_str(raw), why };
        let (host, port) = checked_parts(raw).map_err(refuse)?;
        Ok(HostPort { host: inline_host(host).map_err(refuse)?, port })
    }

    /// The host, an IPv6 address with its brackets.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn host(&self) -> &str {
        &self.host
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn port(&self) -> u16 {
        self.port
    }

    /// The socket address it names when its host is an IP address; `None` for a DNS name,
    /// which needs a lookup.
    #[blaze::noalloc(trusted = "core::net::IpAddr::from_str parses into a stack [u16; 8] and never allocates")]
    #[blaze::nonblocking(trusted = "core::net::IpAddr::from_str and ASCII bracket stripping never block")]
    pub fn socket_addr(&self) -> Option<SocketAddr> {
        let host = self.host();
        let host = host.strip_prefix('[').and_then(|it| it.strip_suffix(']')).unwrap_or(host);
        match host.parse::<core::net::IpAddr>() {
            Ok(ip) => Some(SocketAddr::new(ip, self.port)),
            // A checked non-IP host is a DNS name.
            Err(_) => None,
        }
    }
}

impl fmt::Display for HostPort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.host, self.port)
    }
}

impl fmt::Debug for HostPort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "HostPort({}:{})", self.host, self.port)
    }
}

impl TryFrom<&str> for HostPort {
    type Error = HostPortError;

    #[blaze::pure]
    #[blaze::nonblocking]
    fn try_from(raw: &str) -> Result<HostPort, HostPortError> {
        HostPort::parse(raw)
    }
}
