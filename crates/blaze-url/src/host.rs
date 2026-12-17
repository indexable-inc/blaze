//! A host and a port, checked as it is made ([`HostPort`]); the check is a `const fn`
//! ([`refused`]) so bstd's `host!` runs it as the crate compiles ([`check_literal`]).

use core::cmp::Ordering;
use core::fmt;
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
    let cut = given.try_push_str(raw).is_err();
    debug_assert_eq!(cut, given.is_refused());
    given
}

/// `host:port` as an error's given text, cut where it stops fitting.
fn given_host_port(host: &str, port: u16) -> FixedString<GIVEN_MOST> {
    let mut given = given_str(host);
    // Attempt both writes even after refusal so needed() counts the entire suffix.
    let colon = given.try_push_str(":");
    let mut buf = [0u8; 5];
    let mut start = buf.len();
    let mut value = port;
    for slot in buf.iter_mut().rev() {
        *slot = b"0123456789"[usize::from(value % 10)];
        start -= 1;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    let written = core::str::from_utf8(&buf[start..]).is_ok_and(|digits| given.try_push_str(digits).is_ok());
    debug_assert_eq!(colon.is_err() || !written, given.is_refused());
    given
}

/// `host`, which [`refused_host`] passed, inline: it is at most [`HOST_MOST`] bytes.
fn inline_host(host: &str) -> Result<FixedString<HOST_MOST>, HostPortWhy> {
    let mut inline = FixedString::new();
    let Ok(()) = inline.try_push_str(host) else {
        return Err(HostPortWhy::HostTooLong);
    };
    Ok(inline)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HostPortWhy {
    EmptyHost,
    /// The combined input exceeds even a maximum-length host, colon and five port digits.
    AddressTooLong,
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
            HostPortWhy::AddressTooLong => "exceeds 259 bytes including the port",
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
const fn ipv4_tail(mut bytes: &[u8]) -> bool {
    let mut octets = 0;
    while !bytes.is_empty() {
        let leading_zero = matches!(bytes, [b'0', ..]);
        let mut digits = 0;
        let mut value = 0u16;
        while let [digit, rest @ ..] = bytes {
            if !digit.is_ascii_digit() {
                break;
            }
            value = value * 10 + u16::from_le_bytes([*digit - b'0', 0]);
            if value > 255 || (digits > 0 && leading_zero) {
                return false;
            }
            bytes = rest;
            digits += 1;
        }
        if digits == 0 {
            return false;
        }
        octets += 1;
        if bytes.is_empty() {
            return octets == 4;
        }
        let [b'.', rest @ ..] = bytes else { return false };
        if octets == 4 {
            return false;
        }
        bytes = rest;
    }
    false
}

/// Count explicit 16-bit groups. A single `::` must supply at least one missing group.
#[blaze::pure]
const fn bracketed_ipv6(bytes: &[u8]) -> bool {
    let [b'[', inner @ .., b']'] = bytes else { return false };
    let mut bytes = inner;
    let mut compressed = false;
    if let [b':', b':', rest @ ..] = bytes {
        compressed = true;
        bytes = rest;
    }
    let mut groups = 0;
    while !bytes.is_empty() {
        let group = bytes;
        while let [digit, rest @ ..] = bytes {
            if !digit.is_ascii_hexdigit() {
                break;
            }
            bytes = rest;
        }
        let digits = group.len() - bytes.len();
        if digits == 0 || digits > 4 {
            return false;
        }
        if matches!(bytes, [b'.', ..]) {
            if !ipv4_tail(group) {
                return false;
            }
            groups += 2;
            break;
        }
        groups += 1;
        if bytes.is_empty() {
            break;
        }
        let [b':', rest @ ..] = bytes else { return false };
        if rest.is_empty() {
            return false;
        }
        if let [b':', tail @ ..] = rest {
            if compressed {
                return false;
            }
            compressed = true;
            bytes = tail;
        } else {
            bytes = rest;
        }
    }
    if compressed { groups < 8 } else { groups == 8 }
}

/// WHATWG treats a numeric last label as IPv4, including a bare `0x` prefix.
#[blaze::pure]
const fn numeric_label(bytes: &[u8]) -> bool {
    let (hex, mut digits) = if let [b'0', b'x' | b'X', rest @ ..] = bytes {
        (true, rest)
    } else {
        (false, bytes)
    };
    while let [byte, rest @ ..] = digits {
        let digit = if hex { byte.is_ascii_hexdigit() } else { byte.is_ascii_digit() };
        if !digit {
            return false;
        }
        digits = rest;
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
    if matches!(bytes, [b'[', ..]) {
        if !bracketed_ipv6(bytes) {
            return Some(HostPortWhy::BadBrackets);
        }
        return None;
    }
    let mut label = bytes;
    loop {
        let mut tail = label;
        let mut ends_in_dash = false;
        while let [byte, rest @ ..] = tail {
            if *byte == b'.' {
                break;
            }
            ends_in_dash = *byte == b'-';
            if !(byte.is_ascii_alphanumeric() || ends_in_dash) {
                return Some(HostPortWhy::BadByte);
            }
            tail = rest;
        }
        let len = label.len() - tail.len();
        if len == 0 || len > 63 || matches!(label, [b'-', ..]) || ends_in_dash {
            return Some(HostPortWhy::BadLabel);
        }
        let [_, rest @ ..] = tail else { break };
        label = rest;
    }
    // Never pass a legacy shorthand, octal or hexadecimal address to DNS.
    if numeric_label(label) && !ipv4_tail(bytes) {
        return Some(HostPortWhy::BadLabel);
    }
    None
}

/// Where `raw` (`host:port`) splits: the index of the `:` before the port, or why there is
/// none. The port is after the last `:`, so `[::1]:443` splits after its `]`.
const fn split(raw: &str) -> Result<usize, HostPortWhy> {
    let mut bytes = raw.as_bytes();
    let bracketed = matches!(bytes, [b'[', ..]);
    while let [prefix @ .., last] = bytes {
        match *last {
            b':' => {
                // A `:` inside brackets is the address's, not the port's.
                if bracketed && !matches!(prefix, [.., b']']) {
                    return Err(HostPortWhy::NoPort);
                }
                return Ok(prefix.len());
            }
            b']' => return Err(HostPortWhy::NoPort),
            _host_byte => bytes = prefix,
        }
    }
    Err(HostPortWhy::NoPort)
}

/// The port `digits` spell, from 1 to 65535.
const fn port_of(mut digits: &[u8]) -> Result<u16, HostPortWhy> {
    if digits.is_empty() || digits.len() > 5 {
        return Err(HostPortWhy::BadPort);
    }
    let mut port = 0u16;
    while let [digit, rest @ ..] = digits {
        if !digit.is_ascii_digit() {
            return Err(HostPortWhy::BadPort);
        }
        let value = u16::from_le_bytes([*digit - b'0', 0]);
        if port > (u16::MAX - value) / 10 {
            return Err(HostPortWhy::BadPort);
        }
        port = port * 10 + value;
        digits = rest;
    }
    if port == 0 {
        return Err(HostPortWhy::BadPort);
    }
    Ok(port)
}

/// Check the parts once for both literal and runtime parsing.
#[blaze::pure(trusted = "slice::split_at returns sub-slices without mutating state")]
#[blaze::noalloc]
#[blaze::nonblocking]
const fn checked_parts(raw: &str) -> Result<(&str, u16), HostPortWhy> {
    // Bound the reverse search even for a missing colon or millions of port digits.
    if raw.len() > HOST_MOST + 1 + 5 {
        return Err(HostPortWhy::AddressTooLong);
    }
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

/// Compile-time assertion for bstd's `host!`. Use [`refused`] for runtime input.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn check_literal(raw: &str) {
    let refusal = refused(raw);
    assert!(refusal.is_none(), "{}", match refusal {
        Some(why) => why.says(),
        None => "",
    });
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
    #[cfg(not(mblaze))]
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
