//! blaze: capability grants wire format (`__BLAZE_GRANTS`).
//!
//! The single home of the capability grants wire grammar. `library/std` uses it
//! (`super::grants_wire`) to parse grants at process startup, and `blaze-cli` includes
//! this exact same file via `#[path = "..."]` to encode `--grant` flags, so the two
//! sides can never disagree.
//!
//! Pure `core`-only: zero `std`, zero allocation, zero `unsafe`.
//!
//! # Wire grammar
//!
//! ```text
//! header := "1:" [ token ( "," token )* ]
//! token  := "all"
//!         | "env"
//!         | "env=" <KEY>
//!         | "env=" <PREFIX> "*"
//!         | "env-write"
//!         | "fs"
//!         | "fs=" <PATH>
//!         | "fs-read"
//!         | "fs-read=" <PATH>
//!         | "fs-write"
//!         | "fs-write=" <PATH>
//!         | "net"
//!         | "net=" <HOST>
//!         | "net=" <HOST> ":" <PORT>
//!         | "net=[" <IPV6_HOST> "]:" <PORT>
//!         | "proc"
//!         | "proc=" <PROG>
//!         | "time"
//!         | "time=" <EPOCH_SECS>
//! ```
//!
//! - `1:` (empty token list) means **deny-all**.
//! - `1:all` means **unrestricted**.

use core::fmt::{self, Write};
use core::str;

/// The environment variable carrying serialized capability grants.
pub const VAR: &str = "__BLAZE_GRANTS";

/// `VAR` followed by `=`, used to scan raw `environ` entries without calling `getenv`.
pub const VAR_EQ: &[u8] = b"__BLAZE_GRANTS=";

/// Startup fields private to the parent and launcher, never guest environment.
pub const LAUNCH_PREFIX: &[u8] = b"BLAZE_LAUNCH_";

/// Version prefix of the wire header (`"1:"`).
pub const VERSION_PREFIX: &[u8] = b"1:";

/// A single decoded capability grant token.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum GrantToken<'a> {
    /// Unrestricted access to all host capabilities (`all`).
    All,
    /// Read any environment variable (`env`).
    EnvAll,
    /// Read a specific environment variable (`env=<KEY>`).
    EnvKey(&'a str),
    /// Read any environment variable starting with `<PREFIX>` (`env=<PREFIX>*`).
    EnvPrefix(&'a str),
    /// Mutate environment variables (`env-write`).
    EnvWrite,
    /// Read and write any filesystem path (`fs`).
    FsAll,
    /// Read and write under `<PATH>` (`fs=<PATH>`).
    Fs(&'a str),
    /// Read any filesystem path (`fs-read`).
    FsReadAll,
    /// Read under `<PATH>` (`fs-read=<PATH>`).
    FsRead(&'a str),
    /// Write any filesystem path (`fs-write`).
    FsWriteAll,
    /// Write under `<PATH>` (`fs-write=<PATH>`).
    FsWrite(&'a str),
    /// Unrestricted network access (`net`).
    NetAll,
    /// Network access to `<HOST>`, optionally restricted to `<PORT>` (`net=<HOST>[:<PORT>]`).
    NetHost { host: &'a str, port: Option<u16> },
    /// Spawn any subprocess (`proc`).
    ProcAll,
    /// Spawn a specific program (`proc=<PROG>`).
    Proc(&'a str),
    /// Access live OS wall and monotonic clocks (`time`).
    TimeAll,
    /// Fixed deterministic wall clock at Unix `<EPOCH_SECS>` (`time=<EPOCH_SECS>`).
    TimeFixed(i64),
}

/// Zero-allocation streaming iterator over validated [`GrantToken`]s from a wire header.
#[derive(Clone, Debug)]
pub struct TokenIter<'a> {
    rest: &'a [u8],
}

impl<'a> Iterator for TokenIter<'a> {
    type Item = GrantToken<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.rest.is_empty() {
            return None;
        }
        let (part, next_rest) = match self.rest.iter().position(|&b| b == b',') {
            Some(idx) => (&self.rest[..idx], &self.rest[idx + 1..]),
            None => (self.rest, &self.rest[self.rest.len()..]),
        };
        self.rest = next_rest;
        parse_token(part)
    }
}

/// Decodes a `1:<token>,<token>,...` grants header into a zero-allocation streaming
/// iterator of [`GrantToken`]s.
///
/// Validates the version prefix and every token up front so callers never silently
/// ignore a malformed or unknown token. Returns `None` if the version prefix is missing
/// or any token is invalid.
///
/// `b"1:"` is valid and returns an empty iterator (deny-all).
pub fn decode_tokens(bytes: &[u8]) -> Option<TokenIter<'_>> {
    let rest = bytes.strip_prefix(VERSION_PREFIX)?;
    if !rest.is_empty() {
        for part in rest.split(|&b| b == b',') {
            parse_token(part)?;
        }
    }
    Some(TokenIter { rest })
}

/// Parses a single grant token from UTF-8 bytes (without commas or NUL bytes).
pub fn parse_token(raw: &[u8]) -> Option<GrantToken<'_>> {
    if raw.is_empty() || raw.contains(&0) || raw.contains(&b',') {
        return None;
    }
    let s = str::from_utf8(raw).ok()?;
    parse_token_str(s)
}

/// Parses a single grant token from a string slice.
pub fn parse_token_str(s: &str) -> Option<GrantToken<'_>> {
    if s.is_empty() || s.as_bytes().contains(&0) || s.as_bytes().contains(&b',') {
        return None;
    }
    match s {
        "all" => return Some(GrantToken::All),
        "env" => return Some(GrantToken::EnvAll),
        "env-write" => return Some(GrantToken::EnvWrite),
        "fs" => return Some(GrantToken::FsAll),
        "fs-read" => return Some(GrantToken::FsReadAll),
        "fs-write" => return Some(GrantToken::FsWriteAll),
        "net" => return Some(GrantToken::NetAll),
        "proc" => return Some(GrantToken::ProcAll),
        "time" => return Some(GrantToken::TimeAll),
        _ => {}
    }

    let (kind, arg) = s.split_once('=')?;
    if arg.is_empty() {
        return None;
    }
    match kind {
        "env" => {
            if let Some(prefix) = arg.strip_suffix('*') {
                Some(GrantToken::EnvPrefix(prefix))
            } else {
                Some(GrantToken::EnvKey(arg))
            }
        }
        "fs" => Some(GrantToken::Fs(arg)),
        "fs-read" => Some(GrantToken::FsRead(arg)),
        "fs-write" => Some(GrantToken::FsWrite(arg)),
        "net" => {
            let (host, port) = parse_net_target(arg)?;
            Some(GrantToken::NetHost { host, port })
        }
        "proc" => Some(GrantToken::Proc(arg)),
        "time" => Some(GrantToken::TimeFixed(parse_i64(arg.as_bytes())?)),
        _ => None,
    }
}

/// Encodes a single [`GrantToken`] into `buf`.
pub fn encode_token(buf: &mut impl Write, token: GrantToken<'_>) -> fmt::Result {
    match token {
        GrantToken::All => buf.write_str("all"),
        GrantToken::EnvAll => buf.write_str("env"),
        GrantToken::EnvKey(key) => {
            buf.write_str("env=")?;
            buf.write_str(key)
        }
        GrantToken::EnvPrefix(prefix) => {
            buf.write_str("env=")?;
            buf.write_str(prefix)?;
            buf.write_char('*')
        }
        GrantToken::EnvWrite => buf.write_str("env-write"),
        GrantToken::FsAll => buf.write_str("fs"),
        GrantToken::Fs(path) => {
            buf.write_str("fs=")?;
            buf.write_str(path)
        }
        GrantToken::FsReadAll => buf.write_str("fs-read"),
        GrantToken::FsRead(path) => {
            buf.write_str("fs-read=")?;
            buf.write_str(path)
        }
        GrantToken::FsWriteAll => buf.write_str("fs-write"),
        GrantToken::FsWrite(path) => {
            buf.write_str("fs-write=")?;
            buf.write_str(path)
        }
        GrantToken::NetAll => buf.write_str("net"),
        GrantToken::NetHost { host, port: None } => {
            buf.write_str("net=")?;
            buf.write_str(host)
        }
        GrantToken::NetHost { host, port: Some(port) } => {
            buf.write_str("net=")?;
            if host.contains(':') && !host.starts_with('[') {
                buf.write_char('[')?;
                buf.write_str(host)?;
                buf.write_str("]:")?;
            } else {
                buf.write_str(host)?;
                buf.write_char(':')?;
            }
            write_u16(buf, port)
        }
        GrantToken::ProcAll => buf.write_str("proc"),
        GrantToken::Proc(prog) => {
            buf.write_str("proc=")?;
            buf.write_str(prog)
        }
        GrantToken::TimeAll => buf.write_str("time"),
        GrantToken::TimeFixed(secs) => {
            buf.write_str("time=")?;
            write_i64(buf, secs)
        }
    }
}

/// Encodes a full `1:<token>,<token>,...` wire header into `buf`.
///
/// An empty iterator encodes `"1:"` (deny-all).
pub fn encode_header<'a>(
    buf: &mut impl Write,
    tokens: impl IntoIterator<Item = GrantToken<'a>>,
) -> fmt::Result {
    buf.write_str("1:")?;
    let mut first = true;
    for token in tokens {
        if !first {
            buf.write_char(',')?;
        }
        first = false;
        encode_token(buf, token)?;
    }
    Ok(())
}

/// Parses `<HOST>`, `<HOST>:<PORT>`, `[<IPV6>]`, or `[<IPV6>]:<PORT>`.
fn parse_net_target(s: &str) -> Option<(&str, Option<u16>)> {
    if s.is_empty() {
        return None;
    }
    if let Some(after_open) = s.strip_prefix('[') {
        let (host, rest) = after_open.split_once(']')?;
        if host.is_empty() || host.contains('[') || host.contains(']') {
            return None;
        }
        if rest.is_empty() {
            return Some((host, None));
        }
        let port_s = rest.strip_prefix(':')?;
        let port = parse_u16(port_s.as_bytes())?;
        return Some((host, Some(port)));
    }

    if s.contains('[') || s.contains(']') {
        return None;
    }

    match s.find(':') {
        None => Some((s, None)),
        Some(first) => {
            if s.rfind(':') == Some(first) {
                // Single colon: `<HOST>:<PORT>`.
                let host = &s[..first];
                let port_s = &s[first + 1..];
                if host.is_empty() {
                    return None;
                }
                let port = parse_u16(port_s.as_bytes())?;
                Some((host, Some(port)))
            } else {
                // Multiple colons without brackets: bare IPv6 literal with no port.
                Some((s, None))
            }
        }
    }
}

fn parse_u16(bytes: &[u8]) -> Option<u16> {
    if bytes.is_empty() {
        return None;
    }
    let mut acc: u16 = 0;
    for &b in bytes {
        if !b.is_ascii_digit() {
            return None;
        }
        acc = acc.checked_mul(10)?.checked_add((b - b'0') as u16)?;
    }
    Some(acc)
}

fn parse_i64(bytes: &[u8]) -> Option<i64> {
    if bytes.is_empty() {
        return None;
    }
    let (negative, digits) = match bytes[0] {
        b'-' => (true, &bytes[1..]),
        _ => (false, bytes),
    };
    if digits.is_empty() {
        return None;
    }
    // Accumulate below zero so `i64::MIN` parses without overflow.
    let mut acc: i64 = 0;
    for &b in digits {
        if !b.is_ascii_digit() {
            return None;
        }
        acc = acc.checked_mul(10)?.checked_sub((b - b'0') as i64)?;
    }
    if negative { Some(acc) } else { acc.checked_neg() }
}

fn write_u16(buf: &mut impl Write, mut n: u16) -> fmt::Result {
    let mut digits = [0u8; 5];
    let mut len = 0;
    loop {
        digits[len] = b'0' + (n % 10) as u8;
        len += 1;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    while len > 0 {
        len -= 1;
        buf.write_char(digits[len] as char)?;
    }
    Ok(())
}

fn write_i64(buf: &mut impl Write, n: i64) -> fmt::Result {
    if n < 0 {
        buf.write_char('-')?;
    }
    let mut digits = [0u8; 20];
    let mut len = 0;
    let mut left = n.unsigned_abs();
    loop {
        digits[len] = b'0' + (left % 10) as u8;
        len += 1;
        left /= 10;
        if left == 0 {
            break;
        }
    }
    while len > 0 {
        len -= 1;
        buf.write_char(digits[len] as char)?;
    }
    Ok(())
}
