//! The redirect policy: which `Location`s are followed, and how many. By default a redirect
//! stays on its scheme (never `https` to `http`), may change host (crates.io sends downloads to
//! its CDN, GitHub sends archives to `codeload`), and is followed at most a fixed number of
//! times, so a loop is a typed refusal ([`Why::RedirectsOver`]), not a hang.
//!
//! A `Location` is followed when it is an absolute URL, a scheme-relative `//authority/path`
//! or an absolute path `/path`; a relative path (`../x`) is refused ([`Why::Location`]): no
//! server blaze fetches from sends one, and resolving one needs the base's path, which a
//! redirect's target should not lean on. The fragment is dropped.

#![blaze::sans_io]

use crate::error::Why;

/// The policy: every field is the caller's choice.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Redirects {
    /// The most redirects followed for one request.
    pub most: u8,
    /// Whether HTTP may redirect to HTTPS. HTTPS may never downgrade to HTTP.
    pub cross_scheme: bool,
    /// Whether a redirect may change scheme, host or effective port. A scheme change
    /// also requires `cross_scheme`.
    pub cross_origin: bool,
}

/// A scheme and an authority (`host` or `host:port`), as the request was sent to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Origin<'a> {
    pub scheme: &'a str,
    pub authority: &'a str,
}

/// Where a redirect goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Hop<'a> {
    pub origin: Origin<'a>,
    /// The path and query, `/` at least.
    pub target: &'a str,
}

/// A request's redirects so far.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Follow {
    policy: Redirects,
    hops: u8,
}

/// Whether `status` is a redirect this client follows.
pub const fn is_redirect(status: u16) -> bool {
    matches!(status, 301 | 302 | 303 | 307 | 308)
}

impl Follow {
    pub const fn new(policy: Redirects) -> Follow {
        Follow { policy, hops: 0 }
    }

    /// Redirects followed so far.
    pub const fn hops(&self) -> u8 {
        self.hops
    }

    /// Where a response of `status` with `location` sends a request sent to `from`: `None` if it
    /// is no redirect, else the next hop, or why it is not followed.
    /// The caller must check its permissions for each destination and drop credentials
    /// (including Authorization and Cookie) on an origin change. A hop carries no headers.
    pub fn next<'a>(&mut self, from: Origin<'a>, status: u16, location: Option<&'a [u8]>) -> Result<Option<Hop<'a>>, Why> {
        if !is_redirect(status) {
            return Ok(None);
        }
        let location = location.ok_or(Why::NoLocation)?;
        if self.hops >= self.policy.most {
            return Err(Why::RedirectsOver { most: self.policy.most });
        }
        let source = endpoint(from).ok_or(Why::Location)?;
        let hop = parse(from, location)?;
        let destination = endpoint(hop.origin).ok_or(Why::Location)?;
        let change = !hop.origin.scheme.eq_ignore_ascii_case(from.scheme);
        if change && (!self.policy.cross_scheme || from.scheme.eq_ignore_ascii_case("https")) {
            return Err(Why::RedirectScheme);
        }
        if !self.policy.cross_origin && (change || !source.same(destination)) {
            return Err(Why::RedirectOrigin);
        }
        self.hops = self.hops.checked_add(1).ok_or(Why::RedirectsOver { most: self.policy.most })?;
        Ok(Some(hop))
    }
}

/// RFC 3986 sections 3.3–3.5. Path, query and fragment together admit `pchar`,
/// slash and question mark. Leave encoded delimiters encoded.
pub(crate) fn valid_path_query(text: &str) -> bool {
    let mut bytes = text.bytes();
    while let Some(b) = bytes.next() {
        if b == b'%' {
            if !bytes.next().is_some_and(|digit| digit.is_ascii_hexdigit())
                || !bytes.next().is_some_and(|digit| digit.is_ascii_hexdigit())
            {
                return false;
            }
        } else if !b.is_ascii_alphanumeric() && !b"-._~!$&'()*+,;=:@/?".contains(&b) {
            return false;
        }
    }
    true
}

/// Separate an authority from the path and query after the URI's double slash.
pub(crate) fn split_authority(rest: &str) -> Option<(&str, &str)> {
    let end = rest.find(['/', '?']).unwrap_or(rest.len());
    rest.get(..end).zip(rest.get(end..))
}

fn parse<'a>(from: Origin<'a>, location: &'a [u8]) -> Result<Hop<'a>, Why> {
    let text = core::str::from_utf8(location).map_err(Why::LocationEncoding)?;
    let text = match text.split_once('#') {
        Some((url, fragment)) if valid_path_query(fragment) => url,
        Some(_) => return Err(Why::Location),
        None => text,
    };
    let (scheme, rest) = match text.strip_prefix("//") {
        Some(rest) => (from.scheme, rest),
        None if text.starts_with('/') => {
            if !valid_path_query(text) {
                return Err(Why::Location);
            }
            return Ok(Hop { origin: from, target: text });
        }
        None => text.split_once("://").ok_or(Why::Location)?,
    };
    let (authority, tail) = split_authority(rest).ok_or(Why::Location)?;
    let target = match tail {
        "" => "/",
        t if t.starts_with('?') || !valid_path_query(t) => return Err(Why::Location),
        t => t,
    };
    Ok(Hop { origin: Origin { scheme, authority }, target })
}

enum Host<'a> {
    Name(&'a str),
    V6(core::net::Ipv6Addr),
}

pub(crate) struct Endpoint<'a> {
    host: Host<'a>,
    port: u16,
}

impl Endpoint<'_> {
    pub(crate) fn same(&self, other: Endpoint<'_>) -> bool {
        self.port == other.port && match (&self.host, &other.host) {
            (Host::Name(a), Host::Name(b)) => a.eq_ignore_ascii_case(b),
            (Host::V6(a), Host::V6(b)) => a == b,
            (Host::Name(_), Host::V6(_)) | (Host::V6(_), Host::Name(_)) => false,
        }
    }
}

/// Whether an authority is accepted by the request writer as a Host field.
pub fn valid_authority(authority: &str) -> bool {
    endpoint(Origin { scheme: "http", authority }).is_some()
}

/// The Host field and URL authorities accept the same host and optional decimal port.
/// Userinfo and encoded delimiters are outside that grammar.
pub(crate) fn endpoint<'a>(origin: Origin<'a>) -> Option<Endpoint<'a>> {
    let default = if origin.scheme.eq_ignore_ascii_case("https") {
        443
    } else if origin.scheme.eq_ignore_ascii_case("http") {
        80
    } else {
        return None;
    };
    let authority = origin.authority;
    let (host, suffix) = if let Some(rest) = authority.strip_prefix('[') {
        let (literal, suffix) = rest.split_once(']')?;
        let address = match literal.parse::<core::net::Ipv6Addr>() {
            Ok(address) => address,
            Err(_) => return None,
        };
        (Host::V6(address), suffix)
    } else {
        let end = authority.find(':').unwrap_or(authority.len());
        let (host, suffix) = (authority.get(..end)?, authority.get(end..)?);
        let name = host.strip_suffix('.').unwrap_or(host);
        if name.split('.').any(|label| {
            label.is_empty() || label.starts_with('-') || label.ends_with('-')
                || !label.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
        }) {
            return None;
        }
        (Host::Name(host), suffix)
    };
    let port = if suffix.is_empty() {
        default
    } else {
        let digits = suffix.strip_prefix(':')?;
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        match digits.parse::<u16>() {
            Ok(port) if port != 0 => port,
            Ok(_) | Err(_) => return None,
        }
    };
    Some(Endpoint { host, port })
}

#[test]
fn redirect_checks_uri_bytes_before_discarding_the_fragment() {
    let mut follow = Follow::new(Redirects { most: 2, cross_scheme: false, cross_origin: false });
    let from = Origin { scheme: "HTTP", authority: "example.test:80" };
    for bad in ["/a%", "//example.test/%0", "/%gg", "/x#%", "/x#f#f", "/x#f\r", "/x\n", "/x|y"] {
        assert_eq!(follow.next(from, 302, Some(bad.as_bytes())), Err(Why::Location));
    }
    assert_eq!(follow.hops(), 0);
    assert!(matches!(
        follow.next(from, 302, Some(b"http://EXAMPLE.TEST/%2F?q=%3F#%23")),
        Ok(Some(Hop { target: "/%2F?q=%3F", .. }))
    ));
    let v6 = Origin { scheme: "https", authority: "[::1]" };
    assert!(matches!(
        follow.next(v6, 307, Some(b"//[0:0:0:0:0:0:0:1]:443/")),
        Ok(Some(_))
    ));
}
