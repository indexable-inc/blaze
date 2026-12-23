//! A UI view's navigation lock, sans IO (README.md, "UI views"): the origin a UI view was opened at, and whether a
//! top-level navigation stays inside it. A `file://` page's origin is its own file (the path, percent-escapes decoded,
//! the query and fragment ignored): one file of the app's may not walk to another file on disk. An `http`/`https`
//! page's is its scheme, host and port (the port the scheme implies when none is written). No other scheme opens a UI
//! view.
//!
//! A url is read once into [`Read`], borrowed from its text; [`Origin::of`] keeps one in the caller's allocator, and
//! [`Origin::admits`] compares a navigation's without allocating.
#![blaze::sans_io]

use blaze_own::{AllocFailure, String};
use blaze_text::{Put, PutDisplay, Show, Writes};

use core::alloc::Allocator;
use harness_proto::OwnedVec;

/// Where a UI view may be.
#[cfg_attr(test, derive(Debug))]
pub enum Origin<A: Allocator + Copy> {
    /// One file, its path decoded.
    File(OwnedVec<u8, A>),
    /// The host lowercased.
    Http { https: bool, host: String<A>, port: u16 },
}

/// A url read, borrowed from its text.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug))]
enum Read<'u> {
    /// The path as written, escapes not yet decoded.
    File(&'u str),
    /// The host as written (any case).
    Http { https: bool, host: &'u str, port: u16 },
}

/// Why a url opens no UI view.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Why<'u> {
    NoScheme,
    ControlChar,
    FileHost(&'u str),
    NoPath,
    InvalidFilePath,
    OpenBracket,
    NoHost,
    InvalidHost(&'u str),
    /// A port that is not a number from 0 to 65535.
    Port(&'u str, core::num::ParseIntError),
    Scheme(&'u str),
}

/// A url a UI view cannot open at, naming it.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct OriginError<'u> {
    pub url: &'u str,
    pub why: Why<'u>,
}

impl Show for OriginError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("a UI view cannot open at ").str(self.url).str(": ");
        match &self.why {
            Why::NoScheme => out.str("it has no scheme (a UI view is file://, http:// or https://)"),
            Why::ControlChar => out.str("it contains an ASCII control character"),
            Why::FileHost(host) => out.str("a file url names the host ").str(host),
            Why::NoPath => out.str("a file url with no path"),
            Why::InvalidFilePath => out.str("a file url path contains a traversal segment, backslash, or control byte"),
            Why::OpenBracket => out.str("an IPv6 host with no closing bracket"),
            Why::NoHost => out.str("it names no host"),
            Why::InvalidHost(host) => out.str("its host/port ").escaped(host).str(" is invalid"),
            Why::Port(p, error) => out.str("its port ").escaped(p).str(" is not a number from 0 to 65535: ").put_display(error),
            Why::Scheme(s) => out.str("its scheme is ").str(s).str(" (a UI view is file://, http:// or https://)"),
        };
    }
}

/// [`Origin::of`]'s failure: the url refused, or the allocator out of memory.
#[cfg_attr(test, derive(Debug))]
pub enum OfError<'u> {
    Url(OriginError<'u>),
    Alloc(AllocFailure),
}

impl Show for OfError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Url(e) => e.show(out),
            Self::Alloc(_) => {
                out.str("out of memory keeping a UI view's origin");
            }
        }
    }
}

/// `s` with its `%XX` escapes decoded (a `%` not followed by two hex digits is kept as it is), byte by byte.
fn unescaped(s: &str) -> impl Iterator<Item = u8> + '_ {
    let b = s.as_bytes();
    let mut i = 0;
    core::iter::from_fn(move || {
        let c = *b.get(i)?;
        let hex = |c: u8| char::from(c).to_digit(16);
        if c == b'%' {
            if let (Some(i1), Some(i2)) = (i.checked_add(1), i.checked_add(2)) {
                if let (Some(hi), Some(lo)) = (b.get(i1).copied().and_then(hex), b.get(i2).copied().and_then(hex)) {
                    i = i.saturating_add(3);
                    return Some(u8::try_from(hi * 16 + lo).unwrap_or(c));
                }
            }
        }
        i = i.saturating_add(1);
        Some(c)
    })
}

/// Validate a decoded `file://` path without allocating: must start with `/`, and hold no NUL/control bytes,
/// backslashes, or `.` / `..` traversal segments (even when percent-encoded).
fn valid_file_path(path: &str) -> bool {
    let mut bytes = unescaped(path);
    if bytes.next() != Some(b'/') {
        return false;
    }
    // 0 = segment start, 1 = ".", 2 = "..", 3 = ordinary segment
    let mut seg: u8 = 0;
    for b in bytes {
        if b < 0x20 || b == 0x7f || b == b'\\' {
            return false;
        }
        if b == b'/' {
            if seg == 1 || seg == 2 {
                return false;
            }
            seg = 0;
        } else if b == b'.' {
            seg = match seg {
                0 => 1,
                1 => 2,
                _ => 3,
            };
        } else {
            seg = 3;
        }
    }
    seg != 1 && seg != 2
}

/// Reads `url`.
fn read(url: &str) -> Result<Read<'_>, OriginError<'_>> {
    let bad = |why| OriginError { url, why };
    if url.bytes().any(|b| b < 0x20 || b == 0x7f) {
        return Err(bad(Why::ControlChar));
    }
    let (scheme, rest) = url.split_once("://").ok_or(bad(Why::NoScheme))?;
    let rest = rest.split(['?', '#']).next().unwrap_or("");
    if scheme.eq_ignore_ascii_case("file") {
        // file:///p, or file://localhost/p: no other host names a file here.
        if rest.contains('\\') {
            return Err(bad(Why::InvalidFilePath));
        }
        let i = rest.find('/').unwrap_or(rest.len());
        let host = rest.get(..i).ok_or(bad(Why::NoPath))?;
        let path = rest.get(i..).ok_or(bad(Why::NoPath))?;
        if !(host.is_empty() || host.eq_ignore_ascii_case("localhost")) {
            return Err(bad(Why::FileHost(host)));
        }
        if path.is_empty() {
            return Err(bad(Why::NoPath));
        }
        if !valid_file_path(path) {
            return Err(bad(Why::InvalidFilePath));
        }
        return Ok(Read::File(path));
    }
    let https = scheme.eq_ignore_ascii_case("https");
    if !https && !scheme.eq_ignore_ascii_case("http") {
        return Err(bad(Why::Scheme(scheme)));
    }
    // Split authority on both '/' and '\' to match WHATWG URL / Chromium parsing and prevent `evil.com\@allowed/` bypasses.
    let authority = rest.split(['/', '\\']).next().unwrap_or("");
    if authority.bytes().any(|b| b <= 0x20) {
        return Err(bad(Why::InvalidHost(authority)));
    }
    let hostport = authority.rsplit_once('@').map_or(authority, |(_, h)| h);
    // A bracketed IPv6 host keeps its colons; the port is after the bracket.
    let (host, port) = match hostport.strip_prefix('[') {
        Some(v6) => {
            let (h, after) = v6.split_once(']').ok_or(bad(Why::OpenBracket))?;
            if h.parse::<core::net::Ipv6Addr>().is_err() {
                return Err(bad(Why::InvalidHost(hostport)));
            }
            let port = if after.is_empty() {
                None
            } else if let Some(p) = after.strip_prefix(':') {
                Some(p)
            } else {
                return Err(bad(Why::InvalidHost(hostport)));
            };
            (h, port)
        }
        None => {
            let (h, port) = match hostport.rsplit_once(':') {
                Some((h, p)) => (h, Some(p)),
                None => (hostport, None),
            };
            if h.is_empty() {
                return Err(bad(Why::NoHost));
            }
            if h.bytes().any(|b| matches!(b, b':' | b'[' | b']' | b'\\' | b'@' | b'%' | 0..=0x20 | 0x7f)) {
                return Err(bad(Why::InvalidHost(hostport)));
            }
            (h, port)
        }
    };
    let port = match port.filter(|p| !p.is_empty()) {
        Some(p) if p.starts_with('+') => return Err(bad(Why::InvalidHost(hostport))),
        Some(p) => p.parse::<u16>().map_err(|error| bad(Why::Port(p, error)))?,
        None if https => 443,
        None => 80,
    };
    Ok(Read::Http { https, host, port })
}

impl<A: Allocator + Copy> Origin<A> {
    /// The origin of `url`, the first url of a UI view, kept in `alloc`.
    ///
    /// # Errors
    /// A url that is not `file://`, `http://` or `https://`, or one whose host or port cannot be read, naming it; or
    /// `alloc` out of memory.
    pub fn of(url: &str, alloc: A) -> Result<Self, OfError<'_>> {
        match read(url).map_err(OfError::Url)? {
            Read::File(path) => {
                let mut bytes = OwnedVec::new_in(alloc);
                bytes.try_reserve(path.len()).map_err(OfError::Alloc)?;
                bytes.extend(unescaped(path));
                Ok(Self::File(bytes))
            }
            Read::Http { https, host, port } => {
                let mut lower = String::new_in(alloc);
                lower.try_reserve(host.len()).map_err(OfError::Alloc)?;
                lower.extend(host.chars().map(|c| c.to_ascii_lowercase()));
                Ok(Self::Http { https, host: lower, port })
            }
        }
    }

    /// Whether a top-level navigation to `url` stays in this origin.
    #[must_use]
    pub fn admits(&self, url: &str) -> bool {
        match (self, read(url)) {
            (Self::File(mine), Ok(Read::File(path))) => unescaped(path).eq(mine.iter().copied()),
            (Self::Http { https, host, port }, Ok(Read::Http { https: h, host: n, port: p })) => {
                *https == h && *port == p && host.as_str().eq_ignore_ascii_case(n)
            }
            (Self::File(_), Ok(Read::Http { .. }) | Err(_)) | (Self::Http { .. }, Ok(Read::File(_)) | Err(_)) => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::TestHeap;

    fn of(url: &'static str) -> Result<Origin<TestHeap>, OfError<'static>> {
        Origin::of(url, TestHeap)
    }

    #[test]
    fn a_file_page_is_its_own_file() -> Result<(), OfError<'static>> {
        let o = of("file:///Users/a/web/dist/index.html")?;
        assert!(o.admits("file:///Users/a/web/dist/index.html#lesson"));
        assert!(o.admits("file:///Users/a/web/dist/index.html?mock=start"));
        assert!(o.admits("file://localhost/Users/a/web/dist/index.html"));
        assert!(o.admits("FILE:///Users/a/web/dist/%69ndex.html"), "escapes are decoded, the scheme's case ignored");
        assert!(!o.admits("file:///Users/a/web/dist/other.html"));
        assert!(!o.admits("file:///etc/passwd"));
        assert!(!o.admits("https://example.com/"));
        assert!(!o.admits("about:blank"));
        Ok(())
    }

    #[test]
    fn an_http_page_is_its_scheme_host_and_port() -> Result<(), OfError<'static>> {
        let o = of("http://localhost:5173/?mock=start")?;
        assert!(o.admits("http://localhost:5173/"));
        assert!(o.admits("http://LOCALHOST:5173/lesson/2#x"));
        assert!(!o.admits("http://localhost:5174/"));
        assert!(!o.admits("https://localhost:5173/"));
        assert!(!o.admits("http://127.0.0.1:5173/"));
        let d = of("https://example.com")?;
        assert!(d.admits("https://example.com:443/a"), "the port the scheme implies");
        assert!(d.admits("https://user@example.com/"));
        assert!(!d.admits("http://example.com/"));
        assert!(matches!(of("http://[::1]:8080/")?, Origin::Http { https: false, host, port: 8080 } if host.as_str() == "::1"));
        assert!(matches!(of("http://Example.COM/")?, Origin::Http { host, .. } if host.as_str() == "example.com"), "the host is kept lowercased");
        Ok(())
    }

    #[test]
    fn other_schemes_and_broken_urls_are_refused() -> Result<(), &'static str> {
        for url in ["about:blank", "chrome://extensions", "data:text/html,x", "file://host/p", "file://", "http://", "http://h:99999/", "http://[::1/"] {
            let Err(OfError::Url(e)) = Origin::of(url, TestHeap) else { return Err(url) };
            assert_eq!(e.url, url);
            let text = blaze_text::Shown(e).to_string();
            assert!(text.contains(url), "{text}");
        }
        Ok(())
    }

    #[test]
    fn backslash_authority_ipv6_suffix_and_control_chars_cannot_bypass_origin() -> Result<(), OfError<'static>> {
        let o = of("http://localhost:5173/")?;
        assert!(!o.admits(r"http://evil.com\@localhost:5173/"));
        assert!(!o.admits("http://localhost:+5173/"));
        assert!(!o.admits("http://localhost\t:5173/"));
        assert!(!o.admits("http://evil.com\n@localhost:5173/"));
        assert!(!o.admits("http://a:b:5173/"));

        let v6 = of("http://[::1]/")?;
        assert!(!v6.admits("http://[::1]evil.com/"));
        assert!(!v6.admits("http://[::1]garbage:80/"));
        assert!(!v6.admits("http://[abc]/"));
        assert!(matches!(
            Origin::of("http://[abc]/", TestHeap),
            Err(OfError::Url(OriginError { why: Why::InvalidHost("[abc]"), .. }))
        ));

        for bad in [
            "http://[::1]evil.com/",
            "http://[abc]/",
            "http://localhost:+8080/",
            "http://a:b:80/",
            "http://local host/",
            "http://localhost/\x00",
            "http://localhost\t/",
        ] {
            assert!(Origin::of(bad, TestHeap).is_err(), "expected {bad} to be refused");
        }
        Ok(())
    }

    #[test]
    fn file_path_traversal_nul_and_backslash_are_refused() -> Result<(), OfError<'static>> {
        let o = of("file:///Users/a/web/dist/index.html")?;
        assert!(!o.admits("file:///Users/a/web/dist/../dist/index.html"));
        assert!(!o.admits("file:///Users/a/web/dist/%2e%2e/dist/index.html"));
        assert!(!o.admits("file:///Users/a/web/dist/./index.html"));
        assert!(!o.admits("file:///Users/a/web/dist/index.html%00"));
        assert!(!o.admits(r"file:///Users/a/web/dist\index.html"));
        assert!(!o.admits("file:///Users/a/web/dist%5cindex.html"));

        for bad in [
            "file:///Users/a/../etc/passwd",
            "file:///Users/a/%2e%2e/etc/passwd",
            "file:///Users/a/.",
            "file:///Users/a/..",
            "file:///Users/a/index.html%00",
            r"file:///Users\a\index.html",
            "file:///Users/a%5cindex.html",
        ] {
            assert!(Origin::of(bad, TestHeap).is_err(), "expected {bad} to be refused");
        }
        // Legitimate spaces and dotfiles still work.
        let space = of("file:///Users/a/Application%20Support/.app/index.html")?;
        assert!(space.admits("file:///Users/a/Application Support/.app/index.html"));
        Ok(())
    }
}
