//! Addresses as types (docs/plan/design/std.md, "Names are typed, and authority is
//! stored"): a [`Scheme`], an [`Origin`] (a scheme, a host and a port: what bstd's
//! `requests::Http::only` narrows to) and a [`Url`], each checked as it is made. A `Url` of any
//! scheme is what bstd's `opener::Opener` hands to the user's default application; one with an
//! authority also has its [`Url::origin`] and its [`Url::target`], which is what an HTTP request
//! needs.
//!
//! What no URL here holds, each refused by name ([`UrlWhy`]): a user or password before the
//! host, a space, a control byte (NUL, CR, LF among them) or a backslash anywhere, a host that is
//! no [`HostPort`] host (so no `%`-escape, no non-ASCII name: no IDNA, nothing normalised), a
//! port outside 1 to 65535. An IPv6 address is taken in brackets only (`https://[::1]:443/`).

use alloc::{
    borrow::{Cow, ToOwned},
    string::String,
    sync::Arc,
};
use core::fmt;

use crate::host::HostPort;

/// Match blaze-http's head budget. Path, query and fragment share this byte limit.
pub(crate) const URL_MOST: usize = 64 << 10;

#[blaze::pure]
fn bounded_input(raw: &str) -> Result<(), UrlError> {
    if raw.len() > URL_MOST {
        return Err(UrlError { url: String::new(), why: UrlWhy::TooLong });
    }
    Ok(())
}

/// A URL's scheme, in lower case: a letter, then letters, digits, `+`, `-` and `.`
/// (RFC 3986 section 3.1).
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)] // clone: a refcount
pub struct Scheme(Arc<str>);

/// What [`Url::parse`] or [`Scheme::new`] refused.
#[derive(Clone, PartialEq, Eq)] // clone: an error
pub struct UrlError {
    /// Original input, possibly containing credentials. Empty for oversized input.
    /// Omitted from diagnostics.
    pub url: String,
    pub why: UrlWhy,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UrlWhy {
    /// More than 64 KiB, rejected before copying any input.
    TooLong,
    /// No `:` after a scheme.
    NoScheme,
    /// The scheme is empty, does not start with a letter, or holds a byte that is no letter,
    /// digit, `+`, `-` or `.`.
    BadScheme,
    /// Nothing after the scheme's `:`.
    Empty,
    /// Whitespace, a control character, a backslash or an incomplete or invalid percent escape.
    /// An escaped ASCII control or backslash is forbidden as well.
    Forbidden,
    /// A user or password before the host (`user@host`): a secret does not ride in a name.
    UserInfo,
    /// The host and port after `//` are no [`HostPort`].
    BadAuthority,
}

impl UrlWhy {
    /// What is wrong, as a message says it after the URL; it never quotes the URL.
    pub const fn says(self) -> &'static str {
        match self {
            UrlWhy::TooLong => "exceeds 64 KiB",
            UrlWhy::NoScheme => "has no `scheme:`",
            UrlWhy::BadScheme => {
                "has a scheme that is not a letter then letters, digits, `+`, `-` or `.`"
            }
            UrlWhy::Empty => "has nothing after its scheme",
            UrlWhy::Forbidden => "holds whitespace, a control character, a backslash or an invalid percent escape",
            UrlWhy::UserInfo => "names a user before its host: a secret does not ride in a URL",
            UrlWhy::BadAuthority => "has a host or port after `//` that is none",
        }
    }
}

impl fmt::Debug for UrlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UrlError").field("why", &self.why).finish_non_exhaustive()
    }
}

impl fmt::Display for UrlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "URL {}", self.why.says())
    }
}

impl core::error::Error for UrlError {}

/// Whether `raw` is a scheme as written, in either case.
fn is_scheme(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    let Some(first) = bytes.first() else { return false };
    first.is_ascii_alphabetic()
        && bytes.iter().all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'-' | b'.'))
}

impl Scheme {
    /// `raw`, checked and put in lower case.
    #[blaze::pure(trusted = "lowercasing only mutates a freshly allocated Arc<str>")]
    #[blaze::nonblocking]
    pub fn new(raw: &str) -> Result<Scheme, UrlError> {
        bounded_input(raw)?;
        if !is_scheme(raw) {
            // alloc: an error's message.
            return Err(UrlError { url: raw.to_owned(), why: UrlWhy::BadScheme });
        }
        Ok(Self::from_valid(raw))
    }

    fn from_valid(raw: &str) -> Scheme {
        // alloc: lowercase the unique copy in place.
        let mut name = Arc::<str>::from(raw);
        Arc::make_mut(&mut name).make_ascii_lowercase();
        Scheme(name)
    }

    /// `http`.
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn http() -> Scheme {
        // alloc: once per name, its text.
        Scheme(Arc::from("http"))
    }

    /// `https`.
    #[blaze::pure]
    #[blaze::nonblocking]
    pub fn https() -> Scheme {
        // alloc: once per name, its text.
        Scheme(Arc::from("https"))
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// The default port for an HTTP, WebSocket or FTP URL.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn default_port(&self) -> Option<u16> {
        match self.as_str() {
            "http" | "ws" => Some(80),
            "https" | "wss" => Some(443),
            "ftp" => Some(21),
            _ => None,
        }
    }
}

impl fmt::Display for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Scheme({:?})", self.as_str())
    }
}

/// A scheme, a host and a port: whom a request is made to.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)] // clone: refcounts
pub struct Origin {
    scheme: Scheme,
    at: HostPort,
}

impl Origin {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn new(scheme: Scheme, at: HostPort) -> Origin {
        Origin { scheme, at }
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn scheme(&self) -> &Scheme {
        &self.scheme
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn at(&self) -> &HostPort {
        &self.at
    }
}

impl fmt::Display for Origin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}://{}", self.scheme, self.at)
    }
}

/// A URL: a scheme and what follows it. One with an authority (`scheme://host[:port]/..`)
/// also has an [`Origin`] and a target (its path and query).
#[derive(Clone, PartialEq, Eq, Hash)] // clone: refcounts
pub struct Url {
    raw: Arc<str>,
    scheme: Scheme,
    origin: Option<Origin>,
    /// The path and query, `/` when there is none; for a URL with no authority, what follows
    /// the scheme up to the fragment.
    target: Target,
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Target {
    Root,
    InRaw(core::ops::Range<usize>),
    WithSlash(Arc<String>),
}

impl Url {
    /// `raw`, checked: `https://api.stripe.com/v1/charges?limit=3`, `mailto:a@b.example`.
    /// Parsing does not grant permission to open a scheme. Callers must choose which
    /// schemes they allow, especially for `javascript:` and `data:`.
    #[blaze::nonblocking(trusted = "in-memory URL string parsing and Arc<str>/String allocation never block")]
    pub fn parse(raw: &str) -> Result<Url, UrlError> {
        bounded_input(raw)?;
        // alloc: an error's message.
        let refuse = |why| UrlError { url: raw.to_owned(), why };
        let (name, rest) = raw.split_once(':').ok_or_else(|| refuse(UrlWhy::NoScheme))?;
        if !is_scheme(name) {
            return Err(refuse(UrlWhy::BadScheme));
        }
        if rest.is_empty() {
            return Err(refuse(UrlWhy::Empty));
        }
        if rest.chars().any(|ch| ch.is_whitespace() || ch.is_control() || ch == '\\') {
            return Err(refuse(UrlWhy::Forbidden));
        }
        let (authority, tail) = if let Some(after) = rest.strip_prefix("//") {
            let end = after.find(['/', '?', '#']).unwrap_or(after.len());
            if end > after.len() || !after.is_char_boundary(end) {
                return Err(refuse(UrlWhy::BadAuthority));
            }
            let (authority, tail) = after.split_at(end);
            (Some(authority), tail)
        } else {
            (None, rest)
        };
        let scheme = Scheme::from_valid(name);
        let origin = if let Some(host) = authority.filter(|name| !name.is_empty()) {
            if host.contains('@') {
                return Err(refuse(UrlWhy::UserInfo));
            }
            // Even an explicit port cannot give these schemes a network origin.
            if matches!(scheme.as_str(), "javascript" | "data") {
                return Err(refuse(UrlWhy::BadAuthority));
            }
            let at = if host.ends_with(']') || !host.contains(':') {
                let port = scheme.default_port().ok_or_else(|| refuse(UrlWhy::BadAuthority))?;
                HostPort::new(host, port)
            } else {
                HostPort::parse(host)
            };
            let Ok(at) = at else {
                return Err(refuse(UrlWhy::BadAuthority));
            };
            // clone: the origin's scheme, a refcount.
            Some(Origin { scheme: scheme.clone(), at })
        } else if scheme.default_port().is_some() {
            return Err(refuse(UrlWhy::BadAuthority));
        } else {
            None
        };
        // Inspect one escaped octet at a time without allocating a decoded buffer.
        // Reserved delimiters stay escaped and cannot change authority or target boundaries.
        for escape in tail.split('%').skip(1) {
            let [hi, lo, ..] = escape.as_bytes() else {
                return Err(refuse(UrlWhy::Forbidden));
            };
            let (Some(hi), Some(lo)) = (char::from(*hi).to_digit(16), char::from(*lo).to_digit(16)) else {
                return Err(refuse(UrlWhy::Forbidden));
            };
            let octet = hi * 16 + lo;
            if matches!(octet, 0..=31 | 127) || octet == u32::from(b'\\') {
                return Err(refuse(UrlWhy::Forbidden));
            }
        }
        // The suffix begins and ends at UTF-8 boundaries in raw, including for opaque URLs.
        let start = raw.len() - tail.len();
        let tail = tail.split_once('#').map_or(tail, |(target, _)| target);
        let target = if tail.is_empty() {
            Target::Root
        } else if authority.is_none() || tail.starts_with('/') {
            Target::InRaw(start..start + tail.len())
        } else {
            // alloc: only a query immediately after an authority needs an inserted slash.
            let mut path = String::with_capacity((1 + tail.len()).min(4096));
            path.push('/');
            path.push_str(tail);
            Target::WithSlash(Arc::new(path))
        };
        // alloc: once per name, its text.
        Ok(Url { raw: Arc::from(raw), scheme, origin, target })
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_str(&self) -> &str {
        &self.raw
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn scheme(&self) -> &Scheme {
        &self.scheme
    }

    /// Whom it is asked of, when it has an authority.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn origin(&self) -> Option<&Origin> {
        self.origin.as_ref()
    }

    /// Its path and query, `/` when it has none. Dot segments and percent escapes
    /// retain their original spelling. This is not a normalized path for access checks.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn target(&self) -> &str {
        match &self.target {
            Target::Root => "/",
            // Only parse constructs these ranges, at UTF-8 boundaries in this immutable URL.
            Target::InRaw(range) => self.raw.get(range.clone()).unwrap_or_default(),
            Target::WithSlash(path) => path.as_str(),
        }
    }

    /// Resolve literal and percent-encoded dot segments in an absolute path, stopping
    /// at the root. Preserve repeated slashes, escaped separators and the entire query.
    /// Opaque targets pass through. The result is a target within the same origin,
    /// never a URL reference to resolve against another base.
    pub fn normalized_target(&self) -> Cow<'_, str> {
        let target = self.target();
        let (path, query) = target.split_once('?').map_or((target, None), |(p, q)| (p, Some(q)));
        let Some(rest) = path.strip_prefix('/') else {
            return Cow::Borrowed(target);
        };
        if !rest.split('/').any(|segment| dot_segment(segment).is_some()) {
            return Cow::Borrowed(target);
        }
        // alloc: every slash and segment comes from the bounded target. Each popped
        // character is discarded once, even for a long run of parent segments.
        let mut result = String::with_capacity(target.len());
        let mut segments = rest.split('/').peekable();
        while let Some(segment) = segments.next() {
            if let Some(dot) = dot_segment(segment) {
                if dot == Dot::Parent {
                    while let Some(ch) = result.pop() {
                        if ch == '/' {
                            break;
                        }
                    }
                }
                if segments.peek().is_none() {
                    result.push('/');
                }
            } else {
                result.push('/');
                result.push_str(segment);
            }
        }
        if let Some(query) = query {
            result.push('?');
            result.push_str(query);
        }
        Cow::Owned(result)
    }
}

#[derive(PartialEq, Eq)]
enum Dot {
    Current,
    Parent,
}

#[blaze::pure]
fn dot_segment(segment: &str) -> Option<Dot> {
    fn after_dot(text: &str) -> Option<&str> {
        text.strip_prefix('.').or_else(|| text.strip_prefix("%2e")).or_else(|| text.strip_prefix("%2E"))
    }
    let rest = after_dot(segment)?;
    if rest.is_empty() {
        Some(Dot::Current)
    } else {
        after_dot(rest).filter(|tail| tail.is_empty()).map(|_| Dot::Parent)
    }
}

impl fmt::Display for Url {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for Url {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Url({:?})", self.as_str())
    }
}

impl TryFrom<&str> for Url {
    type Error = UrlError;

    #[blaze::nonblocking]
    fn try_from(raw: &str) -> Result<Url, UrlError> {
        Url::parse(raw)
    }
}
