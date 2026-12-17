//! Driver: the thin HTTP driver, a [`Bucket`] over blaze-http's client on its driver on
//! blaze-core's effects (`blaze_http::driver`, a thread of its own; no async runtime). It does
//! IO and nothing else: what to ask is the machines'.
//!
//! - A read (GET, HEAD) of a public object goes to the bucket's public address unsigned, with
//!   no credential at all: the public cache is read anonymously.
//! - Everything else (every write, and reads of an organisation's namespace) goes to the S3
//!   endpoint, signed ([`crate::s3::sign`]); with no endpoint or credentials it is answered
//!   [`Reply::Failed`] naming the setting ([`Unsigned`]), and nothing is sent.
//! - Each ask runs under its own deadline, kept by the driver on its clock, and is answered
//!   [`Reply::TimedOut`] past it. Nothing is asked again, and redirects are not followed (an
//!   S3 answer never needs one).
//! - No header, address with a query, or body is ever logged or put in a reply: a failure says
//!   the object, the status and the client's kind of error.
//!
//! The wait for answers ([`Bucket::wait`]) is one timed receive, `blaze_http::mailbox::answer`,
//! named (every-wait-says-what) and bounded by the earliest deadline in flight plus
//! [`ANSWER_SLACK`]: the driver answers every ask by its deadline, so a wait past that is the
//! driver's failure, and every ask in flight is answered with it.
//!
//! Nothing here is ambient: the environment (TLS roots, proxies) is the caller's [`EnvView`],
//! and both clocks are the caller's ([`Clock`]). `std` is named by path for what forces it:
//! blaze-core's `Places` (std's `OsStr`), and the tickets file (`std::fs`, `std::io`,
//! `std::path`). The client lives on the driver's thread, so what it holds and hands back is in
//! a `SharedAlloc<'static>` (blaze-http's `Fetched<'static>`); each answer is copied into the
//! machines' allocator `'a` as it is taken (blaze-own has no move between the two).

use core::{fmt, time::Duration};
#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;

use blaze_core::chan::{self, Receiver, Sender};
use blaze_http::{
    Client, Config, ConfigOpts, Method, Proxies, Range, Request, Var,
    driver::{Fetched, Handle},
    mailbox,
};
use blaze_own::{Alloc, AllocFailure, BTreeMap, DropWith, EnvView, FixedString, FixedVec, LinearGuard, OsStr, SharedAlloc, String, Vec, cap, format_in, format_into};

use crate::{
    bucket::{Asked, Asks, Bucket, Cond, Counts, Failure, Misuse, Op, Payload, Replies, Reply, Ticket},
    http3,
    name::ObjectName,
    s3,
    settings::{Credentials, FileWhy, Place, Settings, TRANSPORT_SETTING, Transport, as_path, joined, read_secret},
};

/// The most bytes an S3 answer that is not an object may be (XML of a multipart upload).
pub const XML_MOST: u64 = crate::wide(s3::XML_MOST);

// The largest object read whole is a plain segment. A response must also
// fit a single allocation on the target.
const OBJECT_MOST: u64 = blaze_keyed::store::SEGMENT_MOST;

/// How long past the earliest deadline in flight [`Bucket::wait`] waits for the driver's
/// answer: the driver's clock and this one read the same time apart by at most this.
pub const ANSWER_SLACK: Duration = Duration::from_secs(1);

/// What the client says it is.
pub const USER_AGENT: &str = "blaze (https://github.com/indexable-inc/blaze)";

/// The two clocks the driver reads, handed in by the binary's entry (rule 75).
#[derive(Clone, Copy)]
pub struct Clock<'c> {
    /// Time since a fixed start, never going back: the deadlines' clock.
    pub since_start: &'c dyn Fn() -> Duration,
    /// The time SigV4 signs, in Unix seconds.
    pub unix_s: &'c dyn Fn() -> u64,
}

impl fmt::Debug for Clock<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Clock")
    }
}

/// Where requests go and with what.
#[derive(Clone, Debug)]
pub struct Access<'a> {
    pub endpoint: Option<String<Alloc<'a>>>,
    pub bucket: Option<String<Alloc<'a>>>,
    pub public_url: Option<String<Alloc<'a>>>,
    pub credentials: Option<Credentials<'a>>,
}

/// What an answer is read as.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Want {
    Get { ranged: bool },
    Head,
    Put,
    Begin,
    Part,
    Finish,
}

/// The precondition header of `cond`, if it has one.
fn cond_header<'c>(cond: &'c Cond<'_>) -> Option<(&'static str, &'c str)> {
    match cond {
        Cond::Any => None,
        Cond::Absent => Some(("if-none-match", "*")),
        Cond::Matches(etag) => Some(("if-match", etag.as_str())),
    }
}

/// Whether `op` is an anonymous read: a GET or HEAD of a public object, sent unsigned to the
/// public address (over HTTP/3 when `bucket.transport` says so, [`crate::http3`]).
pub fn anonymous(op: &Op<'_>) -> bool {
    matches!(op, Op::Get { .. } | Op::Head { .. }) && op.name().starts_with("public/")
}

/// ObjectName::cut is for diagnostics and can contain unvalidated text.
pub(crate) fn valid_request(op: &Op<'_>) -> bool {
    let name = op.name();
    if name.is_cut() || !crate::name::valid_object(name) || op.receives().max(op.sends()) > OBJECT_MOST.min(crate::wide(usize::MAX >> 1)) {
        return false;
    }
    let valid_cond = |cond: &Cond<'_>| match cond {
        Cond::Any | Cond::Absent => true,
        Cond::Matches(tag) => valid_etag(tag),
    };
    match op {
        // The HTTP/3 encoder computes the exclusive end before subtracting one.
        Op::Get { range: Some((at, len)), most, .. } => *len != 0 && len <= most && at.checked_add(*len).is_some(),
        Op::Part { upload, number, .. } => s3::valid_upload(upload) && (1..=10_000).contains(number),
        Op::Finish { upload, parts, cond, .. } => {
            s3::valid_upload(upload) && (1..=10_000).contains(&parts.len())
                && parts.iter().all(|(n, tag)| (1..=10_000).contains(n) && valid_etag(tag))
                && parts.iter().zip(parts.iter().skip(1)).all(|(a, b)| a.0 < b.0)
                && valid_cond(cond)
        }
        Op::Put { cond, .. } => valid_cond(cond),
        Op::Get { range: None, .. } | Op::Head { .. } | Op::Begin { .. } => true,
    }
}

fn valid_etag(tag: &str) -> bool {
    tag.len() <= 1024 && tag.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
        .is_some_and(|s| s.bytes().all(|b| b.is_ascii_graphic() && b != b'"'))
}

/// A request that must be signed and cannot be: the object, and which settings are missing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unsigned {
    /// The precise signing or allocation failure, when settings were present.
    pub detail: Option<s3::Error>,
    pub object: ObjectName,
    pub no_endpoint: bool,
    pub no_bucket: bool,
    pub no_credentials: bool,
    /// An anonymous read, which `bucket.public_url` would have served unsigned.
    pub anonymous: bool,
}

impl fmt::Display for Unsigned {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(detail) = self.detail {
            return write!(f, "{}: {detail}", self.object);
        }
        if !self.no_endpoint && !self.no_bucket && !self.no_credentials {
            return f.write_str("invalid cache request address, object, range or header");
        }
        write!(f, "{}: a signed request needs ", self.object)?;
        let missing = [
            (self.no_endpoint, "bucket.endpoint (BLAZE_CACHE_ENDPOINT)"),
            (self.no_bucket, "bucket.name (BLAZE_CACHE_BUCKET)"),
            (self.no_credentials, "the access key (BLAZE_CACHE_ACCESS_KEY_ID, BLAZE_CACHE_SECRET_ACCESS_KEY)"),
            (self.anonymous, "or bucket.public_url (BLAZE_CACHE_PUBLIC_URL) for anonymous reads"),
        ];
        for (i, (_, what)) in missing.iter().filter(|(it, _)| *it).enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            f.write_str(what)?;
        }
        Ok(())
    }
}

impl core::error::Error for Unsigned {}

/// The request for `op` at `unix_s`, in `alloc` (the client's), and how to read its answer;
/// `scratch` holds the signing's own text. Why not, naming the settings missing.
pub fn request<'s>(access: &Access<'_>, op: &Op<'_>, unix_s: u64, scratch: Alloc<'_>, alloc: SharedAlloc<'s>) -> Result<(Request<'s>, Want), Unsigned> {
    let anonymous = anonymous(op);
    let invalid = Unsigned { object: *op.name(), no_endpoint: false, no_bucket: false, no_credentials: false, anonymous, detail: None };
    if !valid_request(op) {
        return Err(invalid);
    }
    let refused = |why| Unsigned { detail: Some(why), ..invalid };
    let allocation = |why| refused(s3::Error::Allocation(why));
    if let (true, Some(public_url)) = (anonymous, &access.public_url) {
        let url = s3::public(public_url, op.name(), scratch).map_err(refused)?;
        let (method, want, most, range) = match *op {
            Op::Get { range: Some((at, len)), most, .. } => (Method::Get, Want::Get { ranged: true }, most.min(len), Some(range_of(at, len))),
            Op::Get { most, .. } => (Method::Get, Want::Get { ranged: false }, most, None),
            Op::Head { .. } => (Method::Head, Want::Head, 0, None),
            Op::Put { .. } | Op::Begin { .. } | Op::Part { .. } | Op::Finish { .. } => return Err(invalid),
        };
        let url = String::try_from_str_in(&url, alloc).map_err(allocation)?;
        let request = Request { method, url, headers: Vec::new_in(alloc), body: Vec::new_in(alloc), gzip: false, most, https_only: true, range };
        return Ok((request, want));
    }
    let (Some(endpoint), Some(bucket), Some(credentials)) = (&access.endpoint, &access.bucket, &access.credentials) else {
        return Err(Unsigned {
            no_endpoint: access.endpoint.is_none(),
            no_bucket: access.bucket.is_none(),
            no_credentials: access.credentials.is_none(),
            ..invalid
        });
    };
    let copy_body = |bytes: &[u8]| {
        let mut body = Vec::new_in(alloc);
        body.try_extend_from_slice(bytes).map(|()| body).map_err(allocation)
    };
    let name: &str = op.name();
    let sign = |method: &str, query: &[(&str, &str)], extra: &[(&str, &str)], body: &[u8]| s3::sign(method, endpoint, bucket, name, query, extra, body, credentials, unix_s, scratch);
    let mut range = None;
    let (method, want, most, signed, body) = match op {
        Op::Get { range: asked, most, .. } => {
            let (asked, most) = (*asked, *most);
            range = asked.map(|(at, len)| range_of(at, len));
            let header = asked.map(|(at, len)| {
                let mut text = FixedString::<47>::new();
                format_into!(&mut text, "bytes={at}-{}", at + len - 1);
                text
            });
            let extra = header.as_ref().map(|it| ("range", it.as_str()));
            let most = asked.map_or(most, |(_, len)| most.min(len));
            (Method::Get, Want::Get { ranged: asked.is_some() }, most, sign("GET", &[], extra.as_slice(), b""), Vec::new_in(alloc))
        }
        Op::Head { .. } => (Method::Head, Want::Head, 0, sign("HEAD", &[], &[], b""), Vec::new_in(alloc)),
        Op::Put { bytes, cond, .. } => (Method::Put, Want::Put, XML_MOST, sign("PUT", &[], cond_header(cond).as_slice(), bytes), copy_body(bytes)?),
        Op::Begin { .. } => (Method::Post, Want::Begin, XML_MOST, sign("POST", &[("uploads", "")], &[], b""), Vec::new_in(alloc)),
        Op::Part { upload, number, bytes, .. } => {
            let mut part = FixedString::<10>::new();
            format_into!(&mut part, "{number}");
            (Method::Put, Want::Part, XML_MOST, sign("PUT", &[("partNumber", part.as_str()), ("uploadId", upload.as_str())], &[], bytes), copy_body(bytes)?)
        }
        Op::Finish { upload, parts, cond, .. } => {
            let xml = s3::complete_body(parts, alloc).map_err(allocation)?;
            (Method::Post, Want::Finish, XML_MOST, sign("POST", &[("uploadId", upload.as_str())], cond_header(cond).as_slice(), xml.as_bytes()), xml.into_bytes())
        }
    };
    let signed = signed.map_err(refused)?;
    // The client writes `Host` and `Range` itself, from the URL and the typed range; the signed
    // values are the same bytes (`bytes=a-b`), so the signature holds.
    let mut headers = Vec::try_with_capacity_in(signed.headers().len(), alloc).map_err(allocation)?;
    for (k, v) in signed.headers() {
        if k != "host" && k != "range" {
            let key = String::try_from_str_in(k, alloc).map_err(allocation)?;
            let value = String::try_from_str_in(v, alloc).map_err(allocation)?;
            headers.try_push((key, value)).map_err(|err| allocation(err.why))?;
        }
    }
    let url = String::try_from_str_in(signed.url(), alloc).map_err(allocation)?;
    Ok((Request { method, url, headers, body, gzip: false, most, https_only: true, range }, want))
}

/// The inclusive byte range `len` bytes from `at` covers, as the client writes it (`bytes=a-b`);
/// one byte at least.
fn range_of(at: u64, len: u64) -> Range {
    Range { first: at, last: Some(at + len - 1) }
}

/// The reply to an answer of `status` with `headers` and `body`, read as `want`, for `object`,
/// in `alloc`. The body is taken whole: a read's reply holds it as it came, never copied.
/// A partial response must describe the body. The drivers also check the requested offset.
pub fn reply<'a, H: AsRef<str>>(object: &str, want: Want, status: u16, headers: &[(H, H)], body: Payload<'a, u8>, alloc: Alloc<'a>) -> Result<Reply<'a>, AllocFailure> {
    reply_for(object, want, status, headers, body, alloc, None)
}

pub(crate) fn reply_for<'a, H: AsRef<str>>(
    object: &str, want: Want, status: u16, headers: &[(H, H)], body: Payload<'a, u8>,
    alloc: Alloc<'a>, range: Option<(u64, u64)>,
) -> Result<Reply<'a>, AllocFailure> {
    let failed = |message: &str| -> Result<Reply<'a>, AllocFailure> {
        let mut why = String::try_from_str_in(object, alloc)?;
        why.try_push_str(": ")?;
        why.try_push_str(message)?;
        Ok(Reply::Failed { why })
    };
    let most = match want {
        Want::Get { .. } => OBJECT_MOST,
        Want::Head => 0,
        Want::Put | Want::Begin | Want::Part | Want::Finish => XML_MOST,
    };
    if crate::wide(body.len()) > most || headers.len() > 128 {
        return failed("oversized response");
    }
    let mut remaining = 64 * 1024usize;
    let mut etag = "";
    let mut length = None;
    let mut content_range = None;
    for (key, value) in headers {
        let (key, value) = (key.as_ref(), value.as_ref());
        let Some(left) = remaining.checked_sub(key.len()).and_then(|n| n.checked_sub(value.len())) else {
            return failed("oversized response headers");
        };
        remaining = left;
        if key.eq_ignore_ascii_case("etag") {
            if !etag.is_empty() || !valid_etag(value) {
                return failed("invalid or duplicate ETag");
            }
            etag = value;
        } else if key.eq_ignore_ascii_case("content-length") {
            if length.is_some() || !value.bytes().all(|b| b.is_ascii_digit()) {
                return failed("invalid or duplicate Content-Length");
            }
            let Ok(len) = value.parse::<u64>() else {
                return failed("invalid Content-Length");
            };
            length = Some(len);
        } else if key.eq_ignore_ascii_case("content-range") {
            if content_range.replace(value).is_some() {
                return failed("duplicate Content-Range");
            }
        }
    }
    if status == 206 && !valid_range(range, content_range, body.len()) {
        return failed("invalid Content-Range");
    }
    if matches!(status, 200 | 206) && want != Want::Head && length.is_some_and(|n| n != crate::wide(body.len())) {
        return failed("body disagrees with Content-Length");
    }
    Ok(match (want, status) {
        (Want::Get { .. } | Want::Head | Want::Put | Want::Begin | Want::Part | Want::Finish, 404) => Reply::Missing,
        (Want::Put | Want::Finish, 412) => Reply::Precondition,
        (Want::Get { ranged: false }, 200) | (Want::Get { ranged: true }, 206) => Reply::Got { bytes: body, etag: String::try_from_str_in(etag, alloc)? },
        (Want::Get { ranged: true }, 200) => failed("a ranged read answered with the whole object")?,
        (Want::Head, 200) => match length {
            Some(len) => Reply::Exists { len },
            None => failed("an answer to HEAD with no length")?,
        },
        (Want::Put | Want::Part, 200) if !etag.is_empty() => Reply::Done { etag: String::try_from_str_in(etag, alloc)? },
        (Want::Finish, 200) if !s3::is_error(&body) => Reply::Done { etag: String::try_from_str_in(etag, alloc)? },
        (Want::Finish, 200) => failed("completing the upload answered an error")?,
        (Want::Begin, 200) => match s3::upload_id(&body) {
            Some(upload) => Reply::Begun { upload: String::try_from_str_in(upload, alloc)? },
            None => failed("starting an upload answered no upload id")?,
        },
        (Want::Get { .. } | Want::Head | Want::Put | Want::Begin | Want::Part | Want::Finish, status) => {
            let mut message = FixedString::<10>::new();
            format_into!(&mut message, "HTTP {status}");
            failed(message.as_str())?
        }
    })
}

/// A 206 must describe exactly the body and, when known, the requested span.
pub(crate) fn valid_range(range: Option<(u64, u64)>, field: Option<&str>, got: usize) -> bool {
    let Some(field) = field else { return false };
    let Some((span, total)) = field.strip_prefix("bytes ").and_then(|s| s.split_once('/')) else { return false };
    let Some((first, last)) = span.split_once('-') else { return false };
    let Ok(at) = first.parse::<u64>() else { return false };
    let len = crate::wide(got);
    if range.is_some_and(|asked| asked != (at, len)) {
        return false;
    }
    let Some(end) = at.checked_add(len) else { return false };
    let decimal = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    len != 0 && decimal(first)
        && decimal(last) && last.parse::<u64>() == Ok(end - 1)
        && (total == "*" || (decimal(total) && total.parse::<u64>().is_ok_and(|size| size >= end)))
}

/// The reply to one ask's [`Fetched`], for `object` read as `want`, in `alloc`: the body
/// copied once, out of the client's shared allocator into the machines' own.
fn fetched<'a>(object: &str, want: Want, range: Option<(u64, u64)>, fetched: &Fetched<'_>, alloc: Alloc<'a>) -> Result<Reply<'a>, AllocFailure> {
    match fetched {
        Fetched::Answered { status, headers, body, .. } => {
            reply_for(object, want, *status, headers, Payload::from_slice(body, alloc)?, alloc, range)
        }
        // The error's text is its kind: never its address or headers.
        Fetched::Failed(error) => Ok(Reply::Failed { why: format_in!(alloc, "{object}: {error}") }),
        Fetched::TimedOut => Ok(Reply::TimedOut),
    }
}

/// Preserve Unix path bytes. A malformed Windows override must not select the default roots.
fn var<'e>(env: EnvView<'e>, name: &str) -> Result<Option<&'e std::ffi::OsStr>, &'static str> {
    let Some(value) = env.get(OsStr::from_text(name)) else { return Ok(None) };
    #[cfg(unix)]
    {
        Ok(Some(std::ffi::OsStr::from_bytes(value.as_bytes())))
    }
    #[cfg(not(unix))]
    {
        let text = value.to_str().map_err(|_| "the certificate path is not valid UTF-8")?;
        Ok(Some(std::ffi::OsStr::new(text)))
    }
}

#[cfg(all(test, windows))]
#[test]
fn malformed_certificate_override_is_not_absent() {
    let vars = [(OsStr::from_text("SSL_CERT_FILE"), OsStr::from_bytes(&[0xff]))];
    let env = EnvView { vars: &vars };
    assert!(var(env, "SSL_CERT_FILE").is_err());
    assert_eq!(var(env, "SSL_CERT_DIR"), Ok(None));
}

/// The bucket over HTTPS. Its answers are in the machines' allocator `'a`; it reads the
/// caller's clock, borrowed for `'c` (shorter: the binary's entry holds it).
pub struct HttpBucket<'a, 'c> {
    http: Handle,
    access: Access<'a>,
    clock: Clock<'c>,
    /// What the client's requests are made in (it lives on the driver's thread).
    shared: SharedAlloc<'static>,
    alloc: Alloc<'a>,
    /// Where the driver hands each ask's answer, by its key.
    to_us: Sender<(u64, Fetched<'static>)>,
    answers: Receiver<(u64, Fetched<'static>)>,
    /// Each ask in flight in the driver, by its key: its ticket, its object, how to read it
    /// and its deadline (ms on [`Bucket::now_ms`]'s clock).
    asked: BTreeMap<u64, (Ticket, ObjectName, Want, u64, Option<(u64, u64)>), Alloc<'a>>,
    next_key: u64,
    /// Replies made without asking (a request that could not be made), for the next wait.
    ready: Replies<'a>,
    in_flight: usize,
    counts: Counts,
}

impl<'a, 'c> HttpBucket<'a, 'c> {
    /// The bucket of `settings`; [`Failure::NotConfigured`] when the cache contacts nothing.
    /// The TLS roots and proxies are read from `env`, the time from `clock`; the client's
    /// requests and answers are made in `shared`, everything else in `alloc`.
    pub fn new(settings: &Settings<'a>, env: EnvView<'_>, clock: Clock<'c>, shared: SharedAlloc<'static>, alloc: Alloc<'a>) -> Result<HttpBucket<'a, 'c>, Failure<'a>> {
        let Some(bucket) = settings.contacts() else {
            return Err(Failure::not_configured(String::try_from_str_in("the cache is not configured or is disabled (remote.json)", alloc)?));
        };
        if bucket.transport == Transport::H3 {
            // The HTTP/3 reads ([`crate::http3::Routed`] over this bucket) need a `Wire` over
            // blaze-http's HTTP/3 loop (`blaze_http::h3::driver::Loop`), which is not built
            // yet. Refused, never read over HTTP/1.1 instead.
            let why = format_in!(alloc, "{TRANSPORT_SETTING} is \"h3\", and this blaze has no HTTP/3 driver to read with yet: set it to \"h1\"");
            return Err(Failure::not_configured(why));
        }
        let credentials = match &settings.credentials {
            Some(keys) => Some(Credentials {
                access_key_id: keys.access_key_id.try_clone_in(alloc)?,
                secret: crate::settings::Secret::new(String::try_from_str_in(keys.secret.expose(), alloc)?),
            }),
            None => None,
        };
        let access = Access {
            endpoint: bucket.endpoint.as_ref().map(|s| s.try_clone_in(alloc)).transpose()?,
            bucket: bucket.name.as_ref().map(|s| s.try_clone_in(alloc)).transpose()?,
            public_url: bucket.public_url.as_ref().map(|s| s.try_clone_in(alloc)).transpose()?,
            credentials,
        };
        #[cfg(unix)]
        let places = blaze_http::roots::Places { cert_file: var(env, "SSL_CERT_FILE"), cert_dir: var(env, "SSL_CERT_DIR") };
        // The Windows driver reads the system certificate store directly.
        #[cfg(not(unix))]
        let places = blaze_http::roots::Places::default();
        let driver = |what: &'static str, why: &dyn fmt::Display| Failure::Misused(Misuse::Driver { what, why: format_in!(alloc, "{why}") });
        let places = blaze_http::roots::Places {
            cert_file: var(env, "SSL_CERT_FILE").map_err(|e| driver("SSL_CERT_FILE", &e))?,
            cert_dir: var(env, "SSL_CERT_DIR").map_err(|e| driver("SSL_CERT_DIR", &e))?,
        };
        let tls = blaze_http::roots::system(places, alloc).map_err(|e| driver("the cache's HTTP client (the machine's TLS roots)", &e))?;
        let proxies = Proxies::from_vars(
            |name, put| put(env.get(OsStr::from_text(name)).map(|it| it.to_str().map_or(Var::NotUnicode, Var::Text))),
            cfg!(windows),
            shared,
        )
        .map_err(|e| driver("the cache's HTTP client (the proxy settings)", &e))?;
        let config = Config {
            idle_most: crate::push::IN_FLIGHT,
            proxies,
            redirects: 0,
            ..Config::new(ConfigOpts { tls, user_agent: USER_AGENT, timeout: Duration::from_secs(30), alloc: shared })
        };
        let http = Handle::spawn(Client::new(config), crate::push::IN_FLIGHT).map_err(|e| driver("the cache's HTTP driver", &e))?;
        let (to_us, answers) = chan::unbounded();
        Ok(HttpBucket {
            http,
            access,
            clock,
            shared,
            alloc,
            to_us,
            answers,
            asked: BTreeMap::new_in(alloc),
            next_key: 0,
            ready: Replies::new(alloc),
            in_flight: 0,
            counts: Counts::default(),
        })
    }
}

impl<'a> Bucket<'a> for HttpBucket<'a, '_> {
    fn now_ms(&mut self) -> u64 {
        u64::try_from((self.clock.since_start)().as_millis()).unwrap_or(u64::MAX)
    }

    fn send(&mut self, asked: Asks<'a>) {
        let now = self.now_ms();
        let unix_s = (self.clock.unix_s)();
        for Asked { ticket, op, deadline_ms } in asked {
            self.in_flight += 1;
            self.counts.requests = self.counts.requests.saturating_add(1);
            self.counts.sent = self.counts.sent.saturating_add(op.sends());
            let object = *op.name();
            match request(&self.access, &op, unix_s, self.alloc, self.shared) {
                Err(Unsigned { detail: Some(s3::Error::Allocation(why)), .. }) => self.ready.refuse(why),
                Err(why) => {
                    let why = format_in!(self.alloc, "{why}");
                    self.ready.push((ticket, Reply::Failed { why }));
                }
                Ok((req, want)) => {
                    let key = self.next_key;
                    let Some(next) = key.checked_add(1) else {
                        let why = format_in!(self.alloc, "{object}: HTTP request keys exhausted");
                        self.ready.push((ticket, Reply::Failed { why }));
                        continue;
                    };
                    self.next_key = next;
                    let range = if let Op::Get { range, .. } = op { range } else { None };
                    match self.asked.try_insert(key, (ticket, object, want, deadline_ms, range)) {
                        Ok(_) => {
                            let allowed = Duration::from_millis(deadline_ms.saturating_sub(now));
                            self.http.fetch(req, allowed, key, &self.to_us);
                        }
                        Err(why) => self.ready.refuse(why.why),
                    }
                }
            }
        }
    }

    fn in_flight(&self) -> usize {
        self.in_flight
    }

    fn wait(&mut self) -> Replies<'a> {
        let mut out = Replies::new(self.alloc);
        if self.in_flight == 0 {
            return out;
        }
        // `in_flight` counts the ready replies too: with none ready, an ask is in the driver.
        if self.ready.is_empty() {
            let Some(earliest) = self.asked.values().map(|(_, _, _, deadline_ms, _)| *deadline_ms).min() else {
                return out;
            };
            // The driver answers every ask by its deadline, on its clock. This holds a sender,
            // so `None` (every sender gone) cannot come while it lives.
            let within = Duration::from_millis(earliest.saturating_sub(self.now_ms())) + ANSWER_SLACK;
            match mailbox::answer("the cache's HTTP answers", &self.answers, within) {
                Ok(Some((key, answer))) => self.answered(key, &answer, &mut out),
                Ok(None) => self.fail_all(&"the HTTP driver ended", &mut out),
                Err(unanswered) => self.fail_all(&format_args!("waiting for the HTTP driver: {unanswered}"), &mut out),
            }
        }
        self.taken(&mut out);
        out
    }

    fn counts(&self) -> Counts {
        self.counts
    }
}

impl<'a> HttpBucket<'a, '_> {
    /// Adds every answer ready to `out`, and counts what `out` holds as taken.
    fn taken(&mut self, out: &mut Replies<'a>) {
        if !self.ready.is_empty() {
            *out = core::mem::replace(&mut self.ready, Replies::new(self.alloc));
        }
        // `Err` is nothing more ready (every sender gone cannot be while this holds one).
        while let Ok((key, answer)) = self.answers.try_recv() {
            self.answered(key, &answer, out);
        }
        self.in_flight -= out.len();
        for (_, reply) in out.iter() {
            if let Reply::Got { bytes, .. } = reply {
                self.counts.received = self.counts.received.saturating_add(crate::wide(bytes.len()));
            }
        }
    }

    /// The reply to the ask `key`.
    fn answered(&mut self, key: u64, answer: &Fetched<'_>, out: &mut Replies<'a>) {
        let Some((ticket, object, want, _, range)) = self.asked.remove(&key) else {
            self.fail_all(&format_args!("the HTTP driver answered unknown key {key}"), out);
            return;
        };
        match fetched(&object, want, range, answer, self.alloc) {
            Ok(reply) => out.push((ticket, reply)),
            Err(why) => out.refuse(why),
        }
    }

    /// Every ask in flight answered [`Reply::Failed`] with `why`: the driver can answer none.
    fn fail_all(&mut self, why: &dyn fmt::Display, out: &mut Replies<'a>) {
        // Late answers belong to the abandoned mailbox, even after this bucket is reused.
        (self.to_us, self.answers) = chan::unbounded();
        let asked = core::mem::replace(&mut self.asked, BTreeMap::new_in(self.alloc));
        for (_, (ticket, object, _, _, _)) in asked {
            out.push((ticket, Reply::Failed { why: format_in!(self.alloc, "{object}: {why}") }));
        }
    }
}

impl<'a> http3::Ready<'a> for HttpBucket<'a, '_> {
    fn ready(&mut self) -> Replies<'a> {
        let mut out = Replies::new(self.alloc);
        self.taken(&mut out);
        out
    }
}

/// Why the HTTP/3 tickets file was not read or written: the file, never a ticket.
#[derive(Debug)]
pub enum TicketsError<'d> {
    /// It could not be read.
    Read { at: Place<'d>, why: FileWhy },
    /// Others than its owner can read it.
    Mode { at: Place<'d>, mode: u32 },
    /// Its bytes are not a tickets file this blaze reads.
    Refused(http3::TicketsRefused),
    /// It, or the copy written aside before the rename (`aside`), could not be written.
    Write { at: Place<'d>, aside: bool, why: std::io::Error },
}

impl fmt::Display for TicketsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TicketsError::Read { at, why } => write!(f, "{at}: {why}"),
            TicketsError::Mode { at, mode } => write!(f, "{at}: its mode is {:o}: a file of tickets is read only when no one but its owner can read it (chmod 600)", mode & 0o777),
            TicketsError::Refused(why) => write!(f, "{why}"),
            TicketsError::Write { at, aside: true, why } => write!(f, "{at} temporary file: {why}"),
            TicketsError::Write { at, aside: false, why } => write!(f, "{at}: {why}"),
        }
    }
}

impl core::error::Error for TicketsError<'_> {}

/// The HTTP/3 tickets kept in `dir` ([`http3::TICKETS_FILE`]) usable at `now_unix_s`, in
/// `alloc`; none when there is no file yet. On Unix a file anyone but its owner can read is refused,
/// as the credentials file is: its tickets resume sessions as this client. `scratch` holds the
/// file's bytes while they are read.
pub fn load_tickets<'d, 's>(dir: &'d std::path::Path, now_unix_s: u64, scratch: Alloc<'_>, alloc: SharedAlloc<'s>) -> Result<FixedVec<blaze_http::h3::Ticket<'s>, { http3::TICKETS_KEPT }>, TicketsError<'d>> {
    let at = Place { dir, file: http3::TICKETS_FILE };
    let file = match read_whole(as_path(&joined(dir, http3::TICKETS_FILE, scratch)), crate::wide(http3::TICKETS_FILE_MOST), scratch) {
        Err(why) => return Err(TicketsError::Read { at, why }),
        Ok(None) => return Ok(FixedVec::new()),
        Ok(Some(file)) => file,
    };
    #[cfg(unix)]
    if file.mode & 0o077 != 0 {
        return Err(TicketsError::Mode { at, mode: file.mode });
    }
    http3::decode_tickets(&file.bytes, now_unix_s, alloc).map_err(TicketsError::Refused)
}

/// Writes `tickets` to `dir`'s tickets file, owner-only on Unix, replacing it whole (written aside,
/// synced, then renamed over it); `scratch` holds the bytes and the paths.
pub fn save_tickets<'d>(dir: &'d std::path::Path, tickets: &[blaze_http::h3::Ticket<'_>], scratch: Alloc<'_>) -> Result<(), TicketsError<'d>> {
    use std::io::Write;
    #[cfg(unix)]
    use std::os::unix::fs::OpenOptionsExt;
    let at = Place { dir, file: http3::TICKETS_FILE };
    let path = joined(dir, http3::TICKETS_FILE, scratch);
    crate::settings::reject_symlinks(as_path(&path)).map_err(|why| TicketsError::Write { at, aside: false, why })?;
    use core::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let mut bytes = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(scratch));
    http3::encode_tickets(tickets, &mut bytes, scratch)
        .map_err(|why| TicketsError::Refused(http3::TicketsRefused::Allocation(why)))?;
    // Exclusive creation keeps concurrent writers on distinct inodes and never follows
    // a stale symlink or reuses another file's permissions. A crashed process may
    // have left a file with the same PID and counter.
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    options.mode(0o600);
    let mut retries = 63;
    let (temporary, mut file) = loop {
        let leaf = format_in!(scratch, "{}.new.{}.{}", http3::TICKETS_FILE, std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        let temporary = joined(dir, &leaf, scratch);
        match options.open(as_path(&temporary)) {
            Ok(file) => break (temporary, file),
            Err(why) if why.kind() == std::io::ErrorKind::AlreadyExists && retries > 0 => retries -= 1,
            Err(why) => return Err(TicketsError::Write { at, aside: true, why }),
        }
    };
    let aside_path = as_path(&temporary);
    let written = file.write_all(bytes.as_slice()).and_then(|()| file.sync_all());
    drop(file);
    let aside = written.is_err();
    if let Err(why) = written.and_then(|()| std::fs::rename(aside_path, as_path(&path))) {
        if let Err(cleanup) = std::fs::remove_file(aside_path) {
            let why = std::io::Error::new(why.kind(), std::format!("{why}, removing temporary tickets file: {cleanup}"));
            return Err(TicketsError::Write { at, aside, why });
        }
        return Err(TicketsError::Write { at, aside, why });
    }
    #[cfg(unix)]
    std::fs::File::open(dir).and_then(|directory| directory.sync_all())
        .map_err(|why| TicketsError::Write { at, aside: false, why })?;
    Ok(())
}

#[cfg(test)]
#[test]
fn partial_reply_requires_one_matching_content_range() {
    let alloc = blaze_own::testing::heap().alloc();
    let want = Want::Get { ranged: true };
    let read = |headers: &[(&str, &str)]| {
        reply("public/x", want, 206, headers, Payload::from_slice(b"abc", alloc).unwrap(), alloc).unwrap()
    };
    assert!(matches!(read(&[]), Reply::Failed { .. }));
    for bad in ["bytes 4-5/7", "bytes 4-6/6", "bytes +4-6/*", "bytes 18446744073709551615-1/*"] {
        assert!(matches!(read(&[("Content-Range", bad)]), Reply::Failed { .. }));
    }
    let headers = [("Content-Range", "bytes 4-6/*"), ("content-range", "bytes 4-6/7")];
    assert!(matches!(read(&headers), Reply::Failed { .. }));
    assert!(matches!(read(&headers[..1]), Reply::Got { .. }));
    let shifted = reply_for("public/x", want, 206, &headers[..1], Payload::from_slice(b"abc", alloc).unwrap(), alloc, Some((3, 3))).unwrap();
    assert!(matches!(shifted, Reply::Failed { .. }));
}
