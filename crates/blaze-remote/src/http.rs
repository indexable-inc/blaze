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

use blaze_core::chan::{self, Receiver, Sender};
use blaze_http::{
    Client, Config, ConfigOpts, Method, Proxies, Range, Request, Var,
    driver::{Fetched, Handle},
    mailbox,
};
use blaze_own::{Alloc, BTreeMap, EnvView, OsStr, SharedAlloc, String, Vec, format_in};

use crate::{
    bucket::{Asked, Asks, Bucket, Cond, Counts, Failure, Misuse, Op, Replies, Reply, Ticket},
    http3,
    name::ObjectName,
    s3,
    settings::{Credentials, FileWhy, Place, Settings, TRANSPORT_SETTING, Transport, as_path, joined, read_whole},
};

/// The most bytes an S3 answer that is not an object may be (XML of a multipart upload).
pub const XML_MOST: u64 = 1 << 20;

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

/// A request that must be signed and cannot be: the object, and which settings are missing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unsigned {
    pub object: ObjectName,
    pub no_endpoint: bool,
    pub no_bucket: bool,
    pub no_credentials: bool,
    /// An anonymous read, which `bucket.public_url` would have served unsigned.
    pub anonymous: bool,
}

impl fmt::Display for Unsigned {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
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
    if anonymous && let Some(public_url) = &access.public_url {
        let url = s3::public(public_url, op.name(), scratch);
        let (method, want, most, range) = match *op {
            Op::Get { range: Some((at, len)), most, .. } => (Method::Get, Want::Get { ranged: true }, most.min(len), Some(range_of(at, len))),
            Op::Get { most, .. } => (Method::Get, Want::Get { ranged: false }, most, None),
            _ => (Method::Head, Want::Head, 0, None),
        };
        let request = Request { method, url: String::from_str_in(&url, alloc), headers: Vec::new_in(alloc), body: Vec::new_in(alloc), gzip: false, most, https_only: true, range };
        return Ok((request, want));
    }
    let (Some(endpoint), Some(bucket), Some(credentials)) = (&access.endpoint, &access.bucket, &access.credentials) else {
        return Err(Unsigned {
            object: *op.name(),
            no_endpoint: access.endpoint.is_none(),
            no_bucket: access.bucket.is_none(),
            no_credentials: access.credentials.is_none(),
            anonymous,
        });
    };
    let name: &str = op.name();
    let sign = |method: &str, query: &[(&str, &str)], extra: &[(&str, &str)], body: &[u8]| s3::sign(method, endpoint, bucket, name, query, extra, body, credentials, unix_s, scratch);
    let mut range = None;
    let (method, want, most, signed, body) = match op {
        Op::Get { range: asked, most, .. } => {
            let (asked, most) = (*asked, *most);
            range = asked.map(|(at, len)| range_of(at, len));
            let header = asked.map(|(at, len)| format_in!(scratch, "bytes={at}-{}", at + len.max(1) - 1));
            let extra = header.as_ref().map(|it| ("range", it.as_str()));
            let most = asked.map_or(most, |(_, len)| most.min(len));
            (Method::Get, Want::Get { ranged: asked.is_some() }, most, sign("GET", &[], extra.as_slice(), b""), Vec::new_in(alloc))
        }
        Op::Head { .. } => (Method::Head, Want::Head, 0, sign("HEAD", &[], &[], b""), Vec::new_in(alloc)),
        Op::Put { bytes, cond, .. } => (Method::Put, Want::Put, XML_MOST, sign("PUT", &[], cond_header(cond).as_slice(), bytes), Vec::from_slice_in(bytes, alloc)),
        Op::Begin { .. } => (Method::Post, Want::Begin, XML_MOST, sign("POST", &[("uploads", "")], &[], b""), Vec::new_in(alloc)),
        Op::Part { upload, number, bytes, .. } => {
            let number = format_in!(scratch, "{number}");
            (Method::Put, Want::Part, XML_MOST, sign("PUT", &[("partNumber", number.as_str()), ("uploadId", upload.as_str())], &[], bytes), Vec::from_slice_in(bytes, alloc))
        }
        Op::Finish { upload, parts, cond, .. } => {
            let xml = s3::complete_body(parts, scratch);
            (Method::Post, Want::Finish, XML_MOST, sign("POST", &[("uploadId", upload.as_str())], cond_header(cond).as_slice(), &xml), Vec::from_slice_in(&xml, alloc))
        }
    };
    // The client writes `Host` and `Range` itself, from the URL and the typed range; the signed
    // values are the same bytes (`bytes=a-b`), so the signature holds.
    let mut headers = Vec::with_capacity_in(signed.headers.len(), alloc);
    for (k, v) in &signed.headers {
        if k != "host" && k != "range" {
            headers.push((String::from_str_in(k, alloc), String::from_str_in(v, alloc)));
        }
    }
    Ok((Request { method, url: String::from_str_in(&signed.url, alloc), headers, body, gzip: false, most, https_only: true, range }, want))
}

/// The inclusive byte range `len` bytes from `at` covers, as the client writes it (`bytes=a-b`);
/// one byte at least.
fn range_of(at: u64, len: u64) -> Range {
    Range { first: at, last: Some(at + len.max(1) - 1) }
}

fn header<'h, H: AsRef<str>>(headers: &'h [(H, H)], name: &str) -> Option<&'h str> {
    headers.iter().find(|(k, _)| k.as_ref() == name).map(|(_, v)| v.as_ref())
}

/// The reply to an answer of `status` with `headers` and `body`, read as `want`, for `object`,
/// in `alloc`. The body is taken whole: a read's reply holds it as it came, never copied.
pub fn reply<'a, H: AsRef<str>>(object: &str, want: Want, status: u16, headers: &[(H, H)], body: Vec<u8, Alloc<'a>>, alloc: Alloc<'a>) -> Reply<'a> {
    let etag = header(headers, "etag").unwrap_or("");
    match (want, status) {
        (_, 404) => Reply::Missing,
        (Want::Put | Want::Finish, 412) => Reply::Precondition,
        (Want::Get { ranged: false }, 200) | (Want::Get { ranged: true }, 206) => Reply::Got { bytes: body, etag: String::from_str_in(etag, alloc) },
        (Want::Get { ranged: true }, 200) => Reply::Failed { why: format_in!(alloc, "{object}: a ranged read answered with the whole object") },
        (Want::Head, 200) => match header(headers, "content-length").and_then(|it| it.parse().ok()) {
            Some(len) => Reply::Exists { len },
            None => Reply::Failed { why: format_in!(alloc, "{object}: an answer to HEAD with no length") },
        },
        (Want::Put | Want::Part, 200) if !etag.is_empty() => Reply::Done { etag: String::from_str_in(etag, alloc) },
        (Want::Finish, 200) if !s3::is_error(&body) =>Reply::Done { etag: String::from_str_in(etag, alloc) },
        (Want::Finish, 200) => Reply::Failed { why: format_in!(alloc, "{object}: completing the upload answered an error") },
        (Want::Begin, 200) => match s3::upload_id(&body, alloc) {
            Some(upload) => Reply::Begun { upload },
            None => Reply::Failed { why: format_in!(alloc, "{object}: starting an upload answered no upload id") },
        },
        (_, status) => Reply::Failed { why: format_in!(alloc, "{object}: HTTP {status}") },
    }
}

/// The reply to one ask's [`Fetched`], for `object` read as `want`, in `alloc`: the body
/// copied once, out of the client's shared allocator into the machines' own.
fn fetched<'a>(object: &str, want: Want, fetched: &Fetched<'_>, alloc: Alloc<'a>) -> Reply<'a> {
    match fetched {
        Fetched::Answered { status, headers, body, .. } => reply(object, want, *status, headers, Vec::from_slice_in(body, alloc), alloc),
        // The error's text is its kind: never its address or headers.
        Fetched::Failed(error) => Reply::Failed { why: format_in!(alloc, "{object}: {error}") },
        Fetched::TimedOut => Reply::TimedOut,
    }
}

/// The value of `name` in `env`, as std's `OsStr` (what blaze-core's `Places` holds).
fn var<'e>(env: EnvView<'e>, name: &str) -> Option<&'e std::ffi::OsStr> {
    use std::os::unix::ffi::OsStrExt;
    env.get(OsStr::from_text(name)).map(|it| std::ffi::OsStr::from_bytes(it.as_bytes()))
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
    asked: BTreeMap<u64, (Ticket, ObjectName, Want, u64), Alloc<'a>>,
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
            return Err(Failure::NotConfigured { missing: Vec::from_array_in([String::from_str_in("the cache is not configured or is disabled (remote.json)", alloc)], alloc) });
        };
        if bucket.transport == Transport::H3 {
            // The HTTP/3 reads ([`crate::http3::Routed`] over this bucket) need a `Wire` over
            // blaze-http's HTTP/3 loop (`blaze_http::h3::driver::Loop`), which is not built
            // yet. Refused, never read over HTTP/1.1 instead.
            let why = format_in!(alloc, "{TRANSPORT_SETTING} is \"h3\", and this blaze has no HTTP/3 driver to read with yet: set it to \"h1\"");
            return Err(Failure::NotConfigured { missing: Vec::from_array_in([why], alloc) });
        }
        let access = Access { endpoint: bucket.endpoint.clone(), bucket: bucket.name.clone(), public_url: bucket.public_url.clone(), credentials: settings.credentials.clone() };
        let places = blaze_http::roots::Places { cert_file: var(env, "SSL_CERT_FILE"), cert_dir: var(env, "SSL_CERT_DIR") };
        let driver = |what: &'static str, why: &dyn fmt::Display| Failure::Misused(Misuse::Driver { what, why: format_in!(alloc, "{why}") });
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
            ready: Vec::new_in(alloc),
            in_flight: 0,
            counts: Counts::default(),
        })
    }
}

impl<'a> Bucket<'a> for HttpBucket<'a, '_> {
    fn now_ms(&mut self) -> u64 {
        (self.clock.since_start)().as_millis() as u64
    }

    fn send(&mut self, asked: Asks<'a>) {
        let now = self.now_ms();
        let unix_s = (self.clock.unix_s)();
        for Asked { ticket, op, deadline_ms } in asked {
            self.in_flight += 1;
            self.counts.requests += 1;
            self.counts.sent += op.sends();
            let object = *op.name();
            match request(&self.access, &op, unix_s, self.alloc, self.shared) {
                Err(why) => self.ready.push((ticket, Reply::Failed { why: format_in!(self.alloc, "{why}") })),
                Ok((req, want)) => {
                    let key = self.next_key;
                    self.next_key += 1;
                    self.asked.insert(key, (ticket, object, want, deadline_ms));
                    let allowed = Duration::from_millis(deadline_ms.saturating_sub(now));
                    self.http.fetch(req, allowed, key, &self.to_us);
                }
            }
        }
    }

    fn in_flight(&self) -> usize {
        self.in_flight
    }

    fn wait(&mut self) -> Replies<'a> {
        let mut out = Vec::new_in(self.alloc);
        if self.in_flight == 0 {
            return out;
        }
        // `in_flight` counts the ready replies too: with none ready, an ask is in the driver.
        if self.ready.is_empty()
            && let Some(earliest) = self.asked.values().map(|(_, _, _, deadline_ms)| *deadline_ms).min()
        {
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
        out.append(&mut self.ready);
        // `Err` is nothing more ready (every sender gone cannot be while this holds one).
        while let Ok((key, answer)) = self.answers.try_recv() {
            self.answered(key, &answer, out);
        }
        self.in_flight -= out.len();
        for (_, reply) in out.iter() {
            if let Reply::Got { bytes, .. } = reply {
                self.counts.received += bytes.len() as u64;
            }
        }
    }

    /// The reply to the ask `key`.
    fn answered(&mut self, key: u64, answer: &Fetched<'_>, out: &mut Replies<'a>) {
        let Some((ticket, object, want, _)) = self.asked.remove(&key) else {
            panic!("blaze-remote's HTTP bucket: the driver answered key {key}, which names no ask in flight")
        };
        out.push((ticket, fetched(&object, want, answer, self.alloc)));
    }

    /// Every ask in flight answered [`Reply::Failed`] with `why`: the driver can answer none.
    fn fail_all(&mut self, why: &dyn fmt::Display, out: &mut Replies<'a>) {
        let asked = core::mem::replace(&mut self.asked, BTreeMap::new_in(self.alloc));
        for (_, (ticket, object, _, _)) in asked {
            out.push((ticket, Reply::Failed { why: format_in!(self.alloc, "{object}: {why}") }));
        }
    }
}

impl<'a> http3::Ready<'a> for HttpBucket<'a, '_> {
    fn ready(&mut self) -> Replies<'a> {
        let mut out = Vec::new_in(self.alloc);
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
            TicketsError::Write { at, aside: true, why } => write!(f, "{at}.new: {why}"),
            TicketsError::Write { at, aside: false, why } => write!(f, "{at}: {why}"),
        }
    }
}

impl core::error::Error for TicketsError<'_> {}

/// The HTTP/3 tickets kept in `dir` ([`http3::TICKETS_FILE`]) usable at `now_unix_s`, in
/// `alloc`; none when there is no file yet. A file anyone but its owner can read is refused,
/// as the credentials file is: its tickets resume sessions as this client. `scratch` holds the
/// file's bytes while they are read.
pub fn load_tickets<'d, 's>(dir: &'d std::path::Path, now_unix_s: u64, scratch: Alloc<'_>, alloc: SharedAlloc<'s>) -> Result<Vec<blaze_http::h3::Ticket<'s>, SharedAlloc<'s>>, TicketsError<'d>> {
    let at = Place { dir, file: http3::TICKETS_FILE };
    let file = match read_whole(as_path(&joined(dir, http3::TICKETS_FILE, scratch)), http3::TICKETS_FILE_MOST as u64, scratch) {
        Err(why) => return Err(TicketsError::Read { at, why }),
        Ok(None) => return Ok(Vec::new_in(alloc)),
        Ok(Some(file)) => file,
    };
    if file.mode & 0o077 != 0 {
        return Err(TicketsError::Mode { at, mode: file.mode });
    }
    http3::decode_tickets(&file.bytes, now_unix_s, alloc).map_err(TicketsError::Refused)
}

/// Writes `tickets` to `dir`'s tickets file, owner-only, replacing it whole (written aside,
/// synced, then renamed over it); `scratch` holds the bytes and the paths.
pub fn save_tickets<'d>(dir: &'d std::path::Path, tickets: &[blaze_http::h3::Ticket<'_>], scratch: Alloc<'_>) -> Result<(), TicketsError<'d>> {
    use std::{io::Write, os::unix::fs::OpenOptionsExt};
    let at = Place { dir, file: http3::TICKETS_FILE };
    let path = joined(dir, http3::TICKETS_FILE, scratch);
    let mut aside = path.clone();
    aside.extend_from_slice(b".new");
    let bytes = http3::encode_tickets(tickets, scratch);
    struct UnlinkOnDrop<'a>(&'a std::path::Path, bool);
    impl Drop for UnlinkOnDrop<'_> {
        fn drop(&mut self) {
            if self.1 {
                _ = std::fs::remove_file(self.0);
            }
        }
    }
    let aside_path = as_path(&aside);
    let mut unlink = UnlinkOnDrop(aside_path, false);
    {
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(true)
            .mode(0o600)
            .open(aside_path)
            .map_err(|why| TicketsError::Write { at, aside: true, why })?;
        unlink.1 = true;
        file.write_all(&bytes).and_then(|()| file.sync_all()).map_err(|why| TicketsError::Write { at, aside: true, why })?;
    }
    std::fs::rename(aside_path, as_path(&path)).map_err(|why| TicketsError::Write { at, aside: false, why })?;
    unlink.1 = false;
    Ok(())
}
