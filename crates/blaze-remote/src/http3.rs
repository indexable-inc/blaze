//! Driver: anonymous reads of the public cache over HTTP/3, a [`Bucket`] that runs blaze-http's
//! sans-IO HTTP/3 core ([`Endpoint`]) itself, on a [`Wire`] (datagrams and a clock) its caller
//! gives it, and waits on that wire ([`Bucket::wait`] blocks in [`Wire::wait`]). It is chosen by
//! `bucket.transport = "h3"` ([`crate::settings::Transport`]).
//!
//! - Only an anonymous read goes here: a GET or HEAD of a `public/` object, to the bucket's
//!   public address ([`crate::http::anonymous`]). Everything signed stays on HTTP/1.1
//!   ([`crate::http`]); [`Routed`] splits one machine's asks between the two.
//! - One QUIC connection to the origin, opened on the first ask and opened again only once it
//!   has closed (each ask on the closed one was already answered, so this is not a retry).
//! - Every read is asked as early data ([`Early`]): with a ticket kept from an earlier process
//!   its HEADERS leave in the first flight (0 round trips to the request), without one they
//!   leave as the handshake completes. Reads are of immutable, content-addressed objects
//!   checked against signed statements, so a replayed GET is harmless; that is why early data
//!   is allowed here and nowhere else.
//! - Each ask carries its machine's deadline into the core, which answers it
//!   [`RequestEnd::TimedOut`] past it: [`Reply::TimedOut`] here.
//! - No fallback: a QUIC connection that cannot be made fails each read on it,
//!   [`Reply::Failed`] naming the object, the host, how the handshake failed (timed out,
//!   version negotiation, ALPN refused) and [`TRANSPORT_SETTING`] to change. Nothing is asked
//!   again, over HTTP/3 or HTTP/1.1.
//!
//! Tickets: the bucket starts with the tickets a driver read from [`TICKETS_FILE`] (see
//! [`decode_tickets`]) and hands out the ones its servers send ([`H3Bucket::take_tickets`]),
//! for the driver to write back ([`encode_tickets`]) owner-only, as credentials are: a ticket's
//! bytes resume a session as this client. The file holds at most [`TICKETS_KEPT`] tickets, none
//! older than [`TICKET_AGE_MOST_S`].
//!
//! Nothing here is ambient and nothing names `std`: the clock, its epoch (quinn-proto's
//! `Instant`, [`Wire::epoch`]) and the network are the caller's [`Wire`]; the endpoint's tables
//! are in the caller's `SharedAlloc` (`'s`, blaze-http's endpoint holds its tables in one), and
//! every answer, in the machines' allocator `'a`. The tickets file's codec ([`encode_tickets`],
//! [`decode_tickets`]) and [`origin`] are pure and allocate only in what they are handed.

use core::{fmt, net::SocketAddr, time::Duration};

use blaze_http::h3::{
    self, ClientConfig, ConnId, Early, Endpoint, Event, Length, Range, RequestEnd, RequestId,
    ResponseHead, Trust, Wire,
};
use blaze_own::{Alloc, AllocFailure, BTreeMap, DropWith, FixedVec, SharedAlloc, String, Vec, cap, format_in, replace_linear};

use crate::{
    bucket::{Asked, Asks, Bucket, Counts, Failure, Misuse, Op, Payload, Replies, Reply, Ticket},
    http::{Want, anonymous, reply_for},
    name::ObjectName,
    s3,
    settings::TRANSPORT_SETTING,
};

/// The file, in the settings directory ([`crate::settings::Settings::dir`]), that keeps the
/// HTTP/3 tickets between processes. Owner-only (mode 0600), as the credentials file is.
pub const TICKETS_FILE: &str = "remote-tickets.bin";
/// The most tickets kept: what the core keeps for one server
/// ([`h3::MOST_TICKETS_PER_SERVER`]), since the bucket talks to one origin.
pub const TICKETS_KEPT: usize = h3::MOST_TICKETS_PER_SERVER;
/// The oldest a kept ticket may be, in seconds: TLS 1.3's cap on a ticket's lifetime
/// (RFC 8446, 4.6.1: 604,800 s, seven days). A ticket's own lifetime, if shorter, wins.
pub const TICKET_AGE_MOST_S: u64 = 7 * 86_400;
/// The most bytes of one kept ticket: a session's secret, the server's ticket and its
/// certificate chain fit in far less; past it, a file is not one this blaze wrote.
pub const TICKET_BYTES_MOST: usize = 64 << 10;
/// The longest server name kept: a DNS name is at most 253 bytes.
pub const TICKET_NAME_MOST: usize = 253;
/// The tickets file's first bytes, then its layout's version ([`TICKETS_LAYOUT`]).
pub const TICKETS_MAGIC: &[u8; 16] = b"blaze h3 tickets";
/// The tickets file's layout: after [`TICKETS_MAGIC`] and this byte, a count byte, then each
/// ticket as its name's length (u16 LE) and name, its issue time (u64 LE, Unix seconds), its
/// lifetime (u32 LE, seconds), and its bytes' length (u32 LE) and bytes.
pub const TICKETS_LAYOUT: u8 = 1;
/// The QUIC idle timeout of the bucket's connection: shorter than an ask's base allowance
/// ([`crate::bucket::BASE_MS`]), so a host that never answers over UDP fails as a handshake
/// time-out that names the setting, before the ask's own deadline would answer it only
/// [`Reply::TimedOut`].
pub const QUIC_IDLE: Duration = Duration::from_secs(10);
/// How often a quiet connection is pinged: a third of [`QUIC_IDLE`], so two lost pings do not
/// close a live connection between a machine's waves.
pub const QUIC_KEEP_ALIVE: Duration = Duration::from_secs(3);
/// The most turns one [`Bucket::wait`] takes. Each turn hands the core datagrams or reaches a
/// deadline the core holds, and every ask's deadline is among them, so a wait ends long before
/// this; past it the core is not making progress, and every read waiting fails naming it.
pub const TURNS_MOST_PER_WAIT: u64 = 1 << 20;
/// How long one wait on HTTP/3 lasts before [`Routed`] looks for HTTP/1.1 answers, when both
/// have asks in flight: the HTTP/1.1 driver answers on its own runtime, which a wait on the
/// wire is not woken by. Well under a round trip to any bucket, so neither side's answers
/// wait on the other. It goes when both drivers run on blaze-core's one event loop and one
/// wait covers both.
pub const MIXED_SLICE: Duration = Duration::from_millis(2);

/// The port of an `https://` address that names none (RFC 9110, 4.2.2), and the UDP port
/// HTTP/3 is reached on there.
pub const HTTPS_PORT: u16 = 443;

/// A public address's origin, borrowed from the address: its host (what TLS checks and tickets
/// are kept by), its authority (`host[:port]`, the `:authority` sent) and its port.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Origin<'u> {
    pub host: &'u str,
    pub authority: &'u str,
    pub port: u16,
}

/// A public address that is not `https://<host>[:<port>]` with no path.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NotAnOrigin<'u> {
    pub public_url: &'u str,
}

impl fmt::Display for NotAnOrigin<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the public address {:?} is not https://<host>[:<port>]", self.public_url)
    }
}

impl core::error::Error for NotAnOrigin<'_> {}

/// The origin of `public_url`, which is `https://<host>[:<port>]` with no path, as
/// [`crate::settings`] checks.
pub fn origin(public_url: &str) -> Result<Origin<'_>, NotAnOrigin<'_>> {
    let (host, authority, port) = crate::settings::parse_origin(public_url).ok_or(NotAnOrigin { public_url })?;
    Ok(Origin { host, authority, port })
}

/// A read asked of the core, until it ends: the body in the machines' allocator, the head in
/// the endpoint's.
struct Pending<'a, 's> {
    ticket: Ticket,
    object: ObjectName,
    want: Want,
    range: Option<(u64, u64)>,
    head: Option<ResponseHead<'s>>,
    most: u64,
    body: Payload<'a, u8>,
}

/// Why an ask was not handed to the core.
enum NotAsked<'s> {
    Invalid,
    Address(s3::Error),
    /// It is not an anonymous read: it must be signed, and goes over HTTP/1.1 only.
    Signed,
    /// The QUIC connection could not be opened.
    Connect(h3::Error<'s>),
    /// The core refused the request.
    Request(h3::Error<'s>),
}

/// What an [`H3Bucket`] is made of.
#[blaze::args]
pub struct H3BucketOpts<'k, 'a, 's, W: Wire> {
    /// The datagrams and the clock (and the clock's epoch, which the endpoint counts from).
    pub wire: W,
    /// The bucket's public address, `https://<host>[:<port>]`.
    pub public_url: &'k str,
    /// Where the driver resolved the address's host.
    pub peer: SocketAddr,
    /// How the server is trusted: the machine's roots, for a real bucket.
    pub trust: Trust,
    /// Tickets kept from an earlier process ([`decode_tickets`]); those for the host are used.
    pub kept: &'k [h3::Ticket<'k>],
    /// The endpoint's tables, buffers and events, and the tickets it hands out.
    pub shared: SharedAlloc<'s>,
    /// The machines' allocator: every answer, and the bucket's own tables.
    pub alloc: Alloc<'a>,
}

/// Reuse the endpoint allocator for both datagram columns. This owner can drop independently
/// when `into_wire` moves the wire out of the bucket.
struct Receive<'s> {
    shared: SharedAlloc<'s>,
    bytes: cap::Vec<u8>,
    ends: cap::Vec<(SocketAddr, usize)>,
}

impl Drop for Receive<'_> {
    fn drop(&mut self) {
        let alloc = Alloc::from(self.shared);
        replace_linear(&mut self.bytes, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.ends, cap::Vec::new()).drop_with(alloc);
    }
}

/// The bucket's anonymous reads over HTTP/3, on `W`: answers in `'a` (the machines'), the
/// endpoint in `'s`.
pub struct H3Bucket<'a, 's, W: Wire> {
    wire: W,
    endpoint: Endpoint<'s>,
    alloc: Alloc<'a>,
    peer: SocketAddr,
    host: String<Alloc<'a>>,
    authority: String<Alloc<'a>>,
    public_url: String<Alloc<'a>>,
    conn: Option<ConnId>,
    pending: BTreeMap<RequestId, Pending<'a, 's>, Alloc<'a>>,
    answered: Replies<'a>,
    /// Tickets the server sent, newest last, at most [`TICKETS_KEPT`].
    tickets: FixedVec<h3::Ticket<'s>, TICKETS_KEPT>,
    /// The datagrams of one wait, copied out so the clock is advanced before the core is
    /// handed them: their bytes end to end, and each one's sender and end. Kept between waits
    /// (cleared at each), so a wait allocates only when it receives more than any before.
    receive: Receive<'s>,
    counts: Counts,
}

impl<'a, 's, W: Wire> H3Bucket<'a, 's, W> {
    /// Reads of `opts.public_url`, whose origin the driver resolved to `opts.peer`, trusting
    /// `opts.trust`, resuming with the `opts.kept` tickets for its host. A refusal is
    /// [`Failure::Misused`] ([`Misuse::Driver`]): the settings checked the address, so one
    /// refused here, or a ticket file this blaze cannot read, is named, never worked around.
    pub fn new(opts: H3BucketOpts<'_, 'a, 's, W>) -> Result<H3Bucket<'a, 's, W>, Failure<'a>> {
        let H3BucketOpts { wire, public_url, peer, trust, kept, shared, alloc } = opts;
        let driver = |what: &'static str, why: &dyn fmt::Display| Failure::Misused(Misuse::Driver { what, why: format_in!(alloc, "{why}") });
        let Origin { host, authority, .. } = origin(public_url).map_err(|e| driver("the HTTP/3 reads (bucket.public_url)", &e))?;
        let transport = h3::Transport { idle: QUIC_IDLE, keep_alive: Some(QUIC_KEEP_ALIVE) };
        let config = ClientConfig { trust, transport };
        let mut endpoint = Endpoint::new(wire.epoch(), None, Some(config), shared)
            .map_err(|e| driver("the HTTP/3 client", &format_args!("for {host}: {e}")))?;
        for ticket in kept.iter().filter(|it| it.server_name == host) {
            endpoint.add_ticket(ticket).map_err(|e| {
                driver(
                    "the HTTP/3 tickets",
                    &format_args!("{TICKETS_FILE}: a ticket for {host} is not one this blaze reads ({e}): delete the file"),
                )
            })?;
        }
        Ok(H3Bucket {
            wire,
            endpoint,
            alloc,
            peer,
            host: String::try_from_str_in(host, alloc)?,
            authority: String::try_from_str_in(authority, alloc)?,
            public_url: String::try_from_str_in(public_url.trim_end_matches('/'), alloc)?,
            conn: None,
            pending: BTreeMap::new_in(alloc),
            answered: Replies::new(alloc),
            tickets: FixedVec::new(),
            receive: Receive { shared, bytes: cap::Vec::new(), ends: cap::Vec::new() },
            counts: Counts::default(),
        })
    }

    /// The tickets the server sent since the last call, oldest first: the driver writes them
    /// to [`TICKETS_FILE`].
    pub fn take_tickets(&mut self) -> FixedVec<h3::Ticket<'s>, TICKETS_KEPT> {
        core::mem::take(&mut self.tickets)
    }

    /// The wire, for a driver or a test to look at.
    pub fn wire(&mut self) -> &mut W {
        &mut self.wire
    }

    /// The wire back, the bucket done with: what a test hands the next process's bucket.
    pub fn into_wire(self) -> W {
        self.wire
    }

    /// Asks `op` of the core by `deadline` (on the wire's clock); how to read its answer.
    fn ask(&mut self, op: &Op<'_>, deadline: Duration) -> Result<(RequestId, Want), NotAsked<'s>> {
        if !anonymous(op) {
            return Err(NotAsked::Signed);
        }
        if !crate::http::valid_request(op) {
            return Err(NotAsked::Invalid);
        }
        // The URL is made in the machines' allocator and dropped here; the core takes its
        // path in its own.
        let url = s3::public(&self.public_url, op.name(), self.alloc).map_err(NotAsked::Address)?;
        let path = url.strip_prefix(self.public_url.as_str()).ok_or(NotAsked::Invalid)?;
        let refused = |why| NotAsked::Address(s3::Error::Allocation(why));
        let path = String::try_from_str_in(path, self.receive.shared).map_err(refused)?;
        let authority = String::try_from_str_in(&self.authority, self.receive.shared).map_err(refused)?;
        let (early, want) = match *op {
            Op::Get { range: Some((at, len)), .. } => {
                let range = Range { at, len };
                let length = Length::Exactly(len);
                (Early::get(authority, path, Some(range), length, deadline), Want::Get { ranged: true })
            }
            Op::Get { most, .. } => {
                (Early::get(authority, path, None, Length::AtMost(most), deadline), Want::Get { ranged: false })
            }
            Op::Head { .. } => (Early::head(authority, path, deadline), Want::Head),
            Op::Put { .. } | Op::Begin { .. } | Op::Part { .. } | Op::Finish { .. } => return Err(NotAsked::Signed),
        };
        let conn = match self.conn {
            Some(conn) => conn,
            None => {
                let conn = self.endpoint.connect_requests(self.peer, &self.host).map_err(NotAsked::Connect)?;
                self.conn = Some(conn);
                conn
            }
        };
        let request = self.endpoint.request_early(conn, early).map_err(NotAsked::Request)?;
        Ok((request, want))
    }

    /// Why `object` was not asked, in the machines' allocator.
    fn not_asked(&self, object: &ObjectName, why: &NotAsked<'_>) -> String<Alloc<'a>> {
        match why {
            NotAsked::Invalid => format_in!(self.alloc, "{object}: invalid cache object or byte range"),
            NotAsked::Address(why) => format_in!(self.alloc, "{object}: {why}"),
            NotAsked::Signed => format_in!(
                self.alloc,
                "{object}: only an anonymous read of a public object goes over HTTP/3; a signed request goes over HTTP/1.1"
            ),
            NotAsked::Connect(error) => self.quic_failed(object, error),
            NotAsked::Request(error) => format_in!(self.alloc, "{object}: {error}"),
        }
    }

    /// Why a read failed because its QUIC connection did: the object, the host, how, and the
    /// setting that chose HTTP/3.
    fn quic_failed(&self, object: &ObjectName, why: &dyn fmt::Display) -> String<Alloc<'a>> {
        format_in!(
            self.alloc,
            "{object}: HTTP/3 to {}: {why}. Anonymous reads go over HTTP/3 because {TRANSPORT_SETTING} is \"h3\"; set it to \"h1\" to read over HTTP/1.1",
            self.host
        )
    }

    /// The reply to a read that ended `end`.
    fn ended(&self, pending: Pending<'a, 's>, end: RequestEnd<'s>) -> Result<Reply<'a>, AllocFailure> {
        let Pending { object, want, head, body, range, .. } = pending;
        Ok(match end {
            RequestEnd::Done => {
                let Some(head) = head else {
                    return Ok(Reply::Failed { why: format_in!(self.alloc, "{object}: the HTTP/3 answer ended with no head") });
                };
                // ResponseHead retains only one value per field. Repeated QPACK fields
                // must be rejected by the endpoint before it constructs this head.
                let length = head.content_length.map(|len| format_in!(self.alloc, "{len}"));
                let fields = [
                    head.content_range.as_ref().map(|span| ("content-range", span.as_str())),
                    head.etag.as_ref().map(|etag| ("etag", etag.as_str())),
                    length.as_ref().map(|len| ("content-length", len.as_str())),
                ];
                let mut headers = [("", ""); 3];
                let count = fields.iter().flatten().count();
                let Some(headers) = headers.get_mut(..count) else {
                    return Ok(Reply::Failed { why: format_in!(self.alloc, "{object}: too many HTTP/3 response fields") });
                };
                for (slot, field) in headers.iter_mut().zip(fields.into_iter().flatten()) {
                    *slot = field;
                }
                reply_for(&object, want, head.status, headers, body, self.alloc, range)?
            }
            RequestEnd::TimedOut => Reply::TimedOut,
            RequestEnd::NotStarted { why } => Reply::Failed { why: self.quic_failed(&object, &why) },
            RequestEnd::Lost(error) => Reply::Failed { why: self.quic_failed(&object, &error.why) },
            RequestEnd::Failed(error) => Reply::Failed { why: format_in!(self.alloc, "{object}: {error}") },
            RequestEnd::Reset { code } => Reply::Failed {
                why: format_in!(self.alloc, "{object}: {} reset the request (HTTP/3 error {code:#x})", self.host),
            },
            // This bucket never cancels: a machine's ask is answered or times out.
            RequestEnd::Cancelled => Reply::Failed { why: format_in!(self.alloc, "{object}: the read was cancelled") },
        })
    }

    /// Every datagram the core has, onto the wire.
    fn flush(&mut self) {
        while let Some(transmit) = self.endpoint.next_transmit() {
            self.wire.send(transmit);
        }
    }

    /// Every event of the core, taken.
    fn pump(&mut self) {
        while let Some(event) = self.endpoint.next_event() {
            match event {
                Event::ResponseHead { request, head } => {
                    if let Some(pending) = self.pending.get_mut(&request) {
                        pending.head = Some(head);
                    }
                }
                Event::ResponseData { request, bytes } => {
                    self.endpoint.consumed_response(request, bytes.len());
                    if let Some(pending) = self.pending.get_mut(&request) {
                        if crate::wide(bytes.len()) > pending.most.saturating_sub(crate::wide(pending.body.len())) {
                            self.fail_request(request, &"HTTP/3 data exceeded the requested byte limit");
                        } else if let Err(error) = pending.body.try_extend_from_slice(&bytes) {
                            if let Some(pending) = self.pending.remove(&request) {
                                self.refused(request, pending, error);
                            }
                        }
                    }
                }
                Event::RequestEnded { request, end } => {
                    if let Some(pending) = self.pending.remove(&request) {
                        let ticket = pending.ticket;
                        match self.ended(pending, end) {
                            Ok(reply) => {
                                if let Reply::Got { bytes, .. } = &reply {
                                    self.counts.received = self.counts.received.saturating_add(crate::wide(bytes.len()));
                                }
                                self.answered.push((ticket, reply));
                            }
                            Err(why) => self.answered.refuse(why),
                        }
                    }
                }
                Event::ConnectionClosed { conn, .. } => {
                    if self.conn == Some(conn) {
                        self.conn = None;
                    }
                }
                Event::Ticket { ticket } => {
                    if let Err(mut newest) = self.tickets.try_push(ticket) {
                        // Shift the four entries towards the front, evicting the oldest.
                        for slot in self.tickets.iter_mut().rev() {
                            core::mem::swap(slot, &mut newest);
                        }
                    }
                }
                // A client endpoint serves nothing, and the rest are WebTransport's.
                Event::SessionRequest { .. } | Event::SessionOpened { .. } | Event::SessionClosed { .. }
                | Event::StreamOpened { .. } | Event::StreamData { .. } | Event::StreamFinished { .. }
                | Event::StreamReset { .. } | Event::StreamStopped { .. } | Event::StreamSent { .. }
                | Event::StreamAcked { .. } | Event::StreamsAvailable { .. } | Event::Datagram { .. }
                | Event::Refused { .. } | Event::Request { .. } => {}
            }
        }
    }

    /// A local allocation failed after the endpoint accepted a request. Release it
    /// before reporting the refusal, even when no response could be buffered.
    fn refused(&mut self, request: RequestId, pending: Pending<'a, 's>, why: AllocFailure) {
        match self.endpoint.cancel(request) {
            Ok(()) => self.answered.refuse(why),
            Err(cancel) => {
                let why = format_in!(self.alloc, "{}: {why}, cancellation failed: {cancel}", pending.object);
                self.answered.push((pending.ticket, Reply::Failed { why }));
            }
        }
    }

    fn fail_request(&mut self, request: RequestId, why: &dyn fmt::Display) {
        if let Some(pending) = self.pending.remove(&request) {
            let detail = match self.endpoint.cancel(request) {
                Ok(()) => format_in!(self.alloc, "{}: {why}", pending.object),
                Err(error) => format_in!(self.alloc, "{}: {why}, cancellation failed: {error}", pending.object),
            };
            let reply = Reply::Failed { why: detail };
            self.answered.push((pending.ticket, reply));
        }
    }

    /// Fails every read still waiting, saying `why`.
    fn fail_pending(&mut self, why: &dyn fmt::Display) {
        while let Some((&request, _)) = self.pending.first_key_value() {
            self.fail_request(request, why);
        }
    }

    /// Waits until a read is answered, or the wire's clock reaches `cap`; every answer ready
    /// (none when `cap` came first).
    pub fn wait_until(&mut self, cap: Option<Duration>) -> Replies<'a> {
        for _ in 0..TURNS_MOST_PER_WAIT {
            let now = self.wire.now();
            self.endpoint.advance_clock(now);
            self.pump();
            self.flush();
            if !self.answered.is_empty() || self.pending.is_empty() {
                return core::mem::replace(&mut self.answered, Replies::new(self.alloc));
            }
            if cap.is_some_and(|cap| now >= cap) {
                return Replies::new(self.alloc);
            }
            let Some(next) = self.endpoint.next_deadline() else {
                self.fail_pending(&"the HTTP/3 core holds no deadline while reads wait on it (a bug in the core)");
                continue;
            };
            let until = cap.map_or(next, |cap| cap.min(next));
            // Copied out, so the clock is advanced before the core is handed them (the driver
            // contract's first step).
            let alloc = Alloc::from(self.receive.shared);
            let (came, came_ends) = (&mut self.receive.bytes, &mut self.receive.ends);
            came.clear();
            came_ends.clear();
            let mut oversized = false;
            let mut refused = None;
            Wire::wait(&mut self.wire, until, &mut |from, bytes| {
                if refused.is_some() {
                    return;
                }
                // Bound both packet storage and the table, including empty datagrams.
                if oversized || bytes.len() > 65_535 || came_ends.len() >= 4096 || bytes.len() > (8 << 20) - came.len() {
                    oversized = true;
                    return;
                }
                with alloc = alloc {
                    if let Err(error) = came.try_extend_from_slice(bytes) {
                        refused = Some(error);
                    } else if let Err(error) = came_ends.try_push((from, came.len())) {
                        refused = Some(error.why);
                    }
                };
            });
            if let Some(why) = refused {
                let pending = core::mem::replace(&mut self.pending, BTreeMap::new_in(self.alloc));
                for (request, read) in pending {
                    self.refused(request, read, why);
                }
                return core::mem::replace(&mut self.answered, Replies::new(self.alloc));
            }
            if oversized {
                self.fail_pending(&"HTTP/3 datagram batch exceeded receive limits");
                return core::mem::replace(&mut self.answered, Replies::new(self.alloc));
            }
            let now = self.wire.now();
            self.endpoint.advance_clock(now);
            let mut start = 0;
            for &(from, end) in self.receive.ends.as_slice() {
                let Some(packet) = self.receive.bytes.as_slice().get(start..end) else {
                    self.fail_pending(&"invalid HTTP/3 datagram boundary");
                    return core::mem::replace(&mut self.answered, Replies::new(self.alloc));
                };
                self.endpoint.received(from, packet);
                start = end;
            }
        }
        self.fail_pending(&format_args!("the HTTP/3 core made no progress in {TURNS_MOST_PER_WAIT} turns of one wait"));
        core::mem::replace(&mut self.answered, Replies::new(self.alloc))
    }
}

impl<'a, W: Wire> Bucket<'a> for H3Bucket<'a, '_, W> {
    fn now_ms(&mut self) -> u64 {
        u64::try_from(self.wire.now().as_millis()).unwrap_or(u64::MAX)
    }

    fn send(&mut self, asked: Asks<'a>) {
        let now = self.wire.now();
        self.endpoint.advance_clock(now);
        for Asked { ticket, op, deadline_ms } in asked {
            self.counts.requests = self.counts.requests.saturating_add(1);
            let object = *op.name();
            match self.ask(&op, Duration::from_millis(deadline_ms)) {
                Ok((request, want)) => {
                    let body = Payload::new(self.alloc);
                    let most = op.receives();
                    let range = if let Op::Get { range, .. } = op { range } else { None };
                    let pending = Pending { ticket, object, want, head: None, most, body, range };
                    if let Err(error) = self.pending.try_insert(request, pending) {
                        let (request, pending) = error.value;
                        self.refused(request, pending, error.why);
                    }
                }
                Err(NotAsked::Address(s3::Error::Allocation(why))) => self.answered.refuse(why),
                Err(why) => {
                    let why = self.not_asked(&object, &why);
                    self.answered.push((ticket, Reply::Failed { why }));
                }
            }
        }
        self.pump();
        self.flush();
    }

    fn in_flight(&self) -> usize {
        self.pending.len() + self.answered.len()
    }

    fn wait(&mut self) -> Replies<'a> {
        self.wait_until(None)
    }

    fn counts(&self) -> Counts {
        self.counts
    }
}

/// A bucket that can say, without blocking, which of its asks are answered.
pub trait Ready<'a>: Bucket<'a> {
    /// Every answer ready now; none if none is.
    fn ready(&mut self) -> Replies<'a>;
}

/// One bucket over two transports: anonymous reads over HTTP/3, everything else over
/// HTTP/1.1 (`S`, the [`crate::http::HttpBucket`]). Its clock is `S`'s; an ask's deadline is
/// moved onto the wire's clock as it is routed there.
pub struct Routed<'a, 's, W: Wire, S: Ready<'a>> {
    h3: H3Bucket<'a, 's, W>,
    h1: S,
}

impl<'a, 's, W: Wire, S: Ready<'a>> Routed<'a, 's, W, S> {
    pub fn new(h3: H3Bucket<'a, 's, W>, h1: S) -> Routed<'a, 's, W, S> {
        Routed { h3, h1 }
    }

    /// The HTTP/3 side, for its tickets.
    pub fn h3(&mut self) -> &mut H3Bucket<'a, 's, W> {
        &mut self.h3
    }
}

impl<'a, W: Wire, S: Ready<'a>> Bucket<'a> for Routed<'a, '_, W, S> {
    fn now_ms(&mut self) -> u64 {
        self.h1.now_ms()
    }

    fn send(&mut self, asked: Asks<'a>) {
        let (h1_now, h3_now) = (self.h1.now_ms(), self.h3.now_ms());
        let (mut to_h3, mut to_h1) = (Asks::new(self.h3.alloc), Asks::new(self.h3.alloc));
        for mut it in asked {
            if anonymous(&it.op) {
                it.deadline_ms = it.deadline_ms.saturating_sub(h1_now).saturating_add(h3_now);
                to_h3.push(it);
            } else {
                to_h1.push(it);
            }
        }
        if let Some(cause) = to_h3.failure().or(to_h1.failure()) {
            self.h3.answered.refuse(cause);
            return;
        }
        if !to_h3.is_empty() {
            self.h3.send(to_h3);
        }
        if !to_h1.is_empty() {
            self.h1.send(to_h1);
        }
    }

    fn in_flight(&self) -> usize {
        self.h3.in_flight().saturating_add(self.h1.in_flight())
    }

    fn wait(&mut self) -> Replies<'a> {
        // Bounded: each turn lasts MIXED_SLICE on the wire or ends with answers, and every ask
        // on either side is answered by its deadline.
        for _ in 0..TURNS_MOST_PER_WAIT {
            if self.h3.in_flight() == 0 {
                return Bucket::wait(&mut self.h1);
            }
            if self.h1.in_flight() == 0 {
                return Bucket::wait(&mut self.h3);
            }
            let mut out = self.h1.ready();
            let cap = self.h3.wire.now().saturating_add(MIXED_SLICE);
            out.extend(self.h3.wait_until(Some(cap)));
            if !out.is_empty() {
                return out;
            }
        }
        let mut out = Bucket::wait(&mut self.h3);
        out.extend(Bucket::wait(&mut self.h1));
        out
    }

    fn counts(&self) -> Counts {
        let (a, b) = (self.h3.counts(), self.h1.counts());
        Counts {
            requests: a.requests.saturating_add(b.requests),
            sent: a.sent.saturating_add(b.sent),
            received: a.received.saturating_add(b.received),
        }
    }
}

/// Append a tickets file to `out`, taking at most the [`TICKETS_KEPT`] newest of
/// those within the bounds [`decode_tickets`] holds a file to.
pub fn encode_tickets(tickets: &[h3::Ticket<'_>], out: &mut cap::Vec<u8>, alloc: Alloc<'_>) -> Result<(), AllocFailure> {
    let fitting = tickets.iter().filter_map(|ticket| {
        if ticket.server_name.len() > TICKET_NAME_MOST || ticket.bytes.len() > TICKET_BYTES_MOST {
            return None;
        }
        let Ok(name_len) = u16::try_from(ticket.server_name.len()) else { return None };
        let Ok(bytes_len) = u32::try_from(ticket.bytes.len()) else { return None };
        Some((ticket, name_len, bytes_len))
    });
    let count = fitting.clone().count();
    let kept = u8::try_from(count.min(TICKETS_KEPT)).unwrap_or(u8::MAX);
    let selected = fitting.skip(count - usize::from(kept));
    // Bound by TICKETS_FILE_MOST. Reserve first so refusal leaves the sink intact.
    let len = selected.clone().fold(TICKETS_MAGIC.len() + 2, |len, (ticket, _, _)| {
        len + 2 + ticket.server_name.len() + 8 + 4 + 4 + ticket.bytes.len()
    });
    with alloc = alloc {
        out.try_reserve(len)?;
        out.try_extend_from_slice(TICKETS_MAGIC)?;
        out.try_extend_from_slice(&[TICKETS_LAYOUT, kept])?;
        for (ticket, name_len, bytes_len) in selected {
            out.try_extend_from_slice(&name_len.to_le_bytes())?;
            out.try_extend_from_slice(ticket.server_name.as_bytes())?;
            out.try_extend_from_slice(&ticket.issued_unix_s.to_le_bytes())?;
            out.try_extend_from_slice(&ticket.lifetime_s.to_le_bytes())?;
            out.try_extend_from_slice(&bytes_len.to_le_bytes())?;
            out.try_extend_from_slice(&ticket.bytes)?;
        }
    };
    Ok(())
}

/// The most bytes a tickets file may be: its head and [`TICKETS_KEPT`] tickets at their
/// bounds. A driver reads no more than this.
pub const TICKETS_FILE_MOST: usize =
    TICKETS_MAGIC.len() + 2 + TICKETS_KEPT * (2 + TICKET_NAME_MOST + 8 + 4 + 4 + TICKET_BYTES_MOST);

/// Why a tickets file's bytes were refused. Each is said naming [`TICKETS_FILE`] and asking
/// for it to be deleted: it holds only resumption tickets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TicketsRefused {
    /// The endpoint could not retain a ticket.
    Allocation(AllocFailure),
    /// Past [`TICKETS_FILE_MOST`].
    TooLong { len: usize },
    /// It does not start with [`TICKETS_MAGIC`].
    NotATicketsFile,
    /// It ends before its layout byte.
    NoLayout,
    /// Its layout is not [`TICKETS_LAYOUT`].
    Layout { layout: u8 },
    /// It ends before its count byte.
    NoCount,
    /// It says it holds more than [`TICKETS_KEPT`].
    TooMany { count: usize },
    /// Ticket `ticket` (from 0) is cut short.
    Cut { ticket: usize },
    /// Ticket `ticket`'s server name is past [`TICKET_NAME_MOST`].
    NameTooLong { ticket: usize, len: usize },
    /// Ticket `ticket`'s server name is not UTF-8.
    NameNotUtf8 { ticket: usize },
    /// Ticket `ticket`'s bytes are past [`TICKET_BYTES_MOST`].
    TicketTooLong { ticket: usize, len: usize },
    /// `bytes` bytes follow its last ticket.
    Trailing { bytes: usize },
}

impl fmt::Display for TicketsRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{TICKETS_FILE}: ")?;
        match *self {
            TicketsRefused::Allocation(why) => return write!(f, "{why}"),
            TicketsRefused::TooLong { len } => write!(f, "{len} bytes, past the {TICKETS_FILE_MOST} a tickets file may be")?,
            TicketsRefused::NotATicketsFile => f.write_str("not a tickets file")?,
            TicketsRefused::NoLayout => f.write_str("no layout byte")?,
            TicketsRefused::Layout { layout } => write!(f, "layout {layout}, and this blaze reads layout {TICKETS_LAYOUT}")?,
            TicketsRefused::NoCount => f.write_str("no count")?,
            TicketsRefused::TooMany { count } => write!(f, "{count} tickets, past the {TICKETS_KEPT} kept")?,
            TicketsRefused::Cut { ticket } => write!(f, "ticket {ticket} is cut short")?,
            TicketsRefused::NameTooLong { ticket, len } => write!(f, "ticket {ticket}'s server name is {len} bytes, past {TICKET_NAME_MOST}")?,
            TicketsRefused::NameNotUtf8 { ticket } => write!(f, "ticket {ticket}'s server name is not UTF-8")?,
            TicketsRefused::TicketTooLong { ticket, len } => write!(f, "ticket {ticket} is {len} bytes, past {TICKET_BYTES_MOST}")?,
            TicketsRefused::Trailing { bytes } => write!(f, "{bytes} bytes past its last ticket")?,
        }
        f.write_str(": delete it (it holds only resumption tickets)")
    }
}

impl core::error::Error for TicketsRefused {}

/// The tickets in a tickets file's `bytes` still usable at `now_unix_s`, in `alloc` (the
/// endpoint's, which [`Endpoint::add_ticket`] takes them from): one past its age
/// ([`TICKET_AGE_MOST_S`], or its own lifetime if shorter) is left out, as the server would
/// refuse it. A file of another layout or out of bounds is refused.
pub fn decode_tickets<'s>(bytes: &[u8], now_unix_s: u64, alloc: SharedAlloc<'s>) -> Result<FixedVec<h3::Ticket<'s>, TICKETS_KEPT>, TicketsRefused> {
    if bytes.len() > TICKETS_FILE_MOST {
        return Err(TicketsRefused::TooLong { len: bytes.len() });
    }
    let Some(rest) = bytes.strip_prefix(TICKETS_MAGIC.as_slice()) else {
        return Err(TicketsRefused::NotATicketsFile);
    };
    let (&layout, rest) = rest.split_first().ok_or(TicketsRefused::NoLayout)?;
    if layout != TICKETS_LAYOUT {
        return Err(TicketsRefused::Layout { layout });
    }
    let (&count, rest) = rest.split_first().ok_or(TicketsRefused::NoCount)?;
    let count = usize::from(count);
    if count > TICKETS_KEPT {
        return Err(TicketsRefused::TooMany { count });
    }
    let mut at = Reader { bytes: rest };
    let mut out = FixedVec::new();
    for i in 0..count {
        let short = TicketsRefused::Cut { ticket: i };
        let name_len = usize::from(at.u16().ok_or(short)?);
        if name_len > TICKET_NAME_MOST {
            return Err(TicketsRefused::NameTooLong { ticket: i, len: name_len });
        }
        let name = match core::str::from_utf8(at.take(name_len).ok_or(short)?) {
            Ok(name) => name,
            Err(_) => return Err(TicketsRefused::NameNotUtf8 { ticket: i }),
        };
        let issued_unix_s = at.u64().ok_or(short)?;
        let lifetime_s = at.u32().ok_or(short)?;
        let len = crate::index(at.u32().ok_or(short)?);
        if len > TICKET_BYTES_MOST {
            return Err(TicketsRefused::TicketTooLong { ticket: i, len });
        }
        let ticket = at.take(len).ok_or(short)?;
        let age_most = TICKET_AGE_MOST_S.min(u64::from(lifetime_s));
        if now_unix_s.checked_sub(issued_unix_s).is_some_and(|age| age < age_most) {
            let mut bytes = Vec::new_in(alloc);
            bytes.try_extend_from_slice(ticket).map_err(TicketsRefused::Allocation)?;
            out.push(h3::Ticket {
                server_name: String::try_from_str_in(name, alloc).map_err(TicketsRefused::Allocation)?,
                issued_unix_s,
                lifetime_s,
                bytes,
            }).map_err(|full| TicketsRefused::TooMany { count: full.cap + 1 })?;
        }
    }
    if !at.bytes.is_empty() {
        return Err(TicketsRefused::Trailing { bytes: at.bytes.len() });
    }
    Ok(out)
}

/// A cursor over a tickets file.
struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let head = self.bytes.get(..n)?;
        self.bytes = self.bytes.get(n..)?;
        Some(head)
    }

    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }

    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
}
