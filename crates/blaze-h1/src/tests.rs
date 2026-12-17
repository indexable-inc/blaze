//! The crate's promises, each with its oracle and, for the stateful parser, a planted bug:
//!
//! - a response's body is the same however its bytes are split between feeds;
//! - framing that two readers could take apart differently is refused;
//! - a range is taken only when it is the range asked for;
//! - redirects stop at the policy's count and scheme;
//! - every cap of [`Limits`] and the redirect count, drawn down to its least value, refuses
//!   exactly the response past it (D165), each cap reached.

use core::fmt;

use blaze_own::{Alloc, Vec, format_in};
use blaze_sim::{Broken, Config, NoPlant, Planted, Point, Tape, check, controls};

use crate::{
    Error, Follow, H1Plant, Limits, Method, Origin, Range, Redirects, Request, Response, ResponseOpts,
    Why, write_request,
};

const LIMITS: Limits = Limits { most_head: 16 << 10, most_headers: 64, most_body: 1 << 24, most_chunk_line: 4096 };

type Bytes = Vec<u8, Alloc<'static>>;

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// A parser held to `limits` for an answer to `method`, in the test's heap.
fn parser(limits: Limits, method: Method) -> Response<Alloc<'static>> {
    Response::new(ResponseOpts { limits, method, alloc: heap() })
}

/// The method of a request, HEAD or not.
fn method(head: bool) -> Method {
    if head { Method::Head } else { Method::Other }
}

/// `response` fed in the pieces `cuts` makes (offsets, ascending), then the connection closed.
fn parse(response: &[u8], cuts: &[usize], head: bool) -> Result<(u16, Bytes), Error> {
    parse_planted(LIMITS, response, cuts, head, NoPlant)
}

/// `parse` held to `limits`, its feeds planted with `plant`.
fn parse_planted(
    limits: Limits,
    response: &[u8],
    cuts: &[usize],
    head: bool,
    plant: impl Planted<H1Plant>,
) -> Result<(u16, Bytes), Error> {
    let mut r = parser(limits, method(head));
    let mut out = Vec::new_in(heap());
    let mut from = 0;
    for &cut in cuts.iter().chain(core::iter::once(&response.len())) {
        let cut = cut.clamp(from, response.len());
        let part = response.get(from..cut).expect("clamped split");
        let fed = r.feed_planted(part, &mut out, plant)?;
        if fed.done && fed.consumed < part.len() {
            return Err(Error { at: 0, why: Why::AfterEnd });
        }
        from = cut;
    }
    r.closed()?;
    Ok((r.status(), out))
}

/// A chunked response of `body`, cut into chunks of the drawn sizes, with extensions and a
/// trailer now and then.
fn chunked(tape: &Tape, body: &[u8]) -> Bytes {
    let mut out = Vec::from_slice_in(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nX-A: b\r\n\r\n", heap());
    let mut rest = body;
    while !rest.is_empty() {
        let size = tape.int_in(1usize..=300, "chunk").min(rest.len());
        out.extend_from_slice(format_in!(heap(), "{size:x}").as_bytes());
        if tape.coin("extension") {
            out.extend_from_slice(b";name=value");
        }
        out.extend_from_slice(b"\r\n");
        let (data, tail) = rest.get(..size).zip(rest.get(size..)).expect("bounded chunk");
        out.extend_from_slice(data);
        out.extend_from_slice(b"\r\n");
        rest = tail;
    }
    out.extend_from_slice(b"0\r\n");
    if tape.coin("trailer") {
        out.extend_from_slice(b"Checksum: abc\r\n");
    }
    out.extend_from_slice(b"\r\n");
    out
}

/// The invariant of the split oracle: one body however the response is cut.
#[derive(Clone, PartialEq, Eq, Debug)]
enum SplitBroken {
    /// Cut at `cut` (or, `None`, at many places), the body read is not the body sent: refused
    /// for `refused`, or other bytes.
    Differs { cut: Option<usize>, refused: Option<Error> },
}

impl fmt::Display for SplitBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let SplitBroken::Differs { cut, refused } = self;
        match cut {
            Some(cut) => write!(f, "the chunked body differs when cut at {cut}")?,
            None => f.write_str("the chunked body differs when cut in many places")?,
        }
        match refused {
            Some(error) => write!(f, ": refused: {error}"),
            None => Ok(()),
        }
    }
}

blaze_sim::plants! {
    /// The bugs planted in the parser, each with the invariant that must catch it.
    enum SplitPlant breaks SplitBroken {
        /// The parser as it is.
        None,
        /// A size line cut between feeds loses its first digits: the body read is not the sent.
        SizeLineRestarts => SplitBroken::Differs { .. },
    }
}

impl SplitPlant {
    /// The parser's plant this control plants.
    fn planted(self) -> H1Plant {
        match self {
            SplitPlant::None => H1Plant::None,
            SplitPlant::SizeLineRestarts => H1Plant::SizeLineRestarts,
        }
    }
}

fn every_split(tape: &Tape, plant: impl Planted<H1Plant>) -> Result<(), Broken<SplitBroken>> {
    let body = tape.bytes(0..=700, "body");
    let response = chunked(tape, &body);
    let differs = |cut, refused| Broken::Oracle(SplitBroken::Differs { cut, refused });
    for cut in 0..=response.len() {
        let (status, got) = parse_planted(LIMITS, &response, &[cut], false, plant)
            .map_err(|e| differs(Some(cut), Some(e)))?;
        if status != 200 || got.as_slice() != body.as_slice() {
            return Err(differs(Some(cut), None));
        }
    }
    let cuts = {
        let mut cuts = tape.vec(0..=20, "cuts", |t| t.index(response.len() + 1, "cut"));
        cuts.sort_unstable();
        cuts
    };
    let (_, got) = parse_planted(LIMITS, &response, &cuts, false, plant).map_err(|e| differs(None, Some(e)))?;
    if got.as_slice() != body.as_slice() {
        return Err(differs(None, None));
    }
    Ok(())
}

#[test]
fn a_chunked_body_is_the_same_at_every_split() {
    check(Config::cases(48), |tape| every_split(tape, NoPlant));
}

#[test]
fn every_parser_plant_is_caught_by_its_invariant() {
    controls(Config::cases(48), |tape, plant: SplitPlant| every_split(tape, plant.planted()));
}

// The caps, drawn (D165): each field of `Limits` and the redirect count down to its least
// value, the response built small enough that every cap is met and passed.

impl blaze_sim::Limits for Limits {
    const SHIPPED: Limits = Limits::SHIPPED;

    fn draw(tape: &Tape) -> Limits {
        let shipped = Limits::SHIPPED;
        Limits {
            most_head: tape.limit(shipped.most_head, 1, "most head"),
            most_headers: tape.limit(shipped.most_headers, 0, "most headers"),
            most_body: tape.limit(shipped.most_body, 0, "most body"),
            most_chunk_line: tape.limit(shipped.most_chunk_line, 1, "most chunk line"),
        }
    }
}

blaze_sim::points! {
    /// Where the caps' simulation has to get.
    enum CapPoint {
        /// A head past `most_head` was refused.
        HeadOver,
        /// More header lines than `most_headers` were refused.
        HeadersOver,
        /// A body past `most_body` was refused.
        BodyOver,
        /// A chunk-size line past `most_chunk_line` was refused.
        ChunkLineOver,
        /// A response within every cap was read whole.
        Read,
        /// A redirect past the policy's `most` was refused.
        RedirectsOver,
        /// A redirect within the policy's `most` was followed.
        Followed,
    }
}

/// The invariant of the caps' oracle: the parser refuses a response for a cap exactly when the
/// response passes it, naming the cap, and reads the body of one within every cap.
#[derive(Clone, PartialEq, Eq, Debug)]
enum CapBroken {
    /// The parser's answer is not the one the caps say.
    Disagrees { expected: Result<Bytes, Why>, got: Result<Bytes, Error> },
    /// The redirect at `hop` was answered other than the policy's count says.
    Redirect { hop: u8, most: u8, got: Result<bool, Why> },
}

impl fmt::Display for CapBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapBroken::Disagrees { expected, got } => {
                write!(f, "the caps say {expected:?}, the parser answered {got:?}")
            }
            CapBroken::Redirect { hop, most, got } => {
                write!(f, "redirect {hop} under a policy of at most {most} was answered {got:?}")
            }
        }
    }
}

/// One case: the caps drawn, then a chunked response of a few headers and one chunk with an
/// extension, each part sized so that the drawn caps are met and passed, read whole and judged
/// against what the caps say; then a redirect loop under a drawn count.
fn caps(tape: &Tape) -> Result<(), Broken<CapBroken>> {
    let limits: Limits = tape.limits();
    let headers = tape.int_in(0usize..=3, "headers");
    let ext = tape.int_in(0usize..=6, "extension");
    let data = tape.bytes(1..=8, "data");
    let mut head = Vec::from_slice_in(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n", heap());
    for _ in 0..headers {
        head.extend_from_slice(b"X-N: v\r\n");
    }
    head.extend_from_slice(b"\r\n");
    let mut size_line = format_in!(heap(), "{:x}", data.len()).into_bytes();
    if ext > 0 {
        size_line.push(b';');
        size_line.resize(size_line.len() + ext, b'a');
    }
    size_line.extend_from_slice(b"\r\n");
    let head_len = head.len();
    let mut bytes = head;
    bytes.extend_from_slice(&size_line);
    bytes.extend_from_slice(&data);
    bytes.extend_from_slice(b"\r\n0\r\n\r\n");
    let line_most = usize::from(limits.most_chunk_line);
    let (expected, point) = if usize::try_from(limits.most_head).is_ok_and(|most| head_len > most) {
        (Err(Why::HeadOver { most: limits.most_head }), CapPoint::HeadOver)
    } else if headers + 1 > usize::from(limits.most_headers) {
        (Err(Why::HeadersOver { most: limits.most_headers }), CapPoint::HeadersOver)
    } else if size_line.len() > line_most {
        (Err(Why::ChunkLineOver { most: limits.most_chunk_line }), CapPoint::ChunkLineOver)
    } else if usize::try_from(limits.most_body).is_ok_and(|most| data.len() > most) {
        (Err(Why::BodyOver { most: limits.most_body }), CapPoint::BodyOver)
    } else {
        (Ok(Vec::from_slice_in(&data, heap())), CapPoint::Read)
    };
    let got = parse_planted(limits, &bytes, &[], false, NoPlant).map(|(_, body)| body);
    if got.as_ref().map_err(|e| &e.why) != expected.as_ref() {
        return Err(Broken::Oracle(CapBroken::Disagrees { expected, got }));
    }
    tape.reach(point);
    redirects(tape)
}

/// The same `Location` again and again under a drawn count: followed while under it, refused
/// at it, by the count.
fn redirects(tape: &Tape) -> Result<(), Broken<CapBroken>> {
    let most = tape.limit(5u8, 0, "most redirects");
    let hops = tape.int_in(0u8..=7, "hops");
    let policy = Redirects { most, cross_scheme: false, cross_origin: true };
    let from = Origin { scheme: "https", authority: "crates.io" };
    let mut follow = Follow::new(policy);
    for hop in 0..hops {
        let got = follow.next(from, 302, at("/again")).map(|next| next.is_some());
        let expected = if hop < most { Ok(true) } else { Err(Why::RedirectsOver { most }) };
        if got != expected {
            return Err(Broken::Oracle(CapBroken::Redirect { hop, most, got }));
        }
        match got {
            Ok(_) => tape.reach(CapPoint::Followed),
            Err(_) => {
                tape.reach(CapPoint::RedirectsOver);
                break;
            }
        }
    }
    Ok(())
}

/// Each cap is passed only when the caps before it in the response are met, and a drawn cap is
/// mostly at its least value, so the later caps (the body, a whole read) are rare: the cases are
/// many, and each is a parse of under 100 bytes.
#[test]
fn every_cap_refuses_exactly_what_passes_it() {
    check(Config::cases(4000).must_reach_points(CapPoint::IDS), caps);
}

#[test]
fn length_close_and_empty_bodies() {
    let r = b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello";
    let (status, body) = parse(r, &[3, 30], false).expect("length");
    assert_eq!((status, body.as_slice()), (200, b"hello".as_slice()));
    let r = b"HTTP/1.0 200 OK\r\n\r\nuntil the end";
    assert_eq!(parse(r, &[], false).expect("close").1.as_slice(), b"until the end");
    let r = b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n";
    assert_eq!(parse(r, &[], true).expect("head").1.as_slice(), b"");
    let head = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n";
    assert_eq!(parse(head, &[], true).expect("HEAD coding metadata").1.as_slice(), b"");
    let cached = b"HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: gzip, chunked\r\n\r\n";
    assert_eq!(parse(cached, &[], false).expect("304 coding metadata").1.as_slice(), b"");
    let r = b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 204 No Content\r\n\r\n";
    assert_eq!(parse(r, &[], false).expect("interim").0, 204);
    let r = b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nhello";
    assert_eq!(parse(r, &[], false).map_err(|e| e.why), Err(Why::Truncated { body: 5 }));
}

#[test]
fn ambiguous_framing_is_refused() {
    let refused = |r: &[u8]| parse(r, &[], false).map_err(|e| e.why);
    assert_eq!(
        refused(b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n"),
        Err(Why::LengthAndChunked)
    );
    assert_eq!(refused(b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\n"), Err(Why::ContentLength));
    assert_eq!(refused(b"HTTP/1.1 200 OK\r\nContent-Length: +3\r\n\r\n"), Err(Why::ContentLength));
    assert_eq!(refused(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n"), Err(Why::TransferEncoding));
    assert_eq!(refused(b"HTTP/1.1 200 OK\r\nX-Bad : v\r\n\r\n"), Err(Why::HeaderLine));
    assert_eq!(refused(b"HTTP/1.1 200 OK\r\nX: a\r\n folded\r\n\r\n"), Err(Why::HeaderLine));
    assert_eq!(refused(b"HTTP/2 200\r\n\r\n"), Err(Why::StatusLine));
    assert_eq!(refused(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\n"), Err(Why::ChunkSize));
    assert_eq!(refused(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nab\r\n"), Err(Why::ChunkEnd));
    let small = Limits { most_head: 32, ..LIMITS };
    let mut r = parser(small, Method::Other);
    let got = r.feed(b"HTTP/1.1 200 OK\r\nX-Long: aaaaaaaaaaaaaaaaaaaaaaaa\r\n\r\n", &mut Vec::new_in(heap()));
    assert_eq!(got.map_err(|e| e.why), Err(Why::HeadOver { most: 32 }));
    let small = Limits { most_body: 4, ..LIMITS };
    // The deprecated constructor still answers as `new` does.
    let mut r = Response::new_in(small, false, heap());
    let got = r.feed(b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n", &mut Vec::new_in(heap()));
    assert_eq!(got.map_err(|e| e.why), Err(Why::BodyOver { most: 4 }));
    // The head a bound refused still says what it answered: a ranged request's 404 is named
    // by its status (bstd tests requests_servers `Server::Missing`), never by a zero. Remove
    // the bound's move to after `self.state` in `parse_head` and this reads 0.
    let mut r = parser(small, Method::Other);
    let got = r.feed(b"HTTP/1.1 404 Not Found\r\nContent-Length: 7\r\n\r\nmissing", &mut Vec::new_in(heap()));
    assert_eq!(got.map_err(|e| e.why), Err(Why::BodyOver { most: 4 }));
    assert!(r.has_head(), "the refused head was read whole");
    assert_eq!(r.status(), 404);
    assert_eq!(r.body_len(), 0, "no byte of a refused body is taken");
    assert_eq!(r.ranged(Range { first: 0, last: Some(1) }).map_err(|e| e.why), Err(Why::RangeStatus { status: 404 }));
    let small = Limits { most_chunk_line: 8, ..LIMITS };
    let mut r = parser(small, Method::Other);
    let got = r.feed(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1;abcdefgh\r\n", &mut Vec::new_in(heap()));
    assert_eq!(got.map_err(|e| e.why), Err(Why::ChunkLineOver { most: 8 }));
}

#[test]
fn singleton_fields_cannot_repeat_or_move_into_trailers() {
    let singletons = [
        ("Content-Type", "content-type"), ("Content-Location", "content-location"),
        ("Authorization", "authorization"), ("Proxy-Authorization", "proxy-authorization"),
    ];
    for (name, lower) in singletons {
        let wire = format_in!(heap(), "HTTP/1.1 200 OK\r\n{name}: one\r\n{lower}: two\r\n\r\n");
        assert_eq!(parse(wire.as_bytes(), &[], false).map_err(|e| e.why), Err(Why::HeaderLine), "{name}");
        let request = Request {
            method: "GET", target: "/", host: "example.org", range: None, body_len: None, close: true,
            headers: &[(name, "one"), (lower, "two")],
        };
        let result = write_request(&request, &mut Vec::new_in(heap())).map_err(|e| e.why);
        assert_eq!(result, Err(Why::HeaderName { index: 1 }), "{lower}");
    }
    for name in singletons.into_iter().map(|(name, _)| name).chain([
        "TE", "Expect", "If-Match", "If-None-Match", "If-Modified-Since", "If-Unmodified-Since", "If-Range",
    ]) {
        let wire = format_in!(heap(), "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n{name}: x\r\n\r\n");
        assert_eq!(parse(wire.as_bytes(), &[], false).map_err(|e| e.why), Err(Why::HeaderLine), "{name}");
    }
}

#[test]
fn bodyless_transfer_codings_are_checked_in_order() {
    for (status, head) in [(200, true), (304, false)] {
        for coding in [
            "chunked, gzip", "gzip, CHUNKED, chunked", "chunked;ext=x", ", ,", "chunked,,gzip",
            "bad/name", "foo;a=\"open", "foo;a=", "chunked\r\nTransfer-Encoding: chunked",
        ] {
            let wire = format_in!(heap(), "HTTP/1.1 {status} OK\r\nTransfer-Encoding: {coding}\r\n\r\n");
            assert_eq!(parse(wire.as_bytes(), &[], head).map_err(|e| e.why), Err(Why::TransferEncoding), "{coding}");
        }
        let wire = format_in!(heap(), "HTTP/1.1 {status} OK\r\nTransfer-Encoding: foo;a=\"x,\\\"y\", CHUNKED\r\n\r\n");
        assert!(parse(wire.as_bytes(), &[], head).expect("quoted parameter").1.is_empty());
        for coding in [",gzip,,chunked, ", "gzip\r\nTransfer-Encoding: chunked", "gzip"] {
            let wire = format_in!(heap(), "HTTP/1.1 {status} OK\r\nTransfer-Encoding: {coding}\r\n\r\n");
            assert!(parse(wire.as_bytes(), &[], head).expect("coding metadata").1.is_empty());
        }
    }
}

#[test]
fn chunk_size_width_and_trailer_bytes_have_exact_bounds() {
    let wire = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n00000000000000001\r\nx\r\n00000000000000000\r\n\r\n";
    assert_eq!(parse(wire, &[], false).expect("leading zeroes").1.as_slice(), b"x");
    let wire = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX: 01234567890123456789\r\nY: 01234567890123456789\r\n\r\n";
    for cut in 0..=wire.len() {
        let read = |most_head| parse_planted(Limits { most_head, ..LIMITS }, wire, &[cut], false, NoPlant);
        assert!(read(52).is_ok());
        assert_eq!(read(51).map_err(|e| e.why), Err(Why::HeadOver { most: 51 }));
    }
}

#[test]
fn line_and_framing_errors_survive_every_split() {
    for (wire, why) in [
        ("HTTP/1.1 200 OK\n\r\n", Why::StatusLine),
        ("HTTP/1.1 200 O\rK\r\n\r\n", Why::StatusLine),
        ("HTTP/1.1 302 Found\r\nLocation: /a\nb\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nContent-Length: -0\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 200 OK\r\nContent-Length: ０\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 200 OK\r\nContent-Length: 0, 1\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 103 Early\r\nContent-Length: 0\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 204 Empty\r\nTransfer-Encoding: chunked\r\n\r\n", Why::TransferEncoding),
        ("HTTP/1.1 304 Cached\r\nTransfer-Encoding: chunked\r\nContent-Length: 0\r\n\r\n", Why::LengthAndChunked),
        ("HTTP/1.1 200\tOK\r\n\r\n", Why::StatusLine),
        ("HTTP/1.1 200 O\x7fK\r\n\r\n", Why::StatusLine),
        ("HTTP/1.1 600 Invalid\r\n\r\n", Why::StatusLine),
        ("HTTP/1.1 200 OK\r\nX\t: a\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nX: a\0b\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nX: a\rb\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nContent-Length: 0, 0\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 200 OK\r\nContent-Length: 1\r\ncontent-length: 01\r\n\r\nx", Why::ContentLength),
        ("HTTP/1.1 200 OK\r\nContent-Length: 0\r\nContent-Length: 0\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 200 OK\r\nETag: \"a\"\r\netag: \"a\"\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nHost: a\r\nHOST: b\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nRange: bytes=0-\r\nrange: bytes=1-\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nLocation: /a\r\nlocation: /a\r\n\r\n", Why::Location),
        ("HTTP/1.1 200 OK\r\nContent-Range: bytes 0-0/1\r\ncontent-range: bytes 0-0/1\r\n\r\n", Why::ContentRange),
        ("HTTP/1.1 205 Reset\r\nContent-Length: 1\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 205 Reset\r\n\r\nx", Why::BodyOver { most: 0 }),
        ("HTTP/1.1 205 Reset\r\nTransfer-Encoding: chunked\r\n\r\n1\r\n", Why::BodyOver { most: 0 }),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nETag: a\r\n\r\n0\r\netag: b\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nETag: a\r\netag: b\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nContent-Length: 18446744073709551616\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 204 Empty\r\nContent-Length: 0\r\n\r\n", Why::ContentLength),
        ("HTTP/1.1 103 Hints\r\nTransfer-Encoding: chunked\r\n\r\n", Why::TransferEncoding),
        ("HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n", Why::TransferEncoding),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 0\r\n\r\n", Why::LengthAndChunked),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1;x=\r\n", Why::ChunkSize),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0;x=\"a\\\"\r\n\r\n", Why::ChunkSize),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0;x=\"a\\\x01\"\r\n\r\n", Why::ChunkSize),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0;x=a,b\r\n\r\n", Why::ChunkSize),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx\n", Why::ChunkEnd),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx\r0", Why::ChunkEnd),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX: a\rb\r\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n10000000000000000\r\n", Why::ChunkSize),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\n\r\n", Why::ChunkSize),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX: a\n\r\n", Why::HeaderLine),
        ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nContent-Length: 0\r\n\r\n", Why::HeaderLine),
    ] {
        for cut in 0..=wire.len() {
            assert_eq!(parse(wire.as_bytes(), &[cut], false).map_err(|e| e.why), Err(why), "{wire:?} at {cut}");
        }
    }
    let reset = b"HTTP/1.1 205 Reset\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n";
    assert_eq!(parse(reset, &[], false).expect("empty reset").0, 205);
    let chunk = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1 ; x = \"a\\\"b\"\r\nx\r\n0\r\nX: a\r\nY: b\r\n\r\n";
    assert_eq!(parse(chunk, &[], false).expect("quoted extension").1.as_slice(), b"x");
    let tabs = b"HTTP/1.1 200 All\tGood\r\nTransfer-Encoding:\tchunked\t\r\n\r\n1\t;\tx\t=\ty\r\nx\r\n0\r\n\r\n";
    for cut in 0..=tabs.len() {
        assert_eq!(parse(tabs, &[cut], false).expect("tab whitespace").1.as_slice(), b"x", "cut at {cut}");
    }
    let limits = Limits { most_headers: 1, ..LIMITS };
    assert_eq!(parse_planted(limits, chunk, &[], false, NoPlant).map_err(|e| e.why), Err(Why::HeadersOver { most: 1 }));
}

#[test]
fn interim_heads_share_the_budget_and_failure_is_terminal() {
    let mut r = parser(Limits { most_head: 32, ..LIMITS }, Method::Other);
    r.feed_head(b"HTTP/1.1 100 Continue\r\n\r\n").expect("interim");
    let error = r.feed_head(b"HTTP/1.1 200 OK\r\n\r\n").expect_err("combined head budget");
    assert_eq!(error.why, Why::HeadOver { most: 32 });
    let mut out = Vec::new_in(heap());
    assert_eq!(r.feed(b"x", &mut out), Err(error));
    assert_eq!(r.feed_head(b"\r\n"), Err(error));
    assert_eq!(r.closed(), Err(error));
    assert!(out.is_empty() && !r.reusable());
}

fn ranged(response: &[u8], asked: Range) -> Result<(u64, u64), Why> {
    let mut r = parser(LIMITS, Method::Other);
    r.feed(response, &mut Vec::new_in(heap())).map_err(|e| e.why)?;
    r.ranged(asked).map(|got| (got.first, got.last)).map_err(|e| e.why)
}

#[test]
fn a_range_is_taken_only_as_asked() {
    let asked = Range { first: 100, last: Some(199) };
    let ok = b"HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 100-199/1000\r\nContent-Length: 100\r\n\r\n";
    assert_eq!(ranged(ok, asked), Ok((100, 199)));
    let repeated = b"HTTP/1.1 206 Partial\r\nContent-Range: bytes 100-199/200\r\ncontent-range: bytes 100-199/200\r\n\r\n";
    assert_eq!(ranged(repeated, asked), Err(Why::ContentRange));
    let overflow = b"HTTP/1.1 206 Partial\r\nContent-Range: bytes 100-199/18446744073709551616\r\n\r\n";
    assert_eq!(ranged(overflow, asked), Err(Why::ContentRange));
    let short_body = b"HTTP/1.1 206 Partial\r\nContent-Range: bytes 100-199/200\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\n\r\n";
    assert_eq!(ranged(short_body, asked), Err(Why::RangeMismatch { first: 100, last: 199 }));
    // Short because the resource ends there.
    let short = b"HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 100-149/150\r\nContent-Length: 50\r\n\r\n";
    assert_eq!(ranged(short, asked), Ok((100, 149)));
    // Short for no reason, or elsewhere.
    let cut = b"HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 100-149/1000\r\nContent-Length: 50\r\n\r\n";
    assert_eq!(ranged(cut, asked), Err(Why::RangeMismatch { first: 100, last: 149 }));
    let other = b"HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 0-99/1000\r\nContent-Length: 100\r\n\r\n";
    assert_eq!(ranged(other, asked), Err(Why::RangeMismatch { first: 0, last: 99 }));
    // A length that is not the range's.
    let long = b"HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 100-199/1000\r\nContent-Length: 101\r\n\r\n";
    assert_eq!(ranged(long, asked), Err(Why::RangeMismatch { first: 100, last: 199 }));
    // The whole resource for a ranged request: refused, not taken as the range.
    let whole = b"HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\n";
    assert_eq!(ranged(whole, asked), Err(Why::RangeStatus { status: 200 }));
    let open = Range { first: 900, last: None };
    let tail = b"HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 900-999/1000\r\nContent-Length: 100\r\n\r\n";
    assert_eq!(ranged(tail, open), Ok((900, 999)));
}

#[test]
fn redirects_are_bounded_and_keep_their_scheme() {
    let policy = Redirects { most: 5, cross_scheme: false, cross_origin: true };
    let from = Origin { scheme: "https", authority: "crates.io" };
    // A loop: the same Location again and again stops at the count.
    let mut follow = Follow::new(policy);
    let mut stopped = None;
    for i in 0..100 {
        match follow.next(from, 302, at("/api/v1/crates/x/download")) {
            Ok(Some(_)) => {}
            Ok(None) => panic!("302 is a redirect"),
            Err(why) => {
                stopped = Some((i, why));
                break;
            }
        }
    }
    assert_eq!(stopped, Some((5, Why::RedirectsOver { most: 5 })));
    let mut follow = Follow::new(policy);
    let hop = follow.next(from, 302, at("https://static.crates.io/crates/x/x-1.0.0.crate#f")).expect("cross-origin");
    let hop = hop.expect("a hop");
    assert_eq!((hop.origin.authority, hop.target), ("static.crates.io", "/crates/x/x-1.0.0.crate"));
    assert_eq!(follow.next(from, 301, at("http://crates.io/")), Err(Why::RedirectScheme));
    assert_eq!(follow.next(from, 307, at("../relative")), Err(Why::Location));
    assert_eq!(follow.next(from, 307, at("https://user@evil/")), Err(Why::Location));
    assert_eq!(follow.next(from, 308, None), Err(Why::NoLocation));
    assert_eq!(follow.next(from, 200, None), Ok(None));
    let same = Redirects { cross_origin: false, ..policy };
    let mut follow = Follow::new(same);
    assert_eq!(follow.next(from, 302, at("https://elsewhere/x")), Err(Why::RedirectOrigin));
    assert!(follow.next(from, 302, at("https://crates.io:443/x")).is_ok());
}

#[test]
fn redirects_validate_each_destination_before_counting_a_hop() {
    let from = Origin { scheme: "https", authority: "example.test" };
    let policy = Redirects { most: 2, cross_scheme: true, cross_origin: true };
    let mut follow = Follow::new(policy);
    assert!(matches!(follow.next(from, 302, Some(b"/\xff")), Err(Why::LocationEncoding(e)) if e.valid_up_to() == 1));
    for bad in ["ftp://host/", "//user:pw@host/", "//host:65536/", "//[broken]/", "/\\host/", "///host/"] {
        assert_eq!(follow.next(from, 302, at(bad)), Err(Why::Location));
    }
    assert_eq!(follow.next(from, 302, at("HTTP://host/")), Err(Why::RedirectScheme));
    assert_eq!(follow.hops(), 0);
    let plain = Origin { scheme: "http", ..from };
    assert!(follow.next(plain, 302, at("https://example.test/")).is_ok());
    let mut same = Follow::new(Redirects { cross_origin: false, ..policy });
    assert_eq!(same.next(plain, 302, at("https://example.test/")), Err(Why::RedirectOrigin));
    assert_eq!(same.next(from, 302, at("//example.test:80/")), Err(Why::RedirectOrigin));
    assert!(same.next(from, 302, at("//EXAMPLE.test:443/a")).is_ok());
}

fn at(location: &str) -> Option<&[u8]> {
    Some(location.as_bytes())
}

#[test]
fn requests_are_written_in_one_order_and_checked() {
    let mut out = Vec::new_in(heap());
    let request = Request {
        method: "GET",
        target: "/pack/abc",
        host: "cache.example:8443",
        range: Some(Range { first: 10, last: Some(19) }),
        headers: &[("User-Agent", "blaze\tclient"), ("Accept", "*/*")],
        body_len: None,
        close: true,
    };
    write_request(&request, &mut out).expect("written");
    assert_eq!(
        out.as_slice(),
        b"GET /pack/abc HTTP/1.1\r\nHost: cache.example:8443\r\nRange: bytes=10-19\r\nUser-Agent: blaze\tclient\r\nAccept: */*\r\nConnection: close\r\n\r\n"
    );
    let refuse = |r: Request<'_>| write_request(&r, &mut Vec::new_in(heap())).map_err(|e| e.why);
    for value in ["a\0b", "a\x0bb", "a\x7fb"] {
        assert_eq!(refuse(Request { headers: &[("X", value)], ..request }), Err(Why::HeaderValue { index: 0 }));
    }
    assert_eq!(refuse(Request { headers: &[("X", "a\r\nInjected: 1")], ..request }), Err(Why::HeaderValue { index: 0 }));
    assert_eq!(refuse(Request { headers: &[("Bad Name", "a")], ..request }), Err(Why::HeaderName { index: 0 }));
    assert_eq!(refuse(Request { headers: &[("a", "b"), ("host", "evil")], ..request }), Err(Why::HeaderName { index: 1 }));
    for (first, second) in [("ETag", "etag"), ("Content-Range", "content-range"), ("Location", "location")] {
        let headers = [(first, "a"), (second, "b")];
        assert_eq!(refuse(Request { headers: &headers, ..request }), Err(Why::HeaderName { index: 1 }));
    }
    assert_eq!(refuse(Request { target: "/a b", ..request }), Err(Why::Target));
    assert_eq!(refuse(Request { method: "GET\n", ..request }), Err(Why::Method));
    for host in ["[]", "[::1]x", "host:", "host:+80", "host:65536", "a@b"] {
        assert_eq!(refuse(Request { host, ..request }), Err(Why::Host));
    }
    for target in ["/a#b", "/\\other", "http://other/", "http://user@cache.example:8443/"] {
        assert_eq!(refuse(Request { target, ..request }), Err(Why::Target));
    }
    for name in ["cOnTeNt-LeNgTh", "Transfer-Encoding"] {
        let before = out.len();
        let headers = [(name, "0")];
        let bad = Request { headers: &headers, body_len: Some(1), ..request };
        assert_eq!(write_request(&bad, &mut out).map_err(|e| e.why), Err(Why::HeaderName { index: 0 }));
        assert_eq!(out.len(), before);
    }
    let proxy = Request { host: "[::1]", target: "http://[::1]:80/a?q", ..request };
    write_request(&proxy, &mut out).expect("absolute proxy target");
    assert_eq!(refuse(Request { range: Some(Range { first: 5, last: Some(4) }), ..request }), Err(Why::RangeOrder { first: 5, last: 4 }));
}

/// `feed_head` stops where the body starts, interim heads read past; the rest is the body's.
/// A connection is kept only as RFC 9112 section 9.3 says.
#[test]
fn the_head_alone_is_taken_and_the_connection_kept_by_the_rules() {
    let bytes = b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nX:\ta\tb\t\r\nContent-Length: 3\r\n\r\nabc";
    for cut in 1..bytes.len() {
        let mut r = parser(LIMITS, Method::Other);
        let first = r.feed_head(bytes.get(..cut).expect("prefix")).expect("a head");
        let second = r.feed_head(bytes.get(first.consumed..).expect("remainder")).expect("a head");
        assert_eq!(first.consumed + second.consumed, bytes.len() - 3, "cut at {cut}");
        assert!(r.has_head() && !second.done && r.content_length() == Some(3), "cut at {cut}");
        assert_eq!(r.header("X"), Some(b"a\tb".as_slice()));
        let mut out = Vec::new_in(heap());
        assert_eq!(r.feed(b"abc", &mut out).map(|it| it.done), Ok(true));
        assert_eq!(out.as_slice(), b"abc");
        assert!(r.reusable());
    }
    let kept = |head: &[u8], method_head: bool| {
        let mut r = parser(LIMITS, method(method_head));
        r.feed_head(head).expect("a head");
        (r.reusable(), r.content_length())
    };
    assert_eq!(kept(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n", false), (true, Some(0)));
    assert_eq!(kept(b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 0\r\n\r\n", false), (false, Some(0)));
    assert_eq!(kept(b"HTTP/1.0 200 OK\r\nContent-Length: 0\r\n\r\n", false), (false, Some(0)));
    assert_eq!(kept(b"HTTP/1.0 200 OK\r\nConnection: Keep-Alive\r\nContent-Length: 0\r\n\r\n", false), (true, Some(0)));
    assert_eq!(kept(b"HTTP/1.1 200 OK\r\n\r\n", false), (false, None));
    assert_eq!(kept(b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\n", true), (true, None));
}
