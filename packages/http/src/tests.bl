//! The core driven by hand: scripted bytes in, a clock the test sets, and what it asks and
//! tells checked. No socket, runtime or real clock. Everything is in the tests' heap
//! (`blaze_own::testing::heap()`); TLS tests drive an in-memory `blaze-tls` server.

use core::{fmt, time::Duration};

use blaze_own::{Alloc, SharedAlloc, String, cap::Vec, testing::heap};

use crate::{
    Client, Completion, Config, ConfigOpts, ConnId, Error, Event, IDLE_FOR, Io, IoWhy, Kind,
    Method, Proxies, Proxy, ProxyKind, Request, RequestId, Step, Tls, Var, client::redirect_to,
    must_err, must_ok, must_some, proxy::{Credentials, Handshake},
};

const TIMEOUT: Duration = Duration::from_secs(30);

/// The tests' allocator.
type A = SharedAlloc<'static>;

fn shared() -> A {
    heap().shared()
}

fn s(text: &str) -> String<A> {
    String::from_str_in(text, shared())
}

/// `it` as its `Display` says it.
fn said(it: &impl fmt::Display) -> String<A> {
    blaze_own::text::format(shared(), core::format_args!("{it}"))
}

/// Bytes that are ASCII, as text.
fn text(bytes: &[u8]) -> &str {
    must_ok(core::str::from_utf8(bytes), "UTF-8 text")
}

fn config(tls: Tls) -> Config<'static> {
    Config::new(ConfigOpts { tls, user_agent: "blaze-test", timeout: TIMEOUT, alloc: shared() })
}

fn no_roots() -> Tls {
    must_ok(crate::roots::with_roots(crate::roots::empty_roots()), "empty root store")
}

/// A client for plain HTTP: its TLS has no roots, and no test of it reaches TLS.
fn client() -> Client<'static> {
    Client::new(config(no_roots()))
}

fn get(url: &str) -> Request<'static> {
    Request::get(url, shared())
}

fn ios(client: &mut Client<'static>) -> Vec<Io<'static>> using alloc: Alloc<'_> {
    let mut out = Vec::new();
    while let Some(io) = client.next_io() {
        out.push(io);
    }
    out
}

fn events(client: &mut Client<'static>) -> Vec<Event<'static>> using alloc: Alloc<'_> {
    let mut out = Vec::new();
    while let Some(event) = client.next_event() {
        out.push(event);
    }
    out
}

/// Every send the client asks of `conn` until it asks none, each completed: their bytes. The
/// other IO it asks meanwhile is dropped.
fn sent(client: &mut Client<'static>, conn: ConnId) -> Vec<u8> using alloc: Alloc<'_> {
    let mut written = Vec::new();
    for _ in 0..16 {
        let mut any = false;
        while let Some(io) = client.next_io() {
            if let Io::Send { conn: on, bytes } = io {
                assert_eq!(on, conn, "a send on another connection");
                written.extend_from_slice(bytes.as_slice());
                any = true;
            }
        }
        if !any {
            return written;
        }
        client.complete(Completion::Sent { conn });
    }
    panic!("the client kept sending on {conn:?}");
}

/// Starts `request` as `id` and returns the connection and first flight (the request
/// for plain HTTP or the ClientHello for HTTPS).
fn open(client: &mut Client<'static>, id: u64, request: Request<'static>) -> (ConnId, Vec<u8>) using alloc: Alloc<'_> {
    must_ok(client.request(RequestId(id), request), "submit request");
    let Some(Io::Connect { conn, .. }) = client.next_io() else { panic!("no connect asked") };
    client.complete(Completion::Connected { conn });
    let written = sent(client, conn);
    (conn, written)
}

fn received(client: &mut Client<'static>, conn: ConnId, bytes: &[u8]) {
    client.received(conn, bytes);
}

/// `events` as status, body and whether they ended in `Done`, for a request that did not fail.
fn answer(events: &[Event<'static>]) -> (u16, Vec<u8>, bool) using alloc: Alloc<'_> {
    let mut status = 0;
    let mut body = Vec::new();
    let mut done = false;
    for event in events {
        match event {
            Event::Head { status: it, .. } => status = *it,
            Event::Body { bytes, .. } => body.extend_from_slice(bytes),
            Event::Done { .. } => done = true,
            Event::Failed { error, .. } => panic!("failed: {error:?}"),
        }
    }
    (status, body, done)
}

/// `events` answered `status` with `body`, whole.
fn assert_answer(events: &[Event<'static>], status: u16, body: &[u8]) using alloc: Alloc<'_> {
    let (got_status, got_body, done) = answer(events);
    assert_eq!(got_status, status, "{events:?}");
    assert_eq!(got_body.as_slice(), body, "{events:?}");
    assert!(done, "{events:?}");
}

fn failed<'e>(events: &'e [Event<'static>]) -> &'e Error<'static> {
    match events.last() {
        Some(Event::Failed { error, .. }) => error,
        other @ (Some(Event::Head { .. } | Event::Body { .. } | Event::Done { .. }) | None) => {
            panic!("not a failure: {other:?}")
        }
    }
}

fn any_connect(asked: &[Io<'static>]) -> bool {
    asked.iter().any(|it| matches!(it, Io::Connect { .. }))
}

/// A chunked body, with an extension and a trailer, reads whole however its bytes are cut on
/// the way; one whose chunk size is not hex fails naming the step and the host.
#[test]
fn a_chunked_body_is_read_whole_however_it_is_cut() {
    with alloc = shared().local() {
        let answer_bytes = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n\
            4;ext=1\r\nWiki\r\n6\r\npedia \r\nE\r\nin \r\n\r\nchunks.\r\n0\r\nX-Checksum: x\r\n\r\n";
        for cut in 1..=answer_bytes.len() {
            let mut client = client();
            let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
            for piece in answer_bytes.chunks(cut) {
                received(&mut client, conn, piece);
            }
            let got = events(&mut client);
            let (status, body, done) = answer(&got);
            assert_eq!((status, body.as_slice(), done), (200, &b"Wikipedia in \r\n\r\nchunks."[..], true), "cut every {cut} bytes");
        }

        let mut client = client();
        let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
        received(&mut client, conn, b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\nab\r\n");
        let got = events(&mut client);
        let error = failed(&got);
        let Kind::Io { step: Step::Body, host, port: 80, why } = &error.kind else { panic!("{error:?}") };
        assert_eq!(host, "example.test");
        assert!(matches!(why, IoWhy::Answer(blaze_h1::Error { why: blaze_h1::Why::ChunkSize, .. })));
        assert!(said(why).contains("chunk-size line"), "{why}");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }));
    }
}

/// A kept-alive connection takes the next request to its origin with no new connect, a
/// request to another origin gets one of its own, and an idle connection closes when it has
/// been idle for `IDLE_FOR`, not before.
#[test]
fn a_kept_alive_connection_is_reused_until_it_idles_out() {
    with alloc = shared().local() {
        let mut client = client();
        let (conn, written) = open(&mut client, 1, get("http://example.test/a?x=1"));
        assert_eq!(
            text(&written),
            "GET /a?x=1 HTTP/1.1\r\nHost: example.test\r\nuser-agent: blaze-test\r\naccept-encoding: gzip\r\n\r\n"
        );
        received(&mut client, conn, b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
        let got = events(&mut client);
        assert_answer(&got, 200, b"ok");
        while client.next_io().is_some() {}

        let at = Duration::from_secs(1);
        client.advance_clock(at);
        must_ok(client.request(RequestId(2), get("http://example.test/b")), "submit request");
        let asked = ios(&mut client);
        assert!(!any_connect(&asked), "{asked:?}");
        let Some(Io::Send { conn: on, bytes }) = asked.first() else { panic!("{asked:?}") };
        assert_eq!(*on, conn);
        assert!(bytes.as_slice().starts_with(b"GET /b HTTP/1.1\r\n"));
        client.complete(Completion::Sent { conn });
        received(&mut client, conn, b"HTTP/1.1 204 No Content\r\n\r\n");
        let got = events(&mut client);
        assert_answer(&got, 204, b"");

        must_ok(client.request(RequestId(3), get("http://other.test:8080/")), "submit request");
        let asked = ios(&mut client);
        assert!(
            asked.iter().any(|it| matches!(it, Io::Connect { host, port: 8080, .. } if host == "other.test")),
            "{asked:?}"
        );
        client.cancel(RequestId(3));
        while client.next_io().is_some() {}

        assert_eq!(client.next_deadline(), Some(at + IDLE_FOR));
        client.advance_clock(at + IDLE_FOR - Duration::from_millis(1));
        let asked = ios(&mut client);
        assert!(!asked.contains(&Io::Close { conn }));
        client.advance_clock(at + IDLE_FOR);
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }));
        assert_eq!(client.next_deadline(), None);
    }
}

#[test]
fn surplus_bytes_close_and_an_unfinished_chunk_never_reenters_the_pool() {
    with alloc = shared().local() {
        for response in [
            &b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nxextra"[..],
            &b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\n\r"[..],
            &b"HTTP/1.1 200 OK\r\nConnection: keep-alive, CLOSE\r\nContent-Length: 1\r\n\r\nx"[..],
        ] {
            let mut client = client();
            let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
            received(&mut client, conn, response);
            let asked = ios(&mut client);
            if response.ends_with(b"\r") {
                assert!(!asked.contains(&Io::Close { conn }));
                received(&mut client, conn, b"");
                let got = events(&mut client);
                assert!(matches!(failed(&got).kind, Kind::Io { step: Step::Body, .. }));
                let asked = ios(&mut client);
                assert!(asked.contains(&Io::Close { conn }));
            } else {
                assert!(asked.contains(&Io::Close { conn }));
            }
            must_ok(client.request(RequestId(2), get("http://example.test/b")), "submit request");
            let asked = ios(&mut client);
            assert!(any_connect(&asked));
        }
    }
}

#[test]
fn a_response_before_send_completion_cannot_release_the_socket_for_reuse() {
    with alloc = shared().local() {
        let mut client = client();
        let mut post = Request { method: Method::Post, ..get("http://example.test/a") };
        post.body.extend_from_slice(b"still sending");
        must_ok(client.request(RequestId(1), post), "submit request");
        let Some(Io::Connect { conn, .. }) = client.next_io() else { panic!("no connect asked") };
        client.complete(Completion::Connected { conn });
        let asked = ios(&mut client);
        assert!(asked.iter().any(|it| matches!(it, Io::Send { conn: on, .. } if *on == conn)));
        assert!(asked.contains(&Io::Recv { conn }));
        received(&mut client, conn, b"HTTP/1.1 413 Content Too Large\r\nContent-Length: 0\r\n\r\n");
        let got = events(&mut client);
        assert_answer(&got, 413, b"");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }));
        client.complete(Completion::Sent { conn });
        must_ok(client.request(RequestId(2), get("http://example.test/b")), "submit request");
        let asked = ios(&mut client);
        assert!(any_connect(&asked));
    }
}

#[test]
fn zero_idle_time_closes_on_completion() {
    with alloc = shared().local() {
        let mut client = Client::new(Config { idle_for: Duration::ZERO, ..config(no_roots()) });
        let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
        received(&mut client, conn, b"HTTP/1.1 204 No Content\r\n\r\n");
        let got = events(&mut client);
        assert_answer(&got, 204, b"");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }));
        assert_eq!(client.next_deadline(), None);
    }
}

/// A client with one request answered on `first`, kept, and `request` sent on it (taken from
/// the pool), its bytes as written.
fn on_a_pooled_connection(request: Request<'static>) -> (Client<'static>, ConnId, Vec<u8>) using alloc: Alloc<'_> {
    let mut client = client();
    let (first, _flight) = open(&mut client, 1, get("http://example.test/a"));
    received(&mut client, first, b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
    while client.next_event().is_some() {}
    must_ok(client.request(RequestId(2), request), "submit request");
    let written = sent(&mut client, first);
    (client, first, written)
}

/// A pooled connection the server closed as it was taken (no byte of the answer came) gets
/// the request asked once more, on a new connection, and counted; `Connection: close` keeps a
/// connection out of the pool.
#[test]
fn a_request_its_pooled_connection_closed_under_is_asked_again() {
    with alloc = shared().local() {
        let (mut client, first, written) = on_a_pooled_connection(get("http://example.test/b"));
        assert!(written.starts_with(b"GET /b HTTP/1.1\r\n"));
        assert_eq!(client.retries().idempotent, 0);
        received(&mut client, first, b"");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn: first }), "{asked:?}");
        let Some(Io::Connect { conn: second, .. }) = asked.iter().find(|it| matches!(it, Io::Connect { .. })).cloned() else {
            panic!("{asked:?}")
        };
        assert_eq!(client.retries().idempotent, 1);
        client.complete(Completion::Connected { conn: second });
        let written = sent(&mut client, second);
        assert!(written.starts_with(b"GET /b HTTP/1.1\r\n"));
        received(&mut client, second, b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 1\r\n\r\nk");
        let got = events(&mut client);
        assert_answer(&got, 200, b"k");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn: second }));
        assert_eq!(client.retries().idempotent, 1);
    }
}

/// The one retry is once: a GET whose new connection closes too, before any answer, fails
/// there, counted once.
#[test]
fn a_get_is_retried_once_and_counted() {
    with alloc = shared().local() {
        let (mut client, first, _flight) = on_a_pooled_connection(get("http://example.test/b"));
        received(&mut client, first, b"");
        let asked = ios(&mut client);
        let Some(Io::Connect { conn: second, .. }) = asked.iter().find(|it| matches!(it, Io::Connect { .. })).cloned() else {
            panic!("{asked:?}")
        };
        assert_eq!(client.retries().idempotent, 1);
        client.complete(Completion::Connected { conn: second });
        let _written = sent(&mut client, second);
        received(&mut client, second, b"");
        let got = events(&mut client);
        let error = failed(&got);
        assert!(
            matches!(&error.kind, Kind::Io { step: Step::Head, why: IoWhy::ClosedBeforeAnswer, .. }),
            "{error:?}"
        );
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn: second }) && !any_connect(&asked), "{asked:?}");
        assert_eq!(client.retries().idempotent, 1);
    }
}

/// A POST is never sent twice: its pooled connection closing under it before any answer fails
/// it, with no new connection, and nothing is counted.
#[test]
fn a_post_its_pooled_connection_closed_under_is_not_asked_again() {
    with alloc = shared().local() {
        let mut post = Request { method: Method::Post, ..get("http://example.test/b") };
        post.body.extend_from_slice(b"x");
        let (mut client, first, written) = on_a_pooled_connection(post);
        assert!(written.starts_with(b"POST /b HTTP/1.1\r\n"), "{}", text(&written));
        received(&mut client, first, b"");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn: first }) && !any_connect(&asked), "{asked:?}");
        let got = events(&mut client);
        let error = failed(&got);
        assert!(
            matches!(&error.kind, Kind::Io { step: Step::Head, why: IoWhy::ClosedBeforeAnswer, .. }),
            "{error:?}"
        );
        assert!(error.kind.transient(), "a closed connection is worth asking again, by the asker");
        assert_eq!(client.retries().idempotent, 0);
    }
}

/// A redirect is followed to its new origin, the address that answered is told with the head,
/// and the redirect's connection reads its body to the end and is kept for its origin.
#[test]
fn a_redirect_is_followed_and_its_connection_kept() {
    with alloc = shared().local() {
        let mut client = client();
        let (one, _flight) = open(&mut client, 1, get("http://one.test/a"));
        received(&mut client, one, b"HTTP/1.1 302 Found\r\nLocation: http://two.test/b?sig=1\r\nContent-Length: 5\r\n\r\nmoved");
        let got = events(&mut client);
        assert!(got.is_empty());
        let asked = ios(&mut client);
        let Some(Io::Connect { conn: two, host, port: 80 }) = asked.iter().find(|it| matches!(it, Io::Connect { .. })).cloned() else {
            panic!("{asked:?}")
        };
        assert_eq!(host, "two.test");
        client.complete(Completion::Connected { conn: two });
        let written = sent(&mut client, two);
        assert!(written.starts_with(b"GET /b?sig=1 HTTP/1.1\r\nHost: two.test\r\n"));
        received(&mut client, two, b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\ndone");
        let got = events(&mut client);
        let Some(Event::Head { url, .. }) = got.first() else { panic!("{got:?}") };
        assert_eq!(url, "http://two.test/b?sig=1");
        assert_answer(&got, 200, b"done");

        must_ok(client.request(RequestId(2), get("http://one.test/c")), "submit request");
        let asked = ios(&mut client);
        assert!(asked.iter().any(|it| matches!(it, Io::Send { conn, .. } if *conn == one)), "{asked:?}");
        assert!(!any_connect(&asked), "{asked:?}");
    }
}

#[test]
fn conflicting_locations_fail_without_following_either_target() {
    with alloc = shared().local() {
        let mut client = client();
        let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
        received(&mut client, conn, b"HTTP/1.1 302 Found\r\nLocation: /b\r\nlOcAtIoN: /c\r\nContent-Length: 0\r\n\r\n");
        let got = events(&mut client);
        assert!(matches!(
            &failed(&got).kind,
            Kind::Io { step: Step::Head, why: IoWhy::Answer(blaze_h1::Error { why: blaze_h1::Why::Location, .. }), .. }
        ));
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }));
        assert!(!asked.iter().any(|it| matches!(it, Io::Connect { .. } | Io::Send { .. })));
    }
}

#[test]
fn post_redirects_rewrite_only_for_301_302_and_303() {
    with alloc = shared().local() {
        for status in [301, 302, 303, 307, 308] {
            let mut client = client();
            let mut post = Request { method: Method::Post, ..get("http://example.test/a") };
            post.body.extend_from_slice(b"payload");
            post.headers.push((s("ConTent-TyPe"), s("text/plain")));
            post.headers.push((s("Content-ENCODING"), s("identity")));
            post.headers.push((s("aUtHoRiZaTiOn"), s("Bearer retained")));
            let (conn, _flight) = open(&mut client, 1, post);
            let response = blaze_own::text::format(
                shared(),
                core::format_args!(
                    "HTTP/1.1 {status} Redirect\r\nLocation: http://example.test:80/b\r\nContent-Length: 0\r\n\r\n",
                ),
            );
            received(&mut client, conn, response.as_bytes());
            let sent = sent(&mut client, conn);
            let wire = text(&sent);
            assert!(wire.contains("Bearer retained"));
            if matches!(status, 307 | 308) {
                assert!(wire.starts_with("POST /b HTTP/1.1\r\n"));
                assert!(wire.ends_with("\r\n\r\npayload"));
                assert!(wire.contains("text/plain") && wire.contains("identity"));
            } else {
                assert!(wire.starts_with("GET /b HTTP/1.1\r\n"));
                assert!(wire.ends_with("\r\n\r\n"));
                for name in wire.lines().filter_map(|line| line.split_once(':').map(|(name, _)| name)) {
                    assert!(!["content-type", "content-encoding", "content-length", "transfer-encoding"]
                        .iter().any(|field| name.eq_ignore_ascii_case(field)));
                }
            }
        }
    }
}

#[test]
fn self_redirects_and_cycles_stop_at_the_hard_limit() {
    with alloc = shared().local() {
        for cycle in [false, true] {
            let mut client = Client::new(Config { redirects: usize::MAX, ..config(no_roots()) });
            let (conn, _flight) = open(&mut client, 1, get("http://one.test/a"));
            for hop in 0..=crate::REDIRECTS {
                let path = if cycle && hop % 2 == 0 { "/b" } else { "/a" };
                let response = blaze_own::text::format(
                    shared(),
                    core::format_args!(
                        "HTTP/1.1 302 Found\r\nLocation: {path}\r\nContent-Length: 0\r\n\r\n",
                    ),
                );
                received(&mut client, conn, response.as_bytes());
                let written = sent(&mut client, conn);
                assert_eq!(written.is_empty(), hop == crate::REDIRECTS);
            }
            let got = events(&mut client);
            assert_eq!(failed(&got).kind, Kind::Redirects { most: crate::REDIRECTS });
        }
    }
}

#[test]
fn debug_omits_credentials_urls_and_wire_bytes() {
    let mut request = get("http://private:secret@example.test/");
    assert!(!blaze_own::text::format(shared(), core::format_args!("{request:?}")).contains("secret"));
    request.headers.push((s("AuThoRization"), s("Bearer secret")));
    assert!(!blaze_own::text::format(shared(), core::format_args!("{request:?}")).contains("secret"));
    let mut bytes = crate::Scratch::new(shared());
    must_ok(bytes.try_extend_from_iter(b"secret".iter().copied()), "append secret");
    let send = Io::Send { conn: ConnId(1), bytes };
    assert!(!blaze_own::text::format(shared(), core::format_args!("{send:?}")).contains("115, 101"));
    let error = Error { url: s("https://example.test/?secret"), kind: Kind::Downgraded {
        to: s("http://example.test/?secret"),
    }};
    assert!(!blaze_own::text::format(shared(), core::format_args!("{error:?} {error} {:?}", error.kind)).contains("secret"));
    let head = Event::Head { request: RequestId(1), status: 200, url: request.url, headers: request.headers };
    assert!(!blaze_own::text::format(shared(), core::format_args!("{head:?}")).contains("secret"));
    let Event::Head { status, url, headers, .. } = head else { panic!("missing head") };
    let fetched = crate::driver::Fetched::Answered { status, url, headers, body: request.body };
    assert!(!blaze_own::text::format(shared(), core::format_args!("{fetched:?}")).contains("secret"));
}

#[test]
fn a_port_change_strips_credentials_and_see_other_drops_the_post_body() {
    with alloc = shared().local() {
        let mut client = client();
        let mut post = Request { method: Method::Post, ..get("http://example.test/a") };
        post.body.extend_from_slice(b"private-data");
        for name in ["AuThOrIzAtIoN", "Cookie", "PROXY-Authorization", "Content-Type",
                     "Content-Digest", "Digest", "Content-MD5", "Repr-Digest"] {
            post.headers.push((s(name), s("private-value")));
        }
        post.headers.push((s("x-test"), s("keep")));
        let (one, first) = open(&mut client, 1, post);
        assert!(first.ends_with(b"private-data"));
        received(&mut client, one, b"HTTP/1.1 303 See Other\r\nLocation: http://example.test:8080/b\r\nContent-Length: 0\r\n\r\n");
        let asked = ios(&mut client);
        let Some(Io::Connect { conn, port: 8080, .. }) = asked.iter().find(|it| matches!(it, Io::Connect { .. })).cloned() else {
            panic!("{asked:?}")
        };
        client.complete(Completion::Connected { conn });
        let second = sent(&mut client, conn);
        assert!(second.starts_with(b"GET /b HTTP/1.1\r\nHost: example.test:8080\r\n"));
        assert!(second.ends_with(b"\r\n\r\n"));
        assert!(text(&second).contains("x-test: keep\r\n"));
        assert!(!text(&second).contains("private-"));
        assert!(!text(&second).contains("Content-Length:"));
    }
}

#[test]
fn bodyless_answers_do_not_decode_or_bound_the_selected_representation() {
    with alloc = shared().local() {
        for (method, status, length) in [(Method::Head, 200, 900), (Method::Get, 304, 900), (Method::Get, 205, 0)] {
            let mut client = client();
            let request = Request { method, most: 0, ..get("http://example.test/a") };
            let (conn, _flight) = open(&mut client, 1, request);
            let head = blaze_own::text::format(
                shared(),
                core::format_args!(
                    "HTTP/1.1 {status} OK\r\nContent-Encoding: gzip\r\nContent-Length: {length}\r\n\r\n",
                ),
            );
            received(&mut client, conn, head.as_bytes());
            let got = events(&mut client);
            assert_answer(&got, status, b"");
        }
    }
}

#[test]
fn repeated_content_encodings_are_not_decoded_as_one_gzip_layer() {
    with alloc = shared().local() {
        let mut client = client();
        let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
        received(&mut client, conn, b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\ncontent-encoding: br\r\nContent-Length: 3\r\n\r\nraw");
        let got = events(&mut client);
        assert_answer(&got, 200, b"raw");
    }
}

/// More redirects than the client follows fail the request, naming how many.
#[test]
fn a_request_past_its_redirects_fails() {
    with alloc = shared().local() {
        let mut client = Client::new(Config { redirects: 1, ..config(no_roots()) });
        let (one, _flight) = open(&mut client, 1, get("http://one.test/a"));
        received(&mut client, one, b"HTTP/1.1 301 Moved\r\nLocation: /b\r\nContent-Length: 0\r\n\r\n");
        let _written = sent(&mut client, one);
        received(&mut client, one, b"HTTP/1.1 301 Moved\r\nLocation: /c\r\nContent-Length: 0\r\n\r\n");
        let got = events(&mut client);
        assert_eq!(*failed(&got), Error { url: s("http://one.test/b"), kind: Kind::Redirects { most: 1 } });
    }
}

/// Once a request reaches HTTPS even an initially plain request cannot downgrade.
#[test]
fn an_https_redirect_to_plain_http_is_always_refused() {
    let from = must_ok(blaze_url::Url::parse("https://github.com/o/r/releases/download/v1/a.tar.gz"), "release URL");
    let to = |location: &str, https_only: bool| {
        redirect_to(&from, location, https_only, shared()).map(|(url, joined)| {
            assert_eq!(url.as_str(), joined.as_str());
            joined
        })
    };
    // A relative path is not followed; a user part is refused like any address naming one.
    assert!(matches!(to("b", true), Err(Kind::Url(_))));
    assert!(matches!(to("https://u:p@objects.example/a", true), Err(Kind::Url(_))));
    assert_eq!(to("//objects.example/a", true), Ok(s("https://objects.example/a")));
    assert_eq!(to("https://objects.example/a?sig=1", true), Ok(s("https://objects.example/a?sig=1")));
    assert_eq!(to("/b", true), Ok(s("https://github.com/b")));
    for location in ["http://objects.example/a", "HTTP://objects.example/a"] {
        assert_eq!(
            to(location, true),
            Err(Kind::Downgraded { to: s("http://objects.example/a") }),
            "{location}"
        );
    }
    assert_eq!(to("http://objects.example/a", false),
        Err(Kind::Downgraded { to: s("http://objects.example/a") }));
}

/// No answer within the timeout fails the request at its deadline, naming the host; a body
/// that stops coming fails as stalled; both close their connections.
#[test]
fn a_request_with_no_answer_fails_at_its_deadline() {
    with alloc = shared().local() {
        let mut client = client();
        let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
        assert_eq!(client.next_deadline(), Some(TIMEOUT));
        client.advance_clock(TIMEOUT - Duration::from_millis(1));
        let got = events(&mut client);
        assert!(got.is_empty());
        client.advance_clock(TIMEOUT);
        let got = events(&mut client);
        let kind = Kind::NoAnswer { after: TIMEOUT, host: s("example.test"), port: 80 };
        assert_eq!(*failed(&got), Error { url: s("http://example.test/a"), kind });
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }));

        let (conn, _flight) = open(&mut client, 2, get("http://example.test/b"));
        received(&mut client, conn, b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nabc");
        let at = TIMEOUT + Duration::from_secs(5);
        client.advance_clock(at);
        received(&mut client, conn, b"de");
        client.advance_clock(at + TIMEOUT);
        let got = events(&mut client);
        assert!(matches!(&failed(&got).kind, Kind::Stalled { after, .. } if *after == TIMEOUT), "{got:?}");
        let mut bodies = Vec::new();
        for event in got.iter() {
            if let Event::Body { bytes, .. } = event {
                bodies.extend_from_slice(bytes);
            }
        }
        assert_eq!(bodies.as_slice(), b"abcde");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }));
    }
}

/// An answer that is not HTTP fails its request with an error naming the step and the host,
/// and is not asked again (bytes of it came).
#[test]
fn a_malformed_answer_fails_naming_the_host_and_step() {
    with alloc = shared().local() {
        let mut client = client();
        let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
        received(&mut client, conn, b"HTTP/1.1 2x0 OK\r\n\r\n");
        let got = events(&mut client);
        let error = failed(&got);
        assert!(matches!(&error.kind, Kind::Io { step: Step::Head, .. }), "{error:?}");
        let said = said(error);
        assert!(
            said.starts_with("reading the answer's head from example.test:80: blaze_h1:") && said.contains("status line"),
            "{said}"
        );
        assert!(!said.contains("/a"), "the message names no path: {said}");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }) && !any_connect(&asked), "{asked:?}");
    }
}

/// A gzip body is decoded when gzip was asked for, held to the bound once decoded, and comes
/// as sent when it was not asked for; a `Content-Length` past the bound is refused before any
/// of the body is read.
#[test]
fn gzip_is_decoded_where_asked_and_bodies_are_held_to_their_bound() {
    with alloc = shared().local() {
        let mut plain = Vec::new();
        for _ in 0..100 {
            plain.extend_from_slice(b"hello ");
        }
        // The deflate encoder requires an allocator-backed output vector.
        let mut zipped = blaze_own::Vec::new_in(shared());
        must_ok(blaze_deflate::gzip(&plain, blaze_deflate::Level::Default, shared(), &mut zipped), "gzip payload");
        let head = blaze_own::text::format(
            shared(),
            core::format_args!(
                "HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: {}\r\n\r\n",
                zipped.len(),
            ),
        );
        let mut answered = Vec::new();
        answered.extend_from_slice(head.as_bytes());
        answered.extend_from_slice(&zipped);

        let mut client = client();
        let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
        for piece in answered.chunks(7) {
            received(&mut client, conn, piece);
        }
        let got = events(&mut client);
        assert_answer(&got, 200, &plain);

        let raw = Request { gzip: false, ..get("http://example.test/a") };
        must_ok(client.request(RequestId(2), raw), "submit request");
        let written = sent(&mut client, conn);
        assert!(!text(&written).contains("accept-encoding"));
        received(&mut client, conn, &answered);
        let got = events(&mut client);
        assert_answer(&got, 200, &zipped);

        let bounded = Request { most: 100, ..get("http://example.test/a") };
        must_ok(client.request(RequestId(3), bounded), "submit request");
        let _written = sent(&mut client, conn);
        received(&mut client, conn, &answered);
        let got = events(&mut client);
        assert_eq!(failed(&got).kind, Kind::TooBig { most: 100, said: None, decoded: true });

        let mut client = self::client();
        let (conn, _flight) = open(&mut client, 1, Request { most: 3, ..get("http://example.test/a") });
        received(&mut client, conn, b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\n");
        let got = events(&mut client);
        assert_eq!(failed(&got).kind, Kind::TooBig { most: 3, said: Some(4), decoded: false });
    }
}

#[test]
fn gzip_requires_an_exact_and_valid_trailer_before_reuse() {
    with alloc = shared().local() {
        // The deflate encoder requires an allocator-backed output vector.
        let mut zipped = blaze_own::Vec::new_in(shared());
        must_ok(blaze_deflate::gzip(b"payload", blaze_deflate::Level::Default, shared(), &mut zipped), "gzip payload");
        let end = zipped.len();
        let mut bad_crc = Vec::from_slice(&zipped);
        bad_crc[end - 8] ^= 1;
        let mut bad_size = Vec::from_slice(&zipped);
        bad_size[end - 4] ^= 1;
        let mut extra = Vec::from_slice(&zipped);
        extra.push(0);
        for body in [bad_crc.as_slice(), bad_size.as_slice(), &zipped[..end - 1], extra.as_slice()] {
            let mut client = client();
            let (conn, _flight) = open(&mut client, 1, get("http://example.test/a"));
            let head = blaze_own::text::format(
                shared(),
                core::format_args!(
                    "HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: {}\r\n\r\n",
                    body.len(),
                ),
            );
            received(&mut client, conn, head.as_bytes());
            for piece in body.chunks(1) {
                received(&mut client, conn, piece);
            }
            let got = events(&mut client);
            assert!(matches!(&failed(&got).kind, Kind::Gzip(_)), "{got:?}");
            let asked = ios(&mut client);
            assert!(asked.contains(&Io::Close { conn }));
        }
    }
}

/// A body read ahead of its asker stops being asked for at `WINDOW` bytes, and its stall's
/// clock stops with it, until the asker takes some.
#[test]
fn a_slow_asker_holds_the_transfer_back() {
    with alloc = shared().local() {
        let mut client = client();
        let (conn, _flight) = open(&mut client, 1, get("http://example.test/big"));
        let mut piece = Vec::new();
        piece.resize(crate::WINDOW, b'x');
        let head = blaze_own::text::format(
            shared(),
            core::format_args!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n",
                2 * crate::WINDOW,
            ),
        );
        received(&mut client, conn, head.as_bytes());
        while client.next_io().is_some() {}
        received(&mut client, conn, &piece);
        let asked = ios(&mut client);
        assert!(!asked.contains(&Io::Recv { conn }), "asked for more past the window");
        assert_eq!(client.next_deadline(), None);
        client.advance_clock(TIMEOUT * 10);
        let got = events(&mut client);
        assert!(!got.iter().any(|it| matches!(it, Event::Failed { .. })));
        client.consumed(RequestId(1), crate::WINDOW);
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Recv { conn }));
        assert_eq!(client.next_deadline(), Some(TIMEOUT * 11));
        received(&mut client, conn, &piece);
        let got = events(&mut client);
        assert!(matches!(got.last(), Some(Event::Done { .. })), "{got:?}");
    }
}

/// The answer's events, and what the server read, for `url` asked of an in-memory TLS server
/// holding a self-signed certificate for `localhost` that the client trusts as its one root.
fn tls_exchange(url: &str) -> (Vec<Event<'static>>, Vec<u8>) using alloc: Alloc<'_> {
    tls_exchange_trusting(url, true)
}

/// A self-signed P-256 certificate for `localhost` and its PKCS#8 private key DER.
fn throwaway_root() -> (std::vec::Vec<u8>, std::vec::Vec<u8>) {
    let cert = crate::test_cert::self_signed_localhost_now();
    (cert.key_der, cert.cert_der)
}

/// [`tls_exchange`], the client's one root given as DER ([`crate::roots::with_der`]): the
/// server's own when `trusted`, else another throwaway root.
fn tls_exchange_trusting(url: &str, trusted: bool) -> (Vec<Event<'static>>, Vec<u8>) using alloc: Alloc<'_> {
    tls_response(url, trusted, true, None)
}

/// `close` selects a close-delimited answer with a TLS close_notify or a raw EOF.
fn tls_response(
    url: &str,
    trusted: bool,
    negotiate: bool,
    close: Option<bool>,
) -> (Vec<Event<'static>>, Vec<u8>) using alloc: Alloc<'_> {
    let (key, der) = throwaway_root();
    let other = throwaway_root().1;
    let root: &[u8] = if trusted { &der } else { &other };
    let tls = must_ok(crate::roots::with_der([root].into_iter()), "DER root");
    let mut client = Client::new(config(tls));
    let mut server_cfg = must_ok(blaze_tls::TlsServerConfig::new(&der, &key), "server config");
    if negotiate {
        assert!(server_cfg.alpn.push(b"http/1.1"));
    }
    let mut server =
        blaze_tls::TlsServerConnection::new(&server_cfg, blaze_tls::ServerEntropy::from_seed([0x6b; 64]));

    must_ok(client.request(RequestId(1), get(url)), "submit request");
    let Some(Io::Connect { conn, port: 443, .. }) = client.next_io() else { panic!("no connect to port 443") };
    client.complete(Completion::Connected { conn });
    let mut asked: Vec<u8> = Vec::new();
    let mut answered = false;
    let mut got: Vec<Event<'static>> = Vec::new();
    for _ in 0..64 {
        let batch = ios(&mut client);
        for io in batch.iter() {
            match io {
                Io::Send { bytes, .. } => {
                    let mut rest = bytes.as_slice();
                    while !rest.is_empty() {
                        let taken = must_ok(server.read_tls(rest), "read TLS records");
                        rest = &rest[taken..];
                        must_ok(server.process_new_packets(), "process TLS records");
                    }
                    client.complete(Completion::Sent { conn });
                }
                Io::Recv { .. } | Io::Close { .. } => {}
                Io::Connect { .. } | Io::Resolve { .. } => panic!("a second connect"),
            }
        }
        let mut plain = [0u8; 4096];
        let n = server.read_plaintext(&mut plain);
        if n > 0 {
            asked.extend_from_slice(&plain[..n]);
        }
        if !answered && asked.windows(4).any(|it| it == b"\r\n\r\n") {
            let resp: &[u8] = if close.is_some() {
                b"HTTP/1.1 200 OK\r\nConnection: close\r\n\r\nsecret"
            } else {
                b"HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nsecret"
            };
            let w = must_ok(server.write_plaintext(resp), "write response");
            assert_eq!(w, resp.len());
            if close == Some(true) {
                must_ok(server.send_close_notify(), "close TLS");
            }
            answered = true;
        }
        let mut out = std::vec::Vec::new();
        while server.wants_write() {
            let pending = server.pending_write_bytes();
            out.extend_from_slice(pending);
            let n = pending.len();
            server.consume_write_bytes(n);
        }
        if !out.is_empty() {
            client.received(conn, &out);
            if answered && close == Some(false) {
                client.received(conn, &[]);
            }
        }
        while let Some(event) = client.next_event() {
            got.push(event);
        }
        if got.iter().any(Event::ends) {
            return (got, asked);
        }
    }
    panic!("no end after 64 rounds: {got:?}");
}

#[test]
fn https_accepts_omitted_alpn() {
    with alloc = shared().local() {
        let (got, asked) = tls_response("https://localhost/secret", true, false, None);
        assert!(asked.starts_with(b"GET /secret HTTP/1.1\r\n"));
        assert_answer(&got, 200, b"secret");
    }
}

#[test]
fn h2_only_server_rejects_client_hello_before_http11_request() {
    with alloc = shared().local() {
        let (key, der) = throwaway_root();
        let mut server_cfg = must_ok(blaze_tls::TlsServerConfig::new(&der, &key), "server config");
        assert!(server_cfg.alpn.push(b"h2"));
        let mut server =
            blaze_tls::TlsServerConnection::new(&server_cfg, blaze_tls::ServerEntropy::from_seed([0x6b; 64]));
        let tls = must_ok(crate::roots::with_der([der.as_slice()].into_iter()), "DER root");
        let mut client = Client::new(config(tls));
        let (conn, flight) = open(&mut client, 1, get("https://localhost/secret"));
        // The server stops at the rejected ClientHello. Check for trailing records here.
        let len = usize::from(u16::from_be_bytes([flight[3], flight[4]]));
        assert_eq!(flight.len(), blaze_tls::RECORD_HEADER_LEN + len);
        assert_eq!(must_ok(server.read_tls(&flight), "read client flight"), flight.len());
        assert!(matches!(
            server.process_new_packets(),
            Err(blaze_tls::TlsError::AlertReceived {
                level: 2,
                description: blaze_tls::AlertDescription::NoApplicationProtocol,
            })
        ));
        assert_eq!(server.plaintext_bytes_available(), 0);
        let written = sent(&mut client, conn);
        assert!(written.is_empty());
    }
}

#[test]
fn close_delimited_https_requires_authenticated_eof() {
    with alloc = shared().local() {
        let (got, _asked) = tls_response("https://localhost/secret", true, true, Some(true));
        assert_answer(&got, 200, b"secret");
        let (got, _asked) = tls_response("https://localhost/secret", true, true, Some(false));
        assert!(matches!(&failed(&got).kind, Kind::Io {
            step: Step::Body,
            why: IoWhy::Tls(crate::TlsError::Tls(blaze_tls::TlsError::ConnectionClosed)),
            ..
        }));
    }
}

/// TLS through `blaze-tls`'s sans-IO connection: the handshake against an in-memory `blaze-tls`
/// server, the request sealed and the answer opened; a certificate for another name fails in the
/// TLS step, naming the host.
#[test]
fn tls_is_spoken_through_blaze_tls_sans_io() {
    with alloc = shared().local() {
        let (got, asked) = tls_exchange("https://localhost/secret");
        assert!(asked.starts_with(b"GET /secret HTTP/1.1\r\nHost: localhost\r\n"), "{}", text(&asked));
        assert_answer(&got, 200, b"secret");

        let (got, _asked) = tls_exchange("https://other.test/secret");
        let error = failed(&got);
        let Kind::Io { step: Step::Tls, host, port: 443, why } = &error.kind else { panic!("{error:?}") };
        assert_eq!(host, "other.test");
        let why = said(why);
        assert!(why.contains("certificate"), "{why}");
    }
}

/// Roots given as DER are the only ones trusted: a server whose root is given is spoken to;
/// one whose root is not fails in the TLS step with a certificate error. No root at all is
/// refused before any connection.
#[test]
fn only_the_roots_given_are_trusted() {
    with alloc = shared().local() {
        let (got, _asked) = tls_exchange_trusting("https://localhost/secret", true);
        assert_answer(&got, 200, b"secret");
        let (got, _asked) = tls_exchange_trusting("https://localhost/secret", false);
        let error = failed(&got);
        let Kind::Io { step: Step::Tls, why, .. } = &error.kind else { panic!("{error:?}") };
        let why = said(why);
        assert!(why.contains("certificate"), "{why}");
        assert!(matches!(crate::roots::with_der(core::iter::empty()), Err(crate::roots::TlsSetup::NoRoots)));
        assert!(matches!(
            crate::roots::with_der([&b"not a certificate"[..]].into_iter()),
            Err(crate::roots::TlsSetup::BadRoot { at: 0, .. })
        ));
    }
}

/// A client whose connections go through `proxies`; its TLS has no roots, and no test of it
/// gets past TLS's first message.
fn proxied(proxies: Proxies<'static>) -> Client<'static> {
    Client::new(Config { proxies, ..config(no_roots()) })
}

fn proxy(kind: ProxyKind, host: &str, port: u16, auth: Option<(&str, &str)>) -> Proxy<'static> {
    let auth = auth.map(|(user, password)| Credentials { user: s(user), password: Some(s(password)) });
    Proxy { kind, host: s(host), port, auth }
}

#[test]
fn connect_releases_partial_messages_on_allocation_failure() {
    use blaze_own::{AllocFailure, Erased, testing::{Counting, FailAt}};

    let through = proxy(ProxyKind::Http, "proxy.test", 3128, Some(("user", "password")));
    let counted = Counting::new(shared());
    let clean = Erased::new(FailAt::never(&counted));
    let mut handshake = must_ok(Handshake::new(&through, "example.test", 443, clean.shared()), "proxy handshake");
    assert!(handshake.outgoing().as_slice().ends_with(b"\r\n\r\n"));
    drop(handshake);
    counted.assert_empty();
    for at in 0..clean.inner().seen() {
        let failing = Erased::new(FailAt::at(&counted, at));
        assert!(matches!(
            Handshake::new(&through, "example.test", 443, failing.shared()),
            Err(crate::TunnelWhy::Alloc(AllocFailure::Refused { .. }))
        ), "allocation {at}");
        counted.assert_empty();
    }
}

#[test]
fn refused_event_slot_does_not_start_a_request() {
    use blaze_own::{AllocFailure, Erased, testing::FailAt};

    let grant = Erased::new(FailAt::at(shared(), 0));
    let mut client = Client::new(Config::new(ConfigOpts {
        tls: no_roots(), user_agent: "blaze-test", timeout: TIMEOUT, alloc: grant.shared(),
    }));
    let error = must_err(client.request(RequestId(1), get("http://example.test/")), "request must fail");
    assert!(matches!(error.kind, Kind::Io { why: IoWhy::Alloc(AllocFailure::Refused { .. }), .. }));
    assert!(client.next_io().is_none());
    assert!(client.next_event().is_none());
    must_ok(client.request(RequestId(1), get("http://example.test/")), "submit request");
    assert!(matches!(client.next_io(), Some(Io::Connect { .. })));
}

/// The connect `client` asks first, to `host:port`: its connection, connected.
fn connected(client: &mut Client<'static>, host: &str, port: u16) -> ConnId using alloc: Alloc<'_> {
    let asked = ios(client);
    let Some(Io::Connect { conn, host: to, port: at }) = asked.first().cloned() else {
        panic!("no connect first: {asked:?}")
    };
    assert_eq!((to.as_str(), at), (host, port), "{asked:?}");
    client.complete(Completion::Connected { conn });
    conn
}

#[test]
fn redirects_reselect_the_proxy_by_port_and_strip_caller_credentials() {
    with alloc = shared().local() {
        let proxies = must_ok(from_vars(&[("http_proxy", "http://proxy.test:3128"),
            ("NO_PROXY", "two.test:8080")], false), "proxy settings");
        let mut client = proxied(proxies);
        let mut request = get("http://one.test/a");
        for name in ["pRoXy-AuThOrIzAtIoN", "AUTHORIZATION", "cOokie"] {
            request.headers.push((s(name), s("private-value")));
        }
        must_ok(client.request(RequestId(1), request), "submit request");
        let first = connected(&mut client, "proxy.test", 3128);
        let written = sent(&mut client, first);
        assert_eq!(text(&written).matches("private-value").count(), 3);
        received(&mut client, first, b"HTTP/1.1 307 Redirect\r\nLocation: http://two.test/b\r\nContent-Length: 0\r\n\r\n");
        assert_eq!(client.next_io(), Some(Io::Recv { conn: first }));
        let second = connected(&mut client, "proxy.test", 3128);
        let wire = sent(&mut client, second);
        assert!(wire.starts_with(b"GET http://two.test/b "));
        assert!(!text(&wire).contains("private-value"));
        received(&mut client, second, b"HTTP/1.1 307 Redirect\r\nLocation: http://two.test:8080/c\r\nContent-Length: 0\r\n\r\n");
        assert_eq!(client.next_io(), Some(Io::Recv { conn: second }));
        let direct = connected(&mut client, "two.test", 8080);
        let written = sent(&mut client, direct);
        assert!(written.starts_with(b"GET /c "));
    }
}

/// An `http` origin through an HTTP proxy is asked of the proxy in absolute form, with the
/// proxy's credentials and the origin's `Host`; no tunnel is opened.
#[test]
fn an_http_origin_through_an_http_proxy_is_asked_in_absolute_form() {
    with alloc = shared().local() {
        let through = proxy(ProxyKind::Http, "proxy.test", 3128, Some(("u", "p")));
        let mut client = proxied(Proxies { http: Some(through), ..Proxies::none(shared()) });
        must_ok(client.request(RequestId(1), get("http://example.test/a?x=1#frag")), "submit request");
        let conn = connected(&mut client, "proxy.test", 3128);
        let written = sent(&mut client, conn);
        assert!(
            text(&written).starts_with(
                "GET http://example.test/a?x=1 HTTP/1.1\r\nHost: example.test\r\nproxy-authorization: Basic dTpw\r\n"
            ),
            "{}",
            text(&written)
        );
        received(&mut client, conn, b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
        let got = events(&mut client);
        assert_answer(&got, 200, b"ok");
    }
}

/// An address the client does not ask fails at once, before any IO, by name: a user part
/// (never quoted: it may hold a password), a backslash, a non-ASCII host or path, a scheme
/// other than http and https, and plain http where HTTPS only is asked.
#[test]
fn an_address_the_client_does_not_ask_fails_by_name_before_any_io() {
    with alloc = shared().local() {
        let mut client = client();
        fn refused(client: &mut Client<'static>, request: Request<'static>) -> Error<'static> using alloc: Alloc<'_> {
            must_ok(client.request(RequestId(1), request), "submit request");
            let got = events(client);
            let asked = ios(client);
            assert!(asked.is_empty(), "no IO for a refused address");
            failed(&got).clone()
        }
        let error = refused(&mut client, get("https://user:hunter2@example.test/a"));
        assert!(matches!(error.kind, Kind::Url(_)), "{error:?}");
        let message = said(&error);
        assert!(!message.contains("hunter2") && !error.url.contains("hunter2"), "{message}");
        for url in ["https://example.test\\@evil.test/", "https://bücher.test/", "https://example.test/ä", "ftp://example.test/"] {
            let error = refused(&mut client, get(url));
            assert!(matches!(error.kind, Kind::Url(_)), "{url}: {error:?}");
        }
        let error = refused(&mut client, Request { https_only: true, ..get("http://example.test/a") });
        assert_eq!(error.kind, Kind::NotHttps);
    }
}

#[test]
fn control_bytes_are_refused_before_a_request_or_tunnel_is_written() {
    with alloc = shared().local() {
        let socks = Proxy {
            kind: ProxyKind::Socks4 { remote_dns: true },
            auth: Some(Credentials { user: s("a\0b"), password: None }),
            ..proxy(ProxyKind::Http, "proxy.test", 1080, None)
        };
        assert!(matches!(
            Handshake::new(&socks, "example.test", 443, shared()),
            Err(crate::TunnelWhy::Credentials(crate::ProxyWhy::Socks4Nul))
        ));
        let through = proxy(ProxyKind::Http, "proxy.test", 3128, None);
        for invalid in ["a\rb", "a\nb", "a\0b"] {
            assert!(Handshake::new(&through, invalid, 443, shared()).is_err());
            let mut header = get("http://example.test/");
            header.headers.push((s("x-test"), s(invalid)));
            let url = blaze_own::text::format(shared(), core::format_args!("http://example.test/{invalid}"));
            for request in [header, get(&url)] {
                let mut client = client();
                must_ok(client.request(RequestId(1), request), "submit request");
                assert!(matches!(client.next_event(), Some(Event::Failed { .. })));
                let asked = ios(&mut client);
                assert!(asked.is_empty());
            }
        }
    }
}

#[test]
fn connect_preserves_tunnel_bytes_after_the_final_head() {
    let through = proxy(ProxyKind::Http, "proxy.test", 3128, None);
    let mut tunnel = must_ok(Handshake::new(&through, "example.test", 443, shared()), "proxy handshake");
    let written = tunnel.outgoing();
    assert!(written.as_slice().starts_with(b"CONNECT example.test:443 HTTP/1.1\r\n"));
    assert!(tunnel.outgoing().is_empty());
    let partial = tunnel.received(b"HTTP/1.1 103 Early Hints\r\n\r\nHTTP/1.1 200 OK\r");
    assert!(must_ok(partial, "partial CONNECT response").is_none());
    let complete = tunnel.received(b"\nContent-Length: 999\r\n\r\n\x16\x03\x01");
    let rest = must_some(must_ok(complete, "CONNECT response"), "tunnel bytes");
    assert_eq!(rest.as_slice(), b"\x16\x03\x01");
}

/// An `https` origin through an HTTP proxy tunnels through `CONNECT`, its TLS starting only
/// once the proxy said yes; a proxy that says no fails the request in the proxy's step, naming
/// the proxy and its status.
#[test]
fn an_https_origin_tunnels_through_connect() {
    with alloc = shared().local() {
        let through = proxy(ProxyKind::Http, "proxy.test", 3128, None);
        let mut client = proxied(Proxies { https: Some(through.clone()), ..Proxies::none(shared()) });
        must_ok(client.request(RequestId(1), get("https://example.test/a")), "submit request");
        let conn = connected(&mut client, "proxy.test", 3128);
        let connect = sent(&mut client, conn);
        assert_eq!(
            text(&connect),
            "CONNECT example.test:443 HTTP/1.1\r\nhost: example.test:443\r\n\r\n"
        );
        received(&mut client, conn, b"HTTP/1.1 200 Connection established\r\n\r\n");
        let hello = sent(&mut client, conn);
        assert_eq!(hello.first(), Some(&0x16), "TLS's first record, a handshake: {hello:?}");

        let mut client = proxied(Proxies { https: Some(through), ..Proxies::none(shared()) });
        must_ok(client.request(RequestId(1), get("https://example.test/a")), "submit request");
        let conn = connected(&mut client, "proxy.test", 3128);
        let _written = sent(&mut client, conn);
        received(&mut client, conn, b"HTTP/1.1 407 Proxy Authentication Required\r\nContent-Length: 0\r\n\r\n");
        let got = events(&mut client);
        let error = failed(&got);
        let Kind::Io { step: Step::Proxy, host, port: 443, why } = &error.kind else { panic!("{error:?}") };
        assert_eq!(host, "example.test");
        let why = said(why);
        assert!(why.contains("proxy.test:3128") && why.contains("407"), "{why}");
        let asked = ios(&mut client);
        assert!(asked.contains(&Io::Close { conn }));
    }
}

/// `socks5h://` names the origin to the proxy, after its user and password; `socks5://`
/// resolves it first and names it by its address. The request follows the tunnel as it would
/// go direct.
#[test]
fn socks5_opens_a_tunnel_by_name_or_by_address() {
    with alloc = shared().local() {
        let through = proxy(ProxyKind::Socks5 { remote_dns: true }, "127.0.0.1", 1080, Some(("u", "p")));
        let mut client = proxied(Proxies { http: Some(through), ..Proxies::none(shared()) });
        must_ok(client.request(RequestId(1), get("http://example.test/a")), "submit request");
        let conn = connected(&mut client, "127.0.0.1", 1080);
        let written = sent(&mut client, conn);
        assert_eq!(written.as_slice(), [5u8, 2, 0, 2]);
        received(&mut client, conn, &[5, 2]);
        let written = sent(&mut client, conn);
        assert_eq!(written.as_slice(), [1, 1, b'u', 1, b'p']);
        received(&mut client, conn, &[1, 0]);
        let mut asked = Vec::new();
        asked.extend_from_slice(&[5, 1, 0, 3, 12]);
        asked.extend_from_slice(b"example.test");
        asked.extend_from_slice(&[0, 80]);
        let written = sent(&mut client, conn);
        assert_eq!(written, asked);
        received(&mut client, conn, &[5, 0, 0, 1, 0, 0, 0, 0, 0, 0]);
        let written = sent(&mut client, conn);
        assert!(written.starts_with(b"GET /a HTTP/1.1\r\nHost: example.test\r\n"));
        received(&mut client, conn, b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
        let got = events(&mut client);
        assert_answer(&got, 200, b"ok");

        let through = proxy(ProxyKind::Socks5 { remote_dns: false }, "127.0.0.1", 1080, None);
        let mut client = proxied(Proxies { http: Some(through), ..Proxies::none(shared()) });
        must_ok(client.request(RequestId(1), get("http://example.test/a")), "submit request");
        let asked = ios(&mut client);
        let Some(Io::Resolve { conn, host }) = asked.first().cloned() else { panic!("{asked:?}") };
        assert_eq!(host, "example.test");
        let mut addresses = crate::Scratch::new(shared());
        addresses.push(must_ok("10.0.0.1".parse(), "IP address"));
        client.complete(Completion::Resolved { conn, addresses });
        assert_eq!(connected(&mut client, "127.0.0.1", 1080), conn);
        let written = sent(&mut client, conn);
        assert_eq!(written.as_slice(), [5u8, 1, 0]);
        received(&mut client, conn, &[5, 0]);
        let written = sent(&mut client, conn);
        assert_eq!(written.as_slice(), [5u8, 1, 0, 1, 10, 0, 0, 1, 0, 80]);
    }
}

/// `vars` as the environment, names matched exactly, or ignoring case as on Windows.
fn from_vars(vars: &[(&str, &str)], windows: bool) -> Result<Proxies<'static>, crate::ProxyError> {
    Proxies::from_vars(
        |name: &str, put: &mut dyn FnMut(Option<Var<'_>>)| {
            let found = vars
                .iter()
                .find(|(key, _)| if windows { key.eq_ignore_ascii_case(name) } else { *key == name });
            put(found.map(|(_, value)| Var::Text(value)));
        },
        windows,
        shared(),
    )
}

/// The host of the proxy an origin goes through, if any.
fn via(proxies: &Proxies<'static>, https: bool, host: &str) -> Option<String<A>> {
    proxies.of(https, host).map(|it| it.host.clone())
}

/// The variables are read as curl and cargo read them: cargo's override first (empty turns
/// the others off), then the lower-case name over the upper, the scheme's own over `all_proxy`;
/// under CGI `HTTP_PROXY` is not trusted, nor, on Windows, `http_proxy`.
#[test]
fn proxy_variables_are_read_as_curl_and_cargo_read_them() {
    for windows in [false, true] {
        let off = must_ok(from_vars(
            &[("CARGO_HTTP_PROXY", ""), ("HTTPS_PROXY", "http://inherited.test"), ("ALL_PROXY", "ftp://not-a-proxy.test")],
            windows,
        ), "proxy settings");
        assert_eq!((via(&off, true, "o.test"), via(&off, false, "o.test")), (None, None));
        let cargo = must_ok(from_vars(&[("CARGO_HTTP_PROXY", "cargo.test:8080"), ("https_proxy", "ftp://x.test")], windows), "proxy settings");
        assert_eq!(via(&cargo, true, "o.test").as_deref(), Some("cargo.test"));
        assert_eq!(cargo.https.as_ref().map(|it| (it.kind, it.port)), Some((ProxyKind::Http, 8080)));
    }

    let lower = must_ok(from_vars(&[("https_proxy", "http://lower.test"), ("HTTPS_PROXY", "ftp://upper.test")], false), "proxy settings");
    assert_eq!(via(&lower, true, "o.test").as_deref(), Some("lower.test"));
    let all = must_ok(from_vars(&[("ALL_PROXY", "socks5h://all.test"), ("http_proxy", "own.test")], false), "proxy settings");
    assert_eq!(via(&all, true, "o.test").as_deref(), Some("all.test"));
    assert_eq!(via(&all, false, "o.test").as_deref(), Some("own.test"));

    let upper = [("HTTP_PROXY", "http://upper.test")];
    assert_eq!(via(&must_ok(from_vars(&upper, false), "proxy settings"), false, "o.test").as_deref(), Some("upper.test"));
    let cgi = [("REQUEST_METHOD", "GET"), ("HTTP_PROXY", "http://untrusted.test")];
    assert_eq!(via(&must_ok(from_vars(&cgi, false), "proxy settings"), false, "o.test"), None);
    let cgi = [("REQUEST_METHOD", "GET"), ("Http_Proxy", "http://untrusted.test")];
    assert_eq!(via(&must_ok(from_vars(&cgi, true), "proxy settings"), false, "o.test"), None);
    let cgi = [("REQUEST_METHOD", "GET"), ("http_proxy", "http://trusted.test")];
    assert_eq!(via(&must_ok(from_vars(&cgi, false), "proxy settings"), false, "o.test").as_deref(), Some("trusted.test"));
}

/// `no_proxy` takes names with their subdomains, addresses and ranges; `*` is everything.
#[test]
fn no_proxy_takes_names_addresses_and_ranges() {
    let proxies = must_ok(from_vars(
        &[
            ("https_proxy", "http://proxy.test:3128"),
            ("no_proxy", ".internal.test, localhost 10.0.0.0/8,[::1],*.corp.test,192.0.2.1."),
            ("NO_PROXY", "upper.test"),
        ],
        false,
    ), "proxy settings");
    for direct in ["internal.test", "a.b.internal.test", "LOCALHOST", "10.1.2.3", "::1", "x.corp.test", "192.0.2.1"] {
        assert_eq!(via(&proxies, true, direct), None, "{direct}");
    }
    for proxied in ["xinternal.test", "upper.test", "11.0.0.1", "::2", "example.test"] {
        assert_eq!(via(&proxies, true, proxied).as_deref(), Some("proxy.test"), "{proxied}");
    }
    let all = must_ok(from_vars(&[("https_proxy", "proxy.test"), ("NO_PROXY", "*")], false), "proxy settings");
    assert_eq!(via(&all, true, "example.test"), None);
}

/// A proxy's port is curl's 1080 when it names none, and the one it names otherwise, `:80`
/// too; its user and password are percent-decoded.
#[test]
fn a_proxy_address_is_read_as_curl_reads_it() {
    let read = |value: &str| {
        let proxies = must_ok(from_vars(&[("https_proxy", value)], false), "proxy settings");
        must_some(proxies.https, "HTTPS proxy")
    };
    assert_eq!(read("proxy.test").port, 1080);
    assert_eq!(read("http://proxy.test:80").port, 80);
    let socks = read("SOCKS5H://us%40er:p%3Ass@[::1]:9050");
    assert_eq!((socks.kind, socks.host.as_str(), socks.port), (ProxyKind::Socks5 { remote_dns: true }, "::1", 9050));
    let auth = must_some(socks.auth, "SOCKS credentials");
    assert_eq!((auth.user.as_str(), auth.password.as_deref()), ("us@er", Some("p:ss")));
    assert_eq!(read("socks4a://user@proxy.test").kind, ProxyKind::Socks4 { remote_dns: true });
}

/// A variable that can't be used is an error naming it, never quoting its value.
#[test]
fn a_proxy_that_cannot_be_used_is_refused_naming_its_variable() {
    for value in [
        "ftp://private-user:private-password@proxy.test",
        "https://private-user:private-password@proxy.test",
        "http://private-user:private-password@proxy.test:bad port",
        "socks4://private-user:private-password@proxy.test",
        "socks5h://private-user:private-password@",
    ] {
        let error = must_err(from_vars(&[("HTTPS_PROXY", value)], false), "invalid proxy settings");
        assert_eq!(error.var, "HTTPS_PROXY", "{value}");
        let said = said(&error);
        assert!(said.contains("HTTPS_PROXY"), "{said}");
        assert!(!said.contains("private-user") && !said.contains("private-password"), "{said}");
    }
    let error = must_err(from_vars(&[("no_proxy", "10.0.0.0/33")], false), "invalid proxy settings");
    assert_eq!(error.var, "no_proxy");
}

/// Drives an in-memory TLS 1.3 handshake between our native `blaze-tls` client and server to
/// completion, returning any error raised by either side.
fn drive_tls_handshake(
    client: &mut blaze_tls::TlsClientConnection,
    roots: &crate::roots::RootCertStore,
    server: &mut blaze_tls::TlsServerConnection,
) -> Result<(), std::string::String> {
    let mut c2s = std::vec::Vec::new();
    let mut s2c = std::vec::Vec::new();
    for _ in 0..32 {
        c2s.clear();
        let pending = client.pending_write_bytes();
        if !pending.is_empty() {
            c2s.extend_from_slice(pending);
            let n = pending.len();
            client.consume_write_bytes(n);
        }
        if !c2s.is_empty() {
            let mut slice = &c2s[..];
            while !slice.is_empty() {
                let taken = server.read_tls(slice).map_err(|e| std::format!("server read: {e}"))?;
                slice = &slice[taken..];
                server.process_new_packets().map_err(|e| std::format!("server: {e}"))?;
            }
        }
        s2c.clear();
        while server.wants_write() {
            let pending = server.pending_write_bytes();
            s2c.extend_from_slice(pending);
            let n = pending.len();
            server.consume_write_bytes(n);
        }
        if !s2c.is_empty() {
            let mut slice = &s2c[..];
            while !slice.is_empty() {
                let taken = client.read_tls(slice).map_err(|e| std::format!("client read: {e}"))?;
                slice = &slice[taken..];
                client.process_new_packets(roots).map_err(|e| std::format!("client: {e}"))?;
            }
        }
        if !client.is_handshaking() && !server.is_handshaking() {
            return Ok(());
        }
    }
    panic!("TLS handshake did not complete within 32 rounds");
}

fn new_test_tls_client(
    cfg: &crate::Tls,
    host: &str,
) -> blaze_tls::TlsClientConnection {
    let now_s = must_ok(
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH),
        "wall clock past unix epoch",
    ).as_secs();
    let client = blaze_tls::TlsClientConnection::new(
        &cfg.0.client,
        must_ok(blaze_tls::ServerName::try_from_str(host), "server name"),
        blaze_tls::ClientEntropy::from_seed([0x5a; 64]),
        now_s,
    );
    must_ok(client, "TLS client")
}

/// The default native `blaze-tls` client and server negotiate TLS 1.3 with post-quantum hybrid
/// `X25519MLKEM768` key exchange and a 256-bit cipher suite (`TLS_AES_256_GCM_SHA384` or
/// `TLS_CHACHA20_POLY1305_SHA256`).
#[test]
fn tls_defaults_negotiate_x25519_mlkem768_and_256bit_cipher_suite() {
    let (key, der) = throwaway_root();
    let mut roots = crate::roots::empty_roots();
    must_ok(roots.add_der(&der), "add root");

    let client_cfg = must_ok(crate::roots::with_roots(roots), "client TLS config");
    let mut server_cfg = must_ok(blaze_tls::TlsServerConfig::new(&der, &key), "server config");
    assert!(server_cfg.alpn.push(b"http/1.1"));

    let mut client = new_test_tls_client(&client_cfg, "localhost");
    let mut server = blaze_tls::TlsServerConnection::new(
        &server_cfg,
        blaze_tls::ServerEntropy::from_seed([0x7c; 64]),
    );
    must_ok(drive_tls_handshake(&mut client, &client_cfg.0.roots, &mut server), "TLS handshake");

    assert_eq!(client.negotiated_alpn(), Some(&b"http/1.1"[..]));
    assert_eq!(client.protocol_version(), Some(blaze_tls::ProtocolVersion::Tls13));
    assert_eq!(client.negotiated_group(), Some(blaze_tls::NamedGroup::X25519MlKem768));
    assert_eq!(server.negotiated_group(), Some(blaze_tls::NamedGroup::X25519MlKem768));
    let suite = must_some(client.negotiated_cipher_suite(), "cipher suite");
    assert!(
        matches!(
            suite,
            blaze_tls::CipherSuite::TlsAes256GcmSha384
                | blaze_tls::CipherSuite::TlsChacha20Poly1305Sha256
        ),
        "expected a 256-bit TLS 1.3 cipher suite, got {suite:?}"
    );
}

/// `TlsPolicy::PostQuantumRequired` refuses a classical-only server with zero fallback.
#[test]
fn post_quantum_required_refuses_classical_only_server() {
    let (key, der) = throwaway_root();
    let mut roots = crate::roots::empty_roots();
    must_ok(roots.add_der(&der), "add root");

    let client_cfg =
        must_ok(crate::roots::with_roots_policy(roots, crate::TlsPolicy::PostQuantumRequired), "client TLS config");
    let mut server_cfg = must_ok(blaze_tls::TlsServerConfig::new(&der, &key), "server config");
    assert!(server_cfg.alpn.push(b"http/1.1"));
    server_cfg.policy = crate::TlsPolicy::ClassicalOnly;

    let mut client = new_test_tls_client(&client_cfg, "localhost");
    let mut server = blaze_tls::TlsServerConnection::new(
        &server_cfg,
        blaze_tls::ServerEntropy::from_seed([0x8d; 64]),
    );
    let err = must_err(
        drive_tls_handshake(&mut client, &client_cfg.0.roots, &mut server),
        "PostQuantumRequired client must refuse a classical-only server",
    );
    assert!(
        client.negotiated_group().is_none(),
        "handshake must fail without negotiating a key exchange group (err={err})"
    );
}

/// A default native `blaze-tls` client talking to a default `blaze-tls` server negotiates
/// post-quantum `X25519MLKEM768` and a 256-bit TLS 1.3 cipher suite in 1-RTT.
#[test]
fn blaze_client_and_blaze_server_negotiate_pq_256bit_tls13() {
    let (key, der) = throwaway_root();
    let mut roots = crate::roots::empty_roots();
    must_ok(roots.add_der(&der), "add root");

    let client_cfg = must_ok(crate::roots::with_roots(roots), "client TLS config");
    let mut server_cfg = must_ok(blaze_tls::TlsServerConfig::new(&der, &key), "server config");
    assert!(server_cfg.alpn.push(b"http/1.1"));

    let mut client = new_test_tls_client(&client_cfg, "localhost");
    let mut server = blaze_tls::TlsServerConnection::new(
        &server_cfg,
        blaze_tls::ServerEntropy::from_seed([0x9e; 64]),
    );
    must_ok(drive_tls_handshake(&mut client, &client_cfg.0.roots, &mut server), "TLS handshake");

    assert_eq!(client.protocol_version(), Some(blaze_tls::ProtocolVersion::Tls13));
    assert_eq!(client.negotiated_group(), Some(blaze_tls::NamedGroup::X25519MlKem768));
    let suite = must_some(client.negotiated_cipher_suite(), "cipher suite");
    assert!(
        matches!(
            suite,
            blaze_tls::CipherSuite::TlsAes256GcmSha384
                | blaze_tls::CipherSuite::TlsChacha20Poly1305Sha256
        ),
        "expected a 256-bit TLS 1.3 cipher suite, got {suite:?}"
    );
}
