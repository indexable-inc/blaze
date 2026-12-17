//! The known attacks on an HTTP/2 endpoint, each driven past its cap with raw frames (or a real
//! peer's frames), each ending in its typed error at the cap and not one frame later:
//!
//! - rapid reset (CVE-2023-44487): `peer_resets` per `peer_resets_window`, then ENHANCE_YOUR_CALM;
//! - the CONTINUATION flood (2024): `continuations` per block and `header_block` bytes per block;
//! - the SETTINGS and PING floods (CVE-2019-9515, CVE-2019-9512): `pending_acks` acks owed;
//! - the zero-window stall (CVE-2019-9517's cousin): a stream stalled `stall_timeout` is reset;
//! - the unanswered SETTINGS: `settings_timeout`, then SETTINGS_TIMEOUT;
//! - the header list bomb (HPACK's amplification, CVE-2016-6581's kind): `header_list` decoded
//!   bytes, a stream error, and the HPACK state kept whole for the streams after;
//! - and the refusals: PUSH_PROMISE, ENABLE_PUSH to a client, an oversized frame, malformed
//!   fields going out and coming in.
//!
//! The message and stream tests also check what remains usable after an error.

use core::time::Duration;
use alloc::{vec, vec::Vec};

use crate::Buffer;

use super::{alloc, bytes, cat, hex};
use crate::{
    Connection, ErrorCode, Event, H2Error, HeadFault, HeadWhy, Instant, Limits, Refusal, ResetBy, Rule, StreamId,
    frame::{self, FrameKind, PREFACE, flags},
    head::{Field, Pseudo, RequestHead, ResponseHead},
};

/// The connection error a call ended in, as (code, rule); anything else fails the test.
fn fault_of<T: core::fmt::Debug>(result: Result<T, H2Error>) -> (ErrorCode, Rule) {
    match result {
        Err(H2Error::Connection(fault)) => (fault.code, fault.rule),
        other @ (Ok(_) | Err(H2Error::Closed | H2Error::Refused(_) | H2Error::Alloc(_))) => {
            panic!("wanted a connection error, got {other:?}")
        }
    }
}

/// A frame header alone.
fn raw(len: u32, kind: FrameKind, flags: u8, stream: u32) -> Vec<u8> {
    let mut out = Buffer::new_in(alloc());
    with alloc = out.alloc() { frame::write_header(out.vec_mut(), len, kind, flags, StreamId(stream)).unwrap(); }
    bytes(out.as_slice())
}

/// A server that has read a client preface with empty SETTINGS (it owes one ack).
fn server_ready(limits: Limits) -> Connection<'static> {
    let mut server = Connection::server(limits, Instant::ZERO, alloc()).unwrap();
    server.received(&cat(&[PREFACE, &hex("000000 04 00 00000000")]), Instant::ZERO).unwrap();
    server
}

/// A client that has read a server's empty SETTINGS, with its own first bytes taken.
fn client_ready(limits: Limits) -> Connection<'static> {
    let mut client = Connection::client(limits, Instant::ZERO, alloc()).unwrap();
    client.received(&hex("000000 04 00 00000000"), Instant::ZERO).unwrap();
    drain(&mut client);
    client
}

fn drain(conn: &mut Connection<'_>) -> Vec<u8> {
    let mut all = Vec::new();
    let mut buf = vec![0u8; 1 << 16];
    loop {
        let n = conn.transmit(&mut buf);
        if n == 0 {
            return all;
        }
        all.extend_from_slice(buf.get(..n).unwrap());
    }
}

/// The resets told so far, other events dropped.
fn resets(conn: &mut Connection<'_>) -> Vec<(StreamId, ErrorCode, ResetBy)> {
    let mut out = Vec::new();
    while let Some(event) = conn.poll_event() {
        if let Event::Reset { stream, code, by } = event {
            out.push((stream, code, by));
        }
    }
    out
}

fn get(path: &'static [u8]) -> RequestHead<'static> {
    RequestHead {
        method: b"GET",
        scheme: Some(&b"https"[..]),
        authority: Some(&b"cache.example"[..]),
        path: Some(path),
        fields: &[],
    }
}

/// Rapid reset: a real client opens a stream and resets it, again and again, at one instant.
/// With a budget of 10 per window, the 10th is taken and the 11th ends the connection.
#[test]
fn rapid_reset_is_stopped_at_its_budget() {
    let limits = Limits { peer_resets: 10, ..Limits::DEFAULT };
    let mut server = Connection::server(limits, Instant::ZERO, alloc()).unwrap();
    let mut client = Connection::client(Limits::DEFAULT, Instant::ZERO, alloc()).unwrap();
    for k in 1..=11u32 {
        let id = client.request(&get(b"/"), false).unwrap();
        assert_eq!(id, StreamId(2 * k - 1));
        client.reset(id, ErrorCode::CANCEL).unwrap();
        let result = server.received(&drain(&mut client), Instant::ZERO);
        if k <= 10 {
            result.unwrap();
        } else {
            assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::RapidReset { most: 10 }));
        }
    }
    assert!(server.is_closed());
    // The GOAWAY names the code and the last stream the server saw.
    let out = drain(&mut server);
    assert!(out.ends_with(&hex("000008 07 00 00000000 00000015 0000000b")), "{out:02x?}");
}

/// The budget refills: one reset per `window / peer_resets` of time.
#[test]
fn rapid_reset_budget_refills_with_time() {
    let limits = Limits { peer_resets: 10, peer_resets_window: Duration::from_secs(10), ..Limits::DEFAULT };
    let mut server = Connection::server(limits, Instant::ZERO, alloc()).unwrap();
    let mut client = Connection::client(Limits::DEFAULT, Instant::ZERO, alloc()).unwrap();
    // Ten at once, then one a second for a minute: never over.
    for k in 0..70u64 {
        let id = client.request(&get(b"/"), false).unwrap();
        client.reset(id, ErrorCode::CANCEL).unwrap();
        let at = Instant::ZERO.after(Duration::from_secs(k.saturating_sub(9)));
        server.received(&drain(&mut client), at).unwrap();
    }
}

/// HEADERS without END_HEADERS, then CONTINUATIONs of 100 bytes: 32 are taken, the 33rd ends the
/// connection before its bytes are kept.
#[test]
fn a_continuation_flood_is_stopped_at_its_count() {
    let mut server = server_ready(Limits::DEFAULT);
    let piece = [0u8; 100];
    server.received(&cat(&[&raw(100, FrameKind::Headers, 0, 1), &piece]), Instant::ZERO).unwrap();
    for k in 1..=33u32 {
        let result = server.received(&cat(&[&raw(100, FrameKind::Continuation, 0, 1), &piece]), Instant::ZERO);
        if k <= 32 {
            result.unwrap();
        } else {
            assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::ContinuationsOverCap { most: 32 }));
        }
    }
}

/// Empty CONTINUATIONs grow no block, so only the count stops them.
#[test]
fn empty_continuations_are_stopped_at_the_same_count() {
    let mut server = server_ready(Limits::DEFAULT);
    server.received(&raw(0, FrameKind::Headers, 0, 1), Instant::ZERO).unwrap();
    for _ in 0..32 {
        server.received(&raw(0, FrameKind::Continuation, 0, 1), Instant::ZERO).unwrap();
    }
    let result = server.received(&raw(0, FrameKind::Continuation, 0, 1), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::ContinuationsOverCap { most: 32 }));
}

/// Full-size CONTINUATIONs with the count cap out of the way: 4 x 16384 = 65536 bytes fit the
/// 64 KiB block cap exactly; the 4th CONTINUATION would pass it and ends the connection.
#[test]
fn a_continuation_flood_is_stopped_at_its_bytes() {
    let mut server = server_ready(Limits { continuations: 1000, ..Limits::DEFAULT });
    let piece = vec![0u8; 16_384];
    server.received(&cat(&[&raw(16_384, FrameKind::Headers, 0, 1), &piece]), Instant::ZERO).unwrap();
    for k in 1..=4 {
        let result = server.received(&cat(&[&raw(16_384, FrameKind::Continuation, 0, 1), &piece]), Instant::ZERO);
        if k <= 3 {
            result.unwrap();
        } else {
            assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::HeaderBlockOverCap { most: 65_536 }));
        }
    }
}

/// SETTINGS sent faster than the acks are read: the preface's SETTINGS and 15 more are owed; the
/// 17th is refused. Reading the acks out clears the count.
#[test]
fn a_settings_flood_is_stopped_at_the_acks_owed() {
    let mut server = server_ready(Limits::DEFAULT);
    let empty = hex("000000 04 00 00000000");
    for _ in 2..=16 {
        server.received(&empty, Instant::ZERO).unwrap();
    }
    let result = server.received(&empty, Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::AcksOverCap { most: 16 }));

    let mut server = server_ready(Limits::DEFAULT);
    for _ in 0..100 {
        server.received(&empty, Instant::ZERO).unwrap();
        drain(&mut server);
    }
}

/// PINGs on top of the preface's SETTINGS ack: 15 are answered, the 16th is refused.
#[test]
fn a_ping_flood_is_stopped_at_the_acks_owed() {
    let mut server = server_ready(Limits::DEFAULT);
    let ping = cat(&[&hex("000008 06 00 00000000"), b"floodfld"]);
    for _ in 1..=15 {
        server.received(&ping, Instant::ZERO).unwrap();
    }
    let result = server.received(&ping, Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::AcksOverCap { most: 16 }));
}

/// A peer that opens no window: the server's INITIAL_WINDOW_SIZE is 0, so a request body cannot
/// move. The stream is reset with CANCEL at `stall_timeout` (30 s), and only the RST is sent.
#[test]
fn a_zero_window_stall_is_reset_at_its_deadline() {
    let mut client = Connection::client(Limits::DEFAULT, Instant::ZERO, alloc()).unwrap();
    drain(&mut client);
    let server_says = cat(&[&hex("000006 04 00 00000000 0004 00000000"), &hex("000000 04 01 00000000")]);
    client.received(&server_says, Instant::ZERO).unwrap();
    let head = RequestHead { method: b"POST", ..get(b"/upload") };
    let id = client.request(&head, false).unwrap();
    assert_eq!(client.send_body(id, b"hello", true).unwrap(), 0);
    let deadline = Instant::ZERO.after(Duration::from_secs(30));
    assert_eq!(client.next_deadline(), Some(deadline));
    drain(&mut client);
    assert!(resets(&mut client).is_empty());

    client.timed_out(Instant::from_nanos(deadline.nanos() - 1)).unwrap();
    assert!(resets(&mut client).is_empty());
    client.timed_out(deadline).unwrap();
    let told = resets(&mut client);
    assert_eq!(told, [(id, ErrorCode::CANCEL, ResetBy::Us { frame: None, rule: Rule::SendStalled })]);
    assert_eq!(drain(&mut client), hex("000004 03 00 00000001 00000008"));
    assert_eq!(client.stream_state(id), None);
    assert_eq!(client.next_deadline(), None);
}

/// A peer that never acknowledges our SETTINGS: SETTINGS_TIMEOUT at `settings_timeout`.
#[test]
fn an_unanswered_settings_ends_the_connection_at_its_deadline() {
    let mut client = Connection::client(Limits::DEFAULT, Instant::ZERO, alloc()).unwrap();
    let deadline = Instant::ZERO.after(Duration::from_secs(10));
    assert_eq!(client.next_deadline(), Some(deadline));
    client.timed_out(Instant::from_nanos(deadline.nanos() - 1)).unwrap();
    let result = client.timed_out(deadline);
    assert_eq!(fault_of(result), (ErrorCode::SETTINGS_TIMEOUT, Rule::SettingsTimeout));
    assert!(drain(&mut client).ends_with(&hex("000008 07 00 00000000 00000000 00000004")));
}

/// A 5 KB block that decodes to 4 MB: one 4000-byte entry, then 1000 one-byte references to it.
/// The list passes 16 KiB, so the stream is reset with ENHANCE_YOUR_CALM; the decoder went on to
/// the end of the block, so the next response that names the entry decodes it.
#[test]
fn a_header_list_bomb_resets_its_stream_and_keeps_hpack_whole() {
    let mut client = client_ready(Limits { header_list: 16 << 10, ..Limits::DEFAULT });
    let first = client.request(&get(b"/a"), true).unwrap();
    let mut block = cat(&[&hex("40 06"), b"x-bomb", &hex("7f a1 1e")]);
    block.extend_from_slice(&[b'a'; 4000]);
    block.extend_from_slice(&[0xbe; 1000]);
    assert!(block.len() < 5100);
    let mut out = Buffer::new_in(alloc());
    with alloc = out.alloc() { frame::write_headers(out.vec_mut(), first, &block, true, 16_384).unwrap(); }
    client.received(&bytes(out.as_slice()), Instant::ZERO).unwrap();
    let rule = Rule::HeaderListOverCap { most: 16 << 10 };
    let by = ResetBy::Us { frame: Some(FrameKind::Headers), rule };
    assert_eq!(resets(&mut client), [(first, ErrorCode::ENHANCE_YOUR_CALM, by)]);
    assert_eq!(client.decoder().table().len(), 1);

    let second = client.request(&get(b"/b"), true).unwrap();
    let mut out = Buffer::new_in(alloc());
    with alloc = out.alloc() { frame::write_headers(out.vec_mut(), second, &hex("88 be"), true, 16_384).unwrap(); }
    client.received(&bytes(out.as_slice()), Instant::ZERO).unwrap();
    let mut seen = false;
    while let Some(event) = client.poll_event() {
        if let Event::Headers { stream, fields, end } = event {
            assert_eq!((stream, end), (second, true));
            assert_eq!(fields.status(), Some(200));
            assert_eq!(fields.value(b"x-bomb"), Some(&[b'a'; 4000][..]));
            seen = true;
        }
    }
    assert!(seen);
}

/// We send ENABLE_PUSH = 0, so a PUSH_PROMISE is a connection error (section 8.4).
#[test]
fn a_push_promise_is_refused() {
    let mut client = client_ready(Limits::DEFAULT);
    client.request(&get(b"/"), true).unwrap();
    let result = client.received(&hex("000004 05 04 00000001 00000002"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::PROTOCOL_ERROR, Rule::PushRefused));
}

/// A server may not send ENABLE_PUSH = 1 (section 6.5.2).
#[test]
fn enable_push_to_a_client_is_refused() {
    let mut client = Connection::client(Limits::DEFAULT, Instant::ZERO, alloc()).unwrap();
    let result = client.received(&hex("000006 04 00 00000000 0002 00000001"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::PROTOCOL_ERROR, Rule::SettingsValue { id: 2, value: 1 }));
}

/// A frame longer than our SETTINGS_MAX_FRAME_SIZE is FRAME_SIZE_ERROR (section 4.2), told from
/// its header alone.
#[test]
fn an_oversized_frame_is_refused() {
    let mut server = server_ready(Limits::DEFAULT);
    let result = server.received(&raw(16_385, FrameKind::Data, flags::END_STREAM, 1), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::FRAME_SIZE_ERROR, Rule::FrameOverMax { len: 16_385, most: 16_384 }));
}

/// What we send is checked as what we receive (section 8.2): upper case, connection-specific
/// fields and `te` other than "trailers" are refused before a byte is written.
#[test]
fn malformed_fields_are_not_sent() {
    let mut client = client_ready(Limits::DEFAULT);
    let cases: [(Field<'static>, HeadWhy); 4] = [
        (Field::new(b"X-Up", b"v"), HeadWhy::NameUpperCase),
        (Field::new(b"connection", b"keep-alive"), HeadWhy::ConnectionSpecific),
        (Field::new(b"transfer-encoding", b"chunked"), HeadWhy::ConnectionSpecific),
        (Field::new(b"te", b"gzip"), HeadWhy::TeNotTrailers),
    ];
    for (field, why) in cases {
        let fields = [field];
        let head = RequestHead { fields: &fields, ..get(b"/") };
        match client.request(&head, true) {
            Err(H2Error::Refused(Refusal::Head(HeadFault { why: got, .. }))) => assert_eq!(got, why),
            other @ (Ok(_)
            | Err(H2Error::Connection(_) | H2Error::Closed | H2Error::Alloc(_))
            | Err(H2Error::Refused(
                Refusal::WrongRole { .. } | Refusal::StreamsFull { .. } | Refusal::IdsExhausted
                | Refusal::GoingAway | Refusal::NoSuchStream { .. } | Refusal::NotSendable { .. }
                | Refusal::HeadFirst { .. } | Refusal::HeadOverPeerLimit { .. }
                | Refusal::PingsFull { .. } | Refusal::Limits(_),
            ))) => panic!("wanted {why:?}, got {other:?}"),
        }
    }
    assert!(drain(&mut client).is_empty());
    assert_eq!(client.streams().count(), 0);
}

/// A response carrying `connection: close` is malformed (section 8.2.2): a stream error, the
/// connection goes on.
#[test]
fn a_malformed_response_resets_its_stream() {
    let mut client = client_ready(Limits::DEFAULT);
    let id = client.request(&get(b"/"), true).unwrap();
    // The request's own HEADERS frame is not what this test is about.
    drain(&mut client);
    let block = cat(&[&hex("88 00 0a"), b"connection", &hex("05"), b"close"]);
    let mut out = Buffer::new_in(alloc());
    with alloc = out.alloc() { frame::write_headers(out.vec_mut(), id, &block, true, 16_384).unwrap(); }
    client.received(&bytes(out.as_slice()), Instant::ZERO).unwrap();
    let rule = Rule::Malformed(HeadWhy::ConnectionSpecific);
    let by = ResetBy::Us { frame: Some(FrameKind::Headers), rule };
    assert_eq!(resets(&mut client), [(id, ErrorCode::PROTOCOL_ERROR, by)]);
    assert!(!client.is_closed());
    assert_eq!(drain(&mut client), hex("000004 03 00 00000001 00000001"));
}

#[test]
fn data_requires_a_final_response_even_after_continue() {
    let mut client = client_ready(Limits::DEFAULT);
    let first = client.request(&get(b"/"), true).unwrap();
    let second = client.request(&get(b"/"), true).unwrap();
    // Literal :status 100 on the second stream only.
    client.received(&hex("000005 01 04 00000003 08 03 313030"), Instant::ZERO).unwrap();
    client.received(&hex("000001 00 00 00000001 61 000001 00 01 00000003 62"), Instant::ZERO).unwrap();
    let rule = Rule::Malformed(HeadWhy::PseudoMissing { which: Pseudo::Status });
    let by = ResetBy::Us { frame: Some(FrameKind::Data), rule };
    assert_eq!(resets(&mut client), [(first, ErrorCode::PROTOCOL_ERROR, by), (second, ErrorCode::PROTOCOL_ERROR, by)]);
    assert_eq!(client.buffered(), 0);
    assert!(!client.is_closed());
}

#[test]
fn opening_stream_three_closes_skipped_stream_one() {
    let mut server = server_ready(Limits::DEFAULT);
    server.received(&hex("000006 01 05 00000003 828784 01 01 61"), Instant::ZERO).unwrap();
    assert_eq!(server.stream_state(StreamId(3)), Some(crate::State::HalfClosedRemote));
    let result = server.received(&hex("000006 01 05 00000001 828784 01 01 61"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::PROTOCOL_ERROR, Rule::StreamIdOrder { id: 1, highest: 3 }));
}

#[test]
fn self_dependent_headers_consume_the_stream_id() {
    let mut server = server_ready(Limits::DEFAULT);
    drain(&mut server);
    server.received(&hex("00000b 01 25 00000001 00000001 00 828784 01 01 61"), Instant::ZERO).unwrap();
    assert_eq!(drain(&mut server), hex("000004 03 00 00000001 00000001"));
    let result = server.received(&hex("000006 01 05 00000001 828784 01 01 61"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::PROTOCOL_ERROR, Rule::StreamIdOrder { id: 1, highest: 1 }));
}

#[test]
fn the_local_stream_limit_applies_even_without_a_peer_limit() {
    let mut client = client_ready(Limits { conn_window: 65_535, concurrent_streams: 1, ..Limits::DEFAULT });
    assert_eq!(client.peer_settings().max_concurrent_streams, None);
    let first = client.request(&get(b"/"), true).unwrap();
    for open in 1u32..1024 {
        if let Err(error) = client.request(&get(b"/"), true) {
            assert_eq!(error, H2Error::Refused(Refusal::StreamsFull { most: open }));
            client.reset(first, ErrorCode::CANCEL).unwrap();
            client.request(&get(b"/"), true).unwrap();
            return;
        }
    }
    panic!("the local stream table accepted 1024 requests");
}

#[test]
fn unread_closed_requests_do_not_consume_concurrency() {
    let mut server = server_ready(Limits { concurrent_streams: 1, ..Limits::DEFAULT });
    server.received(&hex("000006 01 04 00000001 828784 01 01 61 000001 00 01 00000001 78"), Instant::ZERO).unwrap();
    server.respond(StreamId(1), &ResponseHead { status: 200, fields: &[] }, true).unwrap();
    assert_eq!(server.stream_state(StreamId(1)), Some(crate::State::Closed));
    server.received(&hex("000006 01 05 00000003 828784 01 01 61"), Instant::ZERO).unwrap();
    assert_eq!(server.stream_state(StreamId(3)), Some(crate::State::HalfClosedRemote));
    let mut byte = [0];
    assert_eq!(server.read(StreamId(1), &mut byte), Ok(1));
    assert_eq!(&byte, b"x");
}

#[test]
fn in_flight_trailers_after_refusal_or_goaway_still_update_hpack() {
    for goaway in [false, true] {
        let mut server = server_ready(Limits { concurrent_streams: 1, ..Limits::DEFAULT });
        server.received(&hex("000006 01 04 00000001 828784 01 01 61"), Instant::ZERO).unwrap();
        if goaway {
            server.go_away(ErrorCode::NO_ERROR).unwrap();
        }
        drain(&mut server);
        server.received(&hex("000006 01 04 00000003 828784 01 01 61"), Instant::ZERO).unwrap();
        if goaway {
            assert_eq!(server.pending_out(), 0);
        } else {
            assert_eq!(drain(&mut server), hex("000004 03 00 00000003 00000007"));
        }
        // Insert x: y on ignored stream 3, then reference it in stream 1's trailers.
        server.received(&hex("000005 01 05 00000003 40 01 78 01 79 000001 01 05 00000001 be"), Instant::ZERO).unwrap();
        assert_eq!(server.stream_state(StreamId(3)), None);
        assert_eq!(server.stream_state(StreamId(1)), Some(crate::State::HalfClosedRemote));
        assert_eq!(server.pending_out(), 0);
    }
}

#[test]
fn a_partial_read_keeps_the_last_byte_of_a_completed_response() {
    let mut client = client_ready(Limits::DEFAULT);
    let id = client.request(&get(b"/"), true).unwrap();
    let prefix = vec![b'a'; 16_383];
    let response = cat(&[&hex("000001 01 04 00000001 88 004000 00 01 00000001"), &prefix, b"z"]);
    client.received(&response, Instant::ZERO).unwrap();
    assert_eq!(client.buffered(), 16_384);

    let mut body = vec![0; prefix.len()];
    assert_eq!(client.read(id, &mut body), Ok(prefix.len()));
    assert_eq!(body, prefix);
    assert_eq!(client.buffered(), 1);
    assert_eq!(client.stream_state(id), Some(crate::State::Closed));
    let mut last = [0];
    assert_eq!(client.read(id, &mut last), Ok(1));
    assert_eq!(last, [b'z']);
    assert_eq!(client.buffered(), 0);
    assert_eq!(client.stream_state(id), None);
}

#[test]
fn a_late_reset_preserves_the_completed_response() {
    let mut client = client_ready(Limits::DEFAULT);
    let id = client.request(&get(b"/"), true).unwrap();
    client.received(&hex("000001 01 04 00000001 88 000002 00 01 00000001 6162"), Instant::ZERO).unwrap();
    assert_eq!(client.stream_state(id), Some(crate::State::Closed));
    client.received(&hex("000004 03 00 00000001 00000008"), Instant::ZERO).unwrap();
    assert!(resets(&mut client).is_empty());
    let mut body = [0; 2];
    assert_eq!(client.read(id, &mut body).unwrap(), 2);
    assert_eq!(&body, b"ab");
    assert_eq!(client.stream_state(id), None);
}

#[test]
fn each_initial_window_setting_must_fit_in_order() {
    let mut client = client_ready(Limits::DEFAULT);
    let id = client.request(&get(b"/"), false).unwrap();
    client.received(&hex("000004 08 00 00000001 7fff0000"), Instant::ZERO).unwrap();
    assert_eq!(client.stream_windows(id).unwrap().0, 0x7fff_ffff);
    // Raise the initial window by one, then restore it in the same SETTINGS frame.
    let result = client.received(&hex("00000c 04 00 00000000 0004 00010000 0004 0000ffff"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::FLOW_CONTROL_ERROR, Rule::WindowOverflow));
}

#[test]
fn a_reduced_window_must_recover_past_zero_to_wake_a_writer() {
    let mut client = client_ready(Limits::DEFAULT);
    let id = client.request(&get(b"/"), false).unwrap();
    assert_eq!(client.send_body(id, b"ab", false), Ok(2));
    client.received(&hex("000006 04 00 00000000 0004 00000000"), Instant::ZERO).unwrap();
    assert_eq!(client.stream_windows(id).unwrap().0, -2);
    assert_eq!(client.send_body(id, b"c", true), Ok(0));
    assert!(matches!(client.poll_event(), Some(Event::Settings(_))));
    client.received(&hex("000004 08 00 00000001 00000002"), Instant::ZERO).unwrap();
    assert_eq!(client.stream_windows(id).unwrap().0, 0);
    assert!(client.poll_event().is_none());
    client.received(&hex("000004 08 00 00000001 00000001"), Instant::ZERO).unwrap();
    assert!(matches!(client.poll_event(), Some(Event::Writable { stream }) if stream == id));
    assert_eq!(client.send_body(id, b"c", true), Ok(1));
    assert_eq!(client.stream_state(id), Some(crate::State::HalfClosedLocal));
}

#[test]
fn refused_body_and_trailers_leave_the_declared_length_recoverable() {
    let mut client = client_ready(Limits::DEFAULT);
    let fields = [Field::new(b"content-length", b"2")];
    let head = RequestHead { method: b"POST", fields: &fields, ..get(b"/") };
    let error = H2Error::Refused(Refusal::Head(HeadFault { index: None, why: HeadWhy::ContentLength }));
    assert_eq!(client.request(&head, true), Err(error));
    assert_eq!(client.pending_out(), 0);
    let id = client.request(&head, false).unwrap();
    assert_eq!(id, StreamId(1));
    assert_eq!(client.send_body(id, b"a", false), Ok(1));
    drain(&mut client);
    let windows = client.stream_windows(id);
    assert_eq!(client.send_body(id, b"bc", false), Err(error));
    assert_eq!(client.send_body(id, b"", true), Err(error));
    assert_eq!(client.send_trailers(id, &[]), Err(error));
    assert_eq!(client.stream_windows(id), windows);
    assert_eq!(client.pending_out(), 0);
    assert_eq!(client.send_body(id, b"b", false), Ok(1));
    client.send_trailers(id, &[]).unwrap();
    assert_eq!(client.stream_state(id), Some(crate::State::HalfClosedLocal));
}

#[test]
fn trailers_cannot_replace_a_head_etag() {
    let mut server = server_ready(Limits::DEFAULT);
    server.received(&hex("000006 01 05 00000001 828784 01 01 61"), Instant::ZERO).unwrap();
    let id = StreamId(1);
    let fields = [Field::new(b"etag", b"\"a\"")];
    server.respond(id, &ResponseHead { status: 200, fields: &fields }, false).unwrap();
    let fault = HeadFault { index: Some(0), why: HeadWhy::RepeatedField };
    assert_eq!(server.send_trailers(id, &fields), Err(H2Error::Refused(Refusal::Head(fault))));
    server.send_trailers(id, &[Field::new(b"x", b"ok")]).unwrap();

    let mut client = client_ready(Limits::DEFAULT);
    let id = client.request(&get(b"/"), true).unwrap();
    // :status 200, etag "a", then the same etag in trailers (HPACK name index 34).
    client.received(&hex("000007 01 04 00000001 88 0f 13 03 226122"), Instant::ZERO).unwrap();
    client.received(&hex("000006 01 05 00000001 0f 13 03 226122"), Instant::ZERO).unwrap();
    let rule = Rule::Malformed(HeadWhy::RepeatedField);
    let by = ResetBy::Us { frame: Some(FrameKind::Headers), rule };
    assert_eq!(resets(&mut client), [(id, ErrorCode::PROTOCOL_ERROR, by)]);
}

#[test]
fn reset_content_has_no_body_even_without_a_length() {
    let mut server = server_ready(Limits::DEFAULT);
    server.received(&hex("000006 01 05 00000001 828784 01 01 61"), Instant::ZERO).unwrap();
    let id = StreamId(1);
    server.respond(id, &ResponseHead { status: 205, fields: &[] }, false).unwrap();
    let error = H2Error::Refused(Refusal::Head(HeadFault { index: None, why: HeadWhy::ContentLength }));
    assert_eq!(server.send_body(id, b"x", true), Err(error));
    assert_eq!(server.send_body(id, b"", true), Ok(0));
}

#[test]
fn a_response_must_send_the_length_it_declares() {
    let mut server = server_ready(Limits::DEFAULT);
    server.received(&hex("000006 01 05 00000001 828784 01 01 61"), Instant::ZERO).unwrap();
    let id = StreamId(1);
    let fields = [Field::new(b"content-length", b"2")];
    let head = ResponseHead { status: 200, fields: &fields };
    server.respond(id, &head, false).unwrap();
    let error = H2Error::Refused(Refusal::Head(HeadFault { index: None, why: HeadWhy::ContentLength }));
    assert_eq!(server.send_body(id, b"a", true), Err(error));
    assert_eq!(server.send_body(id, b"ab", true), Ok(2));
    assert_eq!(server.stream_state(id), None);
}

#[test]
fn informational_responses_cannot_end_the_stream_or_start_the_body() {
    let mut server = server_ready(Limits::DEFAULT);
    server.received(&hex("000006 01 05 00000001 828784 01 01 61"), Instant::ZERO).unwrap();
    let id = StreamId(1);
    let hints = ResponseHead { status: 103, fields: &[] };
    let error = H2Error::Refused(Refusal::Head(HeadFault { index: None, why: HeadWhy::InformationalEnd }));
    assert_eq!(server.respond(id, &hints, true), Err(error));
    server.respond(id, &hints, false).unwrap();
    let before = H2Error::Refused(Refusal::HeadFirst { stream: id });
    assert_eq!(server.send_body(id, b"x", true), Err(before));
    assert_eq!(server.send_trailers(id, &[]), Err(before));
    server.respond(id, &ResponseHead { status: 200, fields: &[] }, false).unwrap();
    assert_eq!(server.send_body(id, b"x", true), Ok(1));
    assert_eq!(server.stream_state(id), None);
}

#[test]
fn successful_connect_stops_applying_request_length_to_tunnel_bytes() {
    let mut client = Connection::client(Limits::DEFAULT, Instant::ZERO, alloc()).unwrap();
    let mut server = Connection::server(Limits::DEFAULT, Instant::ZERO, alloc()).unwrap();
    let request_fields = [Field::new(b"content-length", b"0")];
    let request = RequestHead {
        method: b"CONNECT",
        scheme: None,
        authority: Some(b"cache.example:443"),
        path: None,
        fields: &request_fields,
    };
    let id = client.request(&request, false).unwrap();
    server.received(&drain(&mut client), Instant::ZERO).unwrap();
    let fields = [Field::new(b"content-length", b"1")];
    let head = ResponseHead { status: 200, fields: &fields };
    let error = H2Error::Refused(Refusal::Head(HeadFault { index: None, why: HeadWhy::ContentLength }));
    assert_eq!(server.respond(id, &head, false), Err(error));
    server.respond(id, &ResponseHead { status: 200, fields: &[] }, false).unwrap();
    assert_eq!(server.send_body(id, b"x", true), Ok(1));
    client.received(&drain(&mut server), Instant::ZERO).unwrap();
    let mut byte = [0];
    assert_eq!(client.read(id, &mut byte), Ok(1));
    assert_eq!(&byte, b"x");
    assert_eq!(client.send_body(id, b"y", true), Ok(1));
    server.received(&drain(&mut client), Instant::ZERO).unwrap();
    assert_eq!(server.read(id, &mut byte), Ok(1));
    assert_eq!(&byte, b"y");
    assert_eq!(server.stream_state(id), None);
    assert_eq!(client.stream_state(id), None);
}

#[test]
fn repeated_goaway_cannot_grow_the_output_queue_indefinitely() {
    let mut client = client_ready(Limits {
        out_buffer: 1,
        conn_window: 65_535,
        header_block: 1,
        pending_acks: 1,
        pending_resets: 1,
        header_list: 128,
        ..Limits::DEFAULT
    });
    client.go_away(ErrorCode::NO_ERROR).unwrap();
    assert!(client.pending_out() > 0);
    assert!((1..10_000).any(|_| client.go_away(ErrorCode::NO_ERROR).is_err()));
    let pending = client.pending_out();
    assert!(client.go_away(ErrorCode::NO_ERROR).is_err());
    assert_eq!(client.pending_out(), pending);
}

#[test]
fn partial_transmission_releases_each_completed_ack_and_reset() {
    let mut server = server_ready(Limits { pending_acks: 1, pending_resets: 1, ..Limits::DEFAULT });
    drain(&mut server);
    let settings = hex("000000 04 00 00000000");
    server.received(&settings, Instant::ZERO).unwrap();
    server.received(&hex("000000 01 05 00000001"), Instant::ZERO).unwrap();
    let mut ack = [0; 9];
    assert_eq!(server.transmit(&mut ack), 9);
    assert_eq!(&ack[..], hex("000000 04 01 00000000").as_slice());
    server.received(&settings, Instant::ZERO).unwrap();
    let mut reset = [0; 13];
    assert_eq!(server.transmit(&mut reset), 13);
    assert_eq!(&reset[..], hex("000004 03 00 00000001 00000001").as_slice());
    server.received(&hex("000000 01 05 00000003"), Instant::ZERO).unwrap();
    assert_eq!(drain(&mut server), hex("000000 04 01 00000000 000004 03 00 00000003 00000001"));
}

#[test]
fn pending_reset_capacity_returns_after_transmission() {
    let mut server = server_ready(Limits { pending_resets: 1, ..Limits::DEFAULT });
    // Each empty request head lacks :method and earns one RST_STREAM.
    server.received(&hex("000000 01 05 00000001"), Instant::ZERO).unwrap();
    assert!(drain(&mut server).ends_with(&hex("000004 03 00 00000001 00000001")));
    server.received(&hex("000000 01 05 00000003"), Instant::ZERO).unwrap();
    let result = server.received(&hex("000000 01 05 00000005"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::ResetsOverCap { most: 1 }));
}

#[test]
fn polling_a_head_releases_its_decoded_queue_space() {
    // One literal x field of 32768 bytes stays within the field count limit.
    let most = 2 * (42 + 33 + 32_768);
    let mut client = client_ready(Limits { header_list: most, conn_window: 65_535, ..Limits::DEFAULT });
    assert!(matches!(client.poll_event(), Some(Event::Settings(_))));
    let block = cat(&[&hex("88 00 01 78 7f 81 ff 01"), &[b'a'; 32_768]]);
    for response in 1..=4 {
        let id = client.request(&get(b"/"), true).unwrap();
        let mut out = Buffer::new_in(alloc());
        with alloc = out.alloc() { frame::write_headers(out.vec_mut(), id, &block, true, 16_384).unwrap(); }
        let result = client.received(&bytes(out.as_slice()), Instant::ZERO);
        if response == 4 {
            assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::HeaderListOverCap { most }));
        } else {
            result.unwrap();
        }
        if response == 2 {
            assert!(matches!(client.poll_event(), Some(Event::Headers { stream: StreamId(1), .. })));
        }
    }
}

#[test]
fn settings_ack_requires_the_last_settings_byte() {
    let mut server = server_ready(Limits { hpack_table: 0, ..Limits::DEFAULT });
    // Six 6-byte entries plus the frame header, less the last byte.
    assert_eq!(server.transmit(&mut [0; 44]), 44);
    let result = server.received(&hex("000000 04 01 00000000"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::PROTOCOL_ERROR, Rule::SettingsAckUnasked));
}

#[test]
fn only_a_matching_transmitted_ping_releases_quota() {
    let mut client = client_ready(Limits { pings: 1, ..Limits::DEFAULT });
    assert!(matches!(client.poll_event(), Some(Event::Settings(_))));
    let data = *b"12345678";
    let ack = cat(&[&hex("000008 06 01 00000000"), &data]);
    client.ping(data).unwrap();
    assert_eq!(client.transmit(&mut [0; 16]), 16);
    client.received(&ack, Instant::ZERO).unwrap();
    drain(&mut client);
    client.received(&hex("000008 06 01 00000000 0000000000000000"), Instant::ZERO).unwrap();
    assert!(client.poll_event().is_none());
    assert_eq!(client.ping(data), Err(H2Error::Refused(Refusal::PingsFull { most: 1 })));
    client.received(&ack, Instant::ZERO).unwrap();
    assert!(matches!(client.poll_event(), Some(Event::Pong { data: got }) if got == data));
    client.ping(data).unwrap();
}

#[test]
fn control_replies_share_the_byte_budget() {
    for frame in ["000000 04 00 00000000", "000008 06 00 00000000 0000000000000000", "000004 08 00 00000001 00000000"] {
        let mut server = server_ready(Limits { out_buffer: 1, conn_window: 65_535, header_block: 6, ..Limits::DEFAULT });
        server.received(&hex("000006 01 04 00000001 828784 01 01 61"), Instant::ZERO).unwrap();
        drain(&mut server);
        for _ in 0..(65_542 / 17) {
            server.go_away(ErrorCode::NO_ERROR).unwrap();
        }
        let result = server.received(&hex(frame), Instant::ZERO);
        assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::OutputOverCap { most: 65_542 }));
    }
}

#[test]
fn continuation_errors_do_not_wait_for_payloads() {
    for (start, next, rule) in [
        (false, "000001 09 04 00000001", Rule::ContinuationUnexpected),
        (true, "000001 09 04 00000003", Rule::ContinuationExpected),
        (true, "000008 06 00 00000000", Rule::ContinuationExpected),
    ] {
        let mut server = server_ready(Limits::DEFAULT);
        if start {
            server.received(&hex("000000 01 00 00000001"), Instant::ZERO).unwrap();
        }
        assert_eq!(fault_of(server.received(&hex(next), Instant::ZERO)), (ErrorCode::PROTOCOL_ERROR, rule));
    }
    let mut server = server_ready(Limits { header_block: 1, ..Limits::DEFAULT });
    server.received(&hex("000001 01 00 00000001 82"), Instant::ZERO).unwrap();
    let result = server.received(&hex("000001 09 04 00000001"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::HeaderBlockOverCap { most: 1 }));
}

#[test]
fn malformed_control_lengths_fail_from_the_header() {
    for (kind, len, stream, bits) in [
        (FrameKind::RstStream, 5, 1, 0),
        (FrameKind::WindowUpdate, 3, 0, 0),
        (FrameKind::Ping, 9, 0, 0),
        (FrameKind::GoAway, 7, 0, 0),
        (FrameKind::Settings, 7, 0, 0),
        (FrameKind::Settings, 6, 0, flags::ACK),
    ] {
        let mut server = server_ready(Limits::DEFAULT);
        let result = server.received(&raw(len, kind, bits, stream), Instant::ZERO);
        assert_eq!(fault_of(result), (ErrorCode::FRAME_SIZE_ERROR, Rule::Length { len }));
    }
}

#[test]
fn unread_closed_streams_still_validate_priority_and_window_update() {
    let mut client = client_ready(Limits::DEFAULT);
    let id = client.request(&get(b"/"), true).unwrap();
    drain(&mut client);
    client.received(&hex("000001 01 04 00000001 88 000001 00 01 00000001 61"), Instant::ZERO).unwrap();
    client.received(&hex("000004 08 00 00000001 80000000"), Instant::ZERO).unwrap();
    assert_eq!(drain(&mut client), hex("000004 03 00 00000001 00000001"));
    assert_eq!(client.stream_state(id), Some(crate::State::Closed));
    assert_eq!(client.buffered(), 1);
    let result = client.received(&hex("000004 02 00 00000001 00000000"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::FRAME_SIZE_ERROR, Rule::Length { len: 4 }));
}

#[test]
fn reserved_window_bits_do_not_hide_zero_or_overflow() {
    for (increment, code, rule) in [
        (0x8000_0000u32, ErrorCode::PROTOCOL_ERROR, Rule::WindowIncrementZero),
        (0xffff_0001u32, ErrorCode::FLOW_CONTROL_ERROR, Rule::WindowOverflow),
    ] {
        for stream in [0u32, 1] {
            let mut client = client_ready(Limits::DEFAULT);
            let id = client.request(&get(b"/"), false).unwrap();
            let update = cat(&[&hex("000004 08 00"), &(0x8000_0000 | stream).to_be_bytes(), &increment.to_be_bytes()]);
            let result = client.received(&update, Instant::ZERO);
            if stream == 0 {
                assert_eq!(fault_of(result), (code, rule));
            } else {
                result.unwrap();
                let by = ResetBy::Us { frame: Some(FrameKind::WindowUpdate), rule };
                assert_eq!(resets(&mut client), [(id, code, by)]);
                assert!(!client.is_closed());
            }
            assert_eq!(client.windows().conn_send, 65_535);
        }
    }
}

#[test]
fn goaway_and_empty_data_share_the_control_budget() {
    let mut server = server_ready(Limits::DEFAULT);
    server.received(&hex("000006 01 04 00000001 828784 01 01 61"), Instant::ZERO).unwrap();
    // The initial SETTINGS consumed one token.
    let empty = hex("000000 00 00 00000001");
    for _ in 1..4096 {
        server.received(&empty, Instant::ZERO).unwrap();
    }
    let result = server.received(&hex("000008 07 00 00000000 00000000 00000000"), Instant::ZERO);
    assert_eq!(fault_of(result), (ErrorCode::ENHANCE_YOUR_CALM, Rule::ControlFlood { most: 4096 }));
}
