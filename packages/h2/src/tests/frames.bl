//! The frame layer and the stream table. RFC 9113 prints no frame in hex, so the expected bytes
//! here are built from its layouts (section 4.1's header, section 6's payloads), field by field,
//! and the stream table from section 5.1's figure and prose.
//!
//! Each test prints cargo's `test tests::frames::<name> ... ok`.

use alloc::vec::Vec;

use blaze_own::cap;

use super::{alloc, bytes, cat, hex, ok, some};
use crate::{
    Connection, Instant, Limits,
    frame::{self, FrameKind, Header, PREFACE, Priority, StreamId, flags},
    stream::{self, STATES, STEPS, State, Step},
};

/// Section 4.1: a 24-bit length, the type, the flags, the reserved bit (ignored on receipt) and
/// a 31-bit stream identifier.
#[test]
fn the_frame_header_is_section_4_1() {
    let h = frame::parse_header(&[0x00, 0x00, 0x08, 0x06, 0x01, 0x80, 0x00, 0x00, 0x00]);
    assert_eq!(h, Header { len: 8, kind: FrameKind::Ping, flags: flags::ACK, stream: StreamId(0) });
    let h = frame::parse_header(&[0x01, 0x02, 0x03, 0x09, 0x04, 0x7f, 0xff, 0xff, 0xff]);
    assert_eq!(h, Header { len: 0x010203, kind: FrameKind::Continuation, flags: flags::END_HEADERS, stream: StreamId(0x7fff_ffff) });
    let h = frame::parse_header(&[0, 0, 0, 0xfe, 0, 0, 0, 0, 3]);
    assert_eq!(h.kind, FrameKind::Unknown(0xfe));
    with alloc = alloc() {
        let mut out = cap::Vec::new();
        ok(frame::write_header(&mut out, 0x010203, FrameKind::Continuation, flags::END_HEADERS, StreamId(0x7fff_ffff)), "frame write header");
        assert_eq!(bytes(out.as_slice()), hex("010203 09 04 7fffffff"));
    }
}

/// Every frame we write, from its section's layout.
#[test]
fn frames_are_written_as_section_6_lays_them_out() {
    with alloc = alloc() {
        let mut out = cap::Vec::new();
        ok(frame::write_rst(&mut out, StreamId(1), crate::ErrorCode::CANCEL), "frame write rst");
        ok(frame::write_window_update(&mut out, StreamId(0), 0x3f_0001), "frame write window update");
        ok(frame::write_ping(&mut out, *b"12345678", true), "frame write ping");
        ok(frame::write_goaway(&mut out, StreamId(5), crate::ErrorCode::ENHANCE_YOUR_CALM), "frame write goaway");
        ok(frame::write_settings_ack(&mut out), "frame write settings ack");
        ok(frame::write_priority(&mut out, StreamId(3), Priority { exclusive: true, depends_on: StreamId(1), weight: 15 }), "frame write priority");
        ok(frame::write_data(&mut out, StreamId(3), b"hi", true), "frame write data");
        let want = cat(&[
            &hex("000004 03 00 00000001 00000008"),
            &hex("000004 08 00 00000000 003f0001"),
            &hex("000008 06 01 00000000"),
            b"12345678",
            &hex("000008 07 00 00000000 00000005 0000000b"),
            &hex("000000 04 01 00000000"),
            &hex("000005 02 00 00000003 80000001 0f"),
            &hex("000002 00 01 00000003"),
            b"hi",
        ]);
        assert_eq!(bytes(out.as_slice()), want);
    }
}

/// A field block longer than the peer's frame size is HEADERS then CONTINUATIONs, END_STREAM on
/// the HEADERS only, END_HEADERS on the last only (sections 4.3, 6.2, 6.10).
#[test]
fn a_long_block_is_split_into_continuations() {
    let block: Vec<u8> = (0..40u8).collect();
    with alloc = alloc() {
        let mut out = cap::Vec::new();
        ok(frame::write_headers(&mut out, StreamId(1), &block, true, 16), "frame write headers");
        let want = cat(&[
            &hex("000010 01 01 00000001"),
            some(block.get(..16), "slice bounds"),
            &hex("000010 09 00 00000001"),
            some(block.get(16..32), "slice bounds"),
            &hex("000008 09 04 00000001"),
            some(block.get(32..), "slice bounds"),
        ]);
        assert_eq!(bytes(out.as_slice()), want);
    }
}

/// Padding (section 6.1): stripped; a pad length not less than the payload is refused.
#[test]
fn padding_is_stripped_and_checked() {
    let h = |len| Header { len, kind: FrameKind::Data, flags: flags::PADDED, stream: StreamId(1) };
    assert_eq!(frame::unpad(h(6), &[2, b'a', b'b', b'c', 0, 0]), Ok(b"abc".as_slice()));
    assert_eq!(frame::unpad(h(1), &[0]), Ok(b"".as_slice()));
    assert_eq!(frame::unpad(h(3), &[2, 0, 0]), Ok(b"".as_slice()));
    assert_eq!(frame::unpad(h(3), &[3, 0, 0]), Err(crate::Rule::Padding { pad: 3, len: 3 }));
    assert_eq!(frame::unpad(h(0), &[]), Err(crate::Rule::Length { len: 0 }));
    assert_eq!(frame::unpad(h(2), &[0]), Err(crate::Rule::Length { len: 2 }));
}

#[test]
fn headers_padding_cannot_cover_priority() {
    let h = |len| Header {
        len, kind: FrameKind::Headers, flags: flags::PADDED | flags::PRIORITY, stream: StreamId(3),
    };
    let p = Priority { exclusive: true, depends_on: StreamId(1), weight: 15 };
    assert_eq!(frame::headers_payload(h(7), &[1, 128, 0, 0, 1, 15, 0]), Ok((Some(p), b"".as_slice())));
    assert_eq!(frame::headers_payload(h(5), &[0; 5]), Err(crate::Rule::Length { len: 5 }));
    assert_eq!(frame::headers_payload(h(6), &[1, 0, 0, 0, 0, 0]), Err(crate::Rule::Padding { pad: 1, len: 6 }));
}

#[test]
fn checked_words_distinguish_zero_from_truncation() {
    let payload = [0, 0, 0, 0, 0x80, 0x12, 0x34, 0x56];
    assert_eq!(frame::checked_be32(&payload, 0), Ok(0));
    assert_eq!(frame::checked_be32(&payload, 4), Ok(0x8012_3456));
    for at in [5, 6, 7, 8, usize::MAX] {
        assert_eq!(frame::checked_be32(&payload, at), Err(crate::Rule::Length { len: 8 }));
    }
}

#[test]
fn frame_sizes_are_checked_before_output() {
    assert_eq!(frame::framed_len(0, 16), Ok(frame::HEADER_LEN));
    assert_eq!(frame::framed_len(40, 16), Ok(40 + 3 * frame::HEADER_LEN));
    assert!(frame::framed_len(usize::MAX, 1).is_err());
    assert!(frame::framed_len(usize::MAX, usize::MAX).is_err());
    with alloc = alloc() {
        let mut out = cap::Vec::new();
        ok(frame::write_header(&mut out, 0xff_ffff, FrameKind::Data, 0, StreamId(1)), "frame write header");
        for len in [0x100_0000, u32::MAX] {
            assert!(matches!(
                frame::write_header(&mut out, len, FrameKind::Data, 0, StreamId(1)),
                Err(blaze_own::AllocFailure::CapacityOverflow { .. })
            ));
            assert_eq!(bytes(out.as_slice()), hex("ffffff 00 00 00000001"));
        }
        assert!(frame::write_headers(&mut out, StreamId(1), b"x", false, 0).is_err());
        assert_eq!(bytes(out.as_slice()), hex("ffffff 00 00 00000001"));
    }
}

#[test]
fn stream_frame_writers_reject_zero_after_masking() {
    with alloc = alloc() {
        let mut out = cap::Vec::new();
        let priority = Priority { exclusive: false, depends_on: StreamId::ZERO, weight: 15 };
        for id in [StreamId::ZERO, StreamId(0x8000_0000)] {
            assert!(frame::write_data(&mut out, id, b"x", false).is_err());
            assert!(frame::write_headers(&mut out, id, b"", true, 16_384).is_err());
            assert!(frame::write_rst(&mut out, id, crate::ErrorCode::CANCEL).is_err());
            assert!(frame::write_priority(&mut out, id, priority).is_err());
        }
        ok(frame::write_data(&mut out, StreamId(0x8000_0001), b"", true), "frame write data");
        assert_eq!(bytes(out.as_slice()), hex("000000 00 01 00000001"));
    }
}

#[test]
fn window_update_rejects_unrepresentable_credit_before_writing() {
    with alloc = alloc() {
        let mut out = cap::Vec::new();
        for increment in [0, 0x8000_0000, 0x8000_0001, u32::MAX] {
            assert!(frame::write_window_update(&mut out, StreamId::ZERO, increment).is_err());
        }
        ok(frame::write_window_update(&mut out, StreamId(1), frame::MAX_31), "frame write window update");
        assert_eq!(bytes(out.as_slice()), hex("000004 08 00 00000001 7fffffff"));
    }
}

#[test]
fn reset_budget_requires_a_representable_nonzero_window() {
    use core::time::Duration;
    let mut limits = Limits { peer_resets: 2, ..Limits::DEFAULT };
    let max = u64::MAX / 2;
    for window in [Duration::ZERO, Duration::from_nanos(max + 1), Duration::MAX] {
        limits.peer_resets_window = window;
        assert!(limits.check().is_err());
    }
    for nanos in [1, max] {
        limits.peer_resets_window = Duration::from_nanos(nanos);
        assert_eq!(limits.check(), Ok(()));
        assert_eq!(limits.reset_window_nanos(), Ok(nanos));
    }
}

#[test]
fn local_and_peer_frame_and_window_bounds() {
    use crate::settings::{DEFAULT_FRAME, DEFAULT_WINDOW, MOST_FRAME};
    let mut peer = crate::Settings::INITIAL;
    for value in [DEFAULT_FRAME - 1, DEFAULT_FRAME, MOST_FRAME, MOST_FRAME + 1] {
        let valid = value == DEFAULT_FRAME || value == MOST_FRAME;
        let local = Limits { frame_size: value, ..Limits::DEFAULT };
        let entry = frame::SettingEntry { id: frame::setting::MAX_FRAME_SIZE, value };
        assert_eq!(local.check().is_ok(), valid);
        assert_eq!(peer.apply(entry, crate::Role::Server).is_ok(), valid);
    }
    // We reserve the initial window before SETTINGS arrives. Peers may advertise zero.
    for value in [0, DEFAULT_WINDOW - 1, DEFAULT_WINDOW, frame::MAX_31, frame::MAX_31 + 1] {
        let local = Limits { stream_window: value, ..Limits::DEFAULT };
        let entry = frame::SettingEntry { id: frame::setting::INITIAL_WINDOW_SIZE, value };
        assert_eq!(local.check().is_ok(), value == DEFAULT_WINDOW || value == frame::MAX_31);
        assert_eq!(peer.apply(entry, crate::Role::Server).is_ok(), value <= frame::MAX_31);
    }
}

#[test]
fn enable_push_depends_on_the_receiver() {
    let push = |value| frame::SettingEntry { id: frame::setting::ENABLE_PUSH, value };
    for role in [crate::Role::Client, crate::Role::Server] {
        let mut peer = crate::Settings::INITIAL;
        assert_eq!(peer.apply(push(0), role), Ok(()));
        assert!(!peer.enable_push);
        assert!(peer.apply(push(2), role).is_err());
        assert_eq!(peer.apply(push(1), role).is_ok(), role == crate::Role::Server);
        assert_eq!(peer.enable_push, role == crate::Role::Server);
    }
}

/// The client's first bytes, exactly: the preface, SETTINGS from `Limits::DEFAULT` (header
/// table 4096, push 0, 128 streams, a 256 KiB window, 16384-byte frames, a 64 KiB list), and
/// the connection WINDOW_UPDATE from 65,535 to 4 MiB (an increment of 0x3f0001). The same on
/// every machine.
#[test]
fn the_client_preface_is_exact() {
    let mut client = ok(Connection::client(Limits::DEFAULT, Instant::ZERO, alloc()), "create client");
    let mut out = [0u8; 256];
    let n = client.transmit(&mut out);
    let want = cat(&[
        PREFACE,
        &hex("000024 04 00 00000000"),
        &hex("0001 00001000 0002 00000000 0003 00000080 0004 00040000 0005 00004000 0006 00010000"),
        &hex("000004 08 00 00000000 003f0001"),
    ]);
    assert_eq!(out.get(..n), Some(want.as_slice()));
}

/// Section 5.1's figure as edges; every other (state, step) pair has no edge.
#[test]
fn the_stream_table_is_section_5_1() {
    use State::{Closed, HalfClosedLocal, HalfClosedRemote, Idle, Open, ReservedLocal, ReservedRemote};
    use Step::{RecvEnd, RecvHeaders, RecvPushPromise, RecvReset, SendEnd, SendHeaders, SendPushPromise, SendReset};
    let edges: &[(State, Step, State)] = &[
        (Idle, SendHeaders, Open),
        (Idle, RecvHeaders, Open),
        (Idle, SendPushPromise, ReservedLocal),
        (Idle, RecvPushPromise, ReservedRemote),
        (ReservedLocal, SendHeaders, HalfClosedRemote),
        (ReservedLocal, SendReset, Closed),
        (ReservedLocal, RecvReset, Closed),
        (ReservedRemote, RecvHeaders, HalfClosedLocal),
        (ReservedRemote, SendReset, Closed),
        (ReservedRemote, RecvReset, Closed),
        (Open, SendEnd, HalfClosedLocal),
        (Open, RecvEnd, HalfClosedRemote),
        (Open, SendReset, Closed),
        (Open, RecvReset, Closed),
        (Open, SendHeaders, Open),
        (Open, RecvHeaders, Open),
        (HalfClosedLocal, RecvEnd, Closed),
        (HalfClosedLocal, SendReset, Closed),
        (HalfClosedLocal, RecvReset, Closed),
        (HalfClosedLocal, RecvHeaders, HalfClosedLocal),
        (HalfClosedRemote, SendEnd, Closed),
        (HalfClosedRemote, SendReset, Closed),
        (HalfClosedRemote, RecvReset, Closed),
        (HalfClosedRemote, SendHeaders, HalfClosedRemote),
    ];
    for from in STATES {
        for step in STEPS {
            let want = edges.iter().find(|(f, s, _)| *f == from && *s == step).map(|e| e.2);
            assert_eq!(stream::next(from, step), want, "{from:?} on {step:?}");
        }
    }
    // Who may send: exactly the states with a send edge for H or ES.
    for state in STATES {
        let by_table = stream::next(state, SendEnd).is_some() || (state == ReservedLocal);
        assert_eq!(stream::sends(state), by_table, "{state:?}");
        let by_table = stream::next(state, RecvEnd).is_some() || (state == ReservedRemote);
        assert_eq!(stream::receives(state), by_table, "{state:?}");
    }
}
