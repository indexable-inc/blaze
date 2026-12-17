//! Loopback client <-> server tests for `blaze-quic`:
//! - RFC 9000 VarInt & TransportParams codecs
//! - Full post-quantum `X25519MLKEM768` TLS 1.3 QUIC handshake
//! - Bidirectional & unidirectional stream multiplexing + flow control + `StreamEvent::Finished`
//! - RFC 9221 unreliable `DATAGRAM` framing
//! - RFC 9001 0-RTT session ticket issuance, acceptance, and fresh-server refusal
//! - RFC 9002 packet loss recovery & PTO retransmission
//! - `CONNECTION_CLOSE` and idle timeout

use core::net::{IpAddr, Ipv4Addr, SocketAddr};
use core::time::Duration;

use blaze_own::{Alloc, Arc, SharedAlloc, cap::Vec, testing::heap};
use blaze_pqc::nist_ecc::{P256SigningKey, p256_scalar_from_random};
use blaze_tls::{
    CertVerifier, OwnedPublicKey, QuicTicketData, ServerName, TlsClientConfig,
    TlsServerConfig, X509Error, parse_certificate,
};

use crate::{
    Buffer, ClientConfig, Connection, ConnectionError, DatagramEvent, Dir, Endpoint, EndpointConfig, Event,
    ReadError, ServerConfig, StreamEvent, TransportConfig, TransportParams, VARINT_MAX, VarInt,
    must_err, must_ok, must_some,
};

const SERVER_ADDR: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 4433);
const CLIENT_ADDR: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 50_000);
const NOW_UNIX_S: u64 = 1_780_000_000;

fn alloc() -> SharedAlloc<'static> {
    heap().shared()
}

struct PinVerifier {
    pin: [u8; 32],
}

impl CertVerifier for PinVerifier {
    fn verify_server_cert(
        &self,
        leaf_der: &[u8],
        _intermediate_ders: &[&[u8]],
        _server_name: &ServerName,
        _now_unix_secs: u64,
    ) -> Result<OwnedPublicKey, X509Error> {
        if blaze_sha256::digest(leaf_der) != self.pin {
            return Err(X509Error::UnknownIssuer);
        }
        let parsed = parse_certificate(leaf_der)?;
        OwnedPublicKey::from_borrowed(parsed.public_key)
    }
}

fn der_tlv(tag: u8, body: &[u8]) -> Vec<u8> using alloc: Alloc<'_> {
    let mut out = Vec::with_capacity(body.len() + 4);
    out.push(tag);
    if let Ok(len) = u8::try_from(body.len()) {
        if len >= 0x80 {
            out.push(0x81);
        }
        out.push(len);
    } else {
        out.push(0x82);
        let len = must_ok(u16::try_from(body.len()), "test DER body fits two length octets");
        out.extend_from_slice(&len.to_be_bytes());
    }
    out.extend_from_slice(body);
    out
}

fn der_seq(parts: &[&[u8]]) -> Vec<u8> using alloc: Alloc<'_> {
    let mut body = Vec::new();
    for p in parts {
        body.extend_from_slice(p);
    }
    der_tlv(0x30, &body)
}

fn der_bit_string(bytes: &[u8]) -> Vec<u8> using alloc: Alloc<'_> {
    let mut body = Vec::with_capacity(bytes.len() + 1);
    body.push(0x00);
    body.extend_from_slice(bytes);
    der_tlv(0x03, &body)
}

fn make_test_identity(seed_byte: u8) -> (Vec<u8>, [u8; 67], [u8; 32]) using alloc: Alloc<'_> {
    let scalar = p256_scalar_from_random([seed_byte; 32]);
    let key = must_ok(P256SigningKey::from_scalar_be(&scalar), "valid P-256 scalar");
    let alg = &[0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];
    let localhost = der_tlv(0x0c, b"localhost");
    let name = der_seq(&[&[0x06, 0x03, 0x55, 0x04, 0x03], &localhost]);
    let rdn = der_tlv(0x31, &name);
    let cn = der_seq(&[&rdn]);
    // 2025-01-01 .. 2028-01-01
    let start = der_tlv(0x17, b"250101000000Z");
    let end = der_tlv(0x17, b"280101000000Z");
    let validity = der_seq(&[&start, &end]);
    let spki_alg = der_seq(&[
        &[0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01],
        &[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07],
    ]);
    let public_key = der_bit_string(key.public_key_uncompressed());
    let spki = der_seq(&[&spki_alg, &public_key]);
    let dns = der_tlv(0x82, b"localhost");
    let san_val = der_seq(&[&dns]);
    let octets = der_tlv(0x04, &san_val);
    let san_ext = der_seq(&[&[0x06, 0x03, 0x55, 0x1d, 0x11], &octets]);
    let extensions = der_seq(&[&san_ext]);
    let exts = der_tlv(0xa3, &extensions);
    let tbs = der_seq(&[
        &[0xa0, 0x03, 0x02, 0x01, 0x02],
        &[0x02, 0x01, seed_byte.max(1)],
        alg,
        &cn,
        &validity,
        &cn,
        &spki,
        &exts,
    ]);
    let (sig, sig_len) = key.sign_sha256_der(&tbs);
    let signature = der_bit_string(must_some(sig.get(..sig_len), "valid byte range"));
    let cert_der = der_seq(&[&tbs, alg, &signature]);
    let pin = blaze_sha256::digest(&cert_der);
    (cert_der, key.to_pkcs8_der(), pin)
}

struct LoopbackPair {
    server_ep: Endpoint<'static>,
    client_ep: Endpoint<'static>,
    server_handle: Option<crate::ConnectionHandle>,
    server_conn: Option<Connection<'static>>,
    client_handle: crate::ConnectionHandle,
    client_conn: Connection<'static>,
    now: Duration,
    server_events: Buffer<'static, Event<'static>>,
    client_events: Buffer<'static, Event<'static>>,
}

impl LoopbackPair {
    fn new_with_ticket(
        ticket: Option<&QuicTicketData>,
        server_ticket_key: [u8; 32],
        cert_der: &[u8],
        key_der: &[u8],
        pin: [u8; 32],
    ) -> Self {
        let mut server_tls = must_ok(TlsServerConfig::new(cert_der, key_der), "configure server TLS");
        assert!(server_tls.alpn.push(b"h3"));
        server_tls.ticket_key = server_ticket_key;
        server_tls.accept_early_data = true;
        let server_cfg = ServerConfig::new(server_tls, TransportConfig::default());
        let server_ep = Endpoint::new(EndpointConfig::default(), Some(server_cfg), [0x11; 32], alloc());

        let mut client_tls = TlsClientConfig::new();
        assert!(client_tls.alpn.push(b"h3"));
        let verifier: Arc<dyn CertVerifier + Send + Sync, SharedAlloc<'static>> =
            Arc::new_in(PinVerifier { pin }, alloc());
        let client_cfg = ClientConfig::new(client_tls, verifier, TransportConfig::default());
        let mut client_ep = Endpoint::new(EndpointConfig::default(), None, [0x22; 32], alloc());

        let (client_handle, client_conn) = must_ok(
            client_ep.connect(
                Duration::ZERO,
                client_cfg,
                SERVER_ADDR,
                "localhost",
                ticket,
                [0x33; 64],
                NOW_UNIX_S,
            ),
            "connect client",
        );

        Self {
            server_ep,
            client_ep,
            server_handle: None,
            server_conn: None,
            client_handle,
            client_conn,
            now: Duration::ZERO,
            server_events: Buffer::new(alloc()),
            client_events: Buffer::new(alloc()),
        }
    }

    fn new() -> Self {
        with alloc = alloc().local() {
            let (cert, key, pin) = make_test_identity(7);
            Self::new_with_ticket(None, [0xaa; 32], &cert, &key, pin)
        }
    }

    fn pump(&mut self) {
        self.pump_with_network(0, false);
    }

    fn deliver_to_client(&mut self, packet: &[u8]) {
        let Some(DatagramEvent::ConnectionEvent(handle, event)) =
            self.client_ep.handle(self.now, SERVER_ADDR, packet)
        else {
            panic!("expected routed client packet");
        };
        assert_eq!(handle, self.client_handle);
        self.client_conn.handle_event(event);
    }

    fn route_to_server(&mut self, packet: &[u8]) -> Option<crate::ConnectionEvent<'static>> {
        match self.server_ep.handle(self.now, CLIENT_ADDR, packet)? {
            DatagramEvent::NewConnection(inc) => {
                let mut resp = Buffer::new(alloc());
                let (sh, sc) = must_ok(
                    self.server_ep.accept(inc, self.now, [0x44; 64], NOW_UNIX_S, &mut resp),
                    "accept incoming connection",
                );
                self.server_handle = Some(sh);
                self.server_conn = Some(sc);
                None
            }
            DatagramEvent::ConnectionEvent(handle, ev) => {
                assert_eq!(Some(handle), self.server_handle);
                Some(ev)
            }
        }
    }

    fn pump_with_network(&mut self, drop_every_n: usize, delay_early_data: bool) {
        use crate::wire::{LongPacketType, PacketHeader, inspect_packet};

        let mut delayed = None;
        let mut delivered_late = false;
        let mut pkt_counter = 0usize;
        for _ in 0..256 {
            let mut moved = false;

            // Client -> Server
            loop {
                let mut buf = Buffer::new(alloc());
                let Some(tx) = self.client_conn.poll_transmit(self.now, 1, &mut buf) else {
                    break;
                };
                buf.truncate(tx.size);
                moved = true;
                pkt_counter += 1;
                if drop_every_n > 0 && pkt_counter % drop_every_n == 0 {
                    continue;
                }
                if let Some(ev) = self.route_to_server(buf.as_slice()) {
                    let sc = must_some(self.server_conn.as_mut(), "server accepted");
                    if delay_early_data && matches!(
                        inspect_packet(buf.as_slice(), 0),
                        Ok(PacketHeader::Long { ty: LongPacketType::ZeroRtt, .. })
                    ) {
                        assert!(sc.is_handshaking());
                        assert!(delayed.replace(ev).is_none());
                        continue;
                    }
                    sc.handle_event(ev);
                    if !sc.is_handshaking() {
                        if let Some(early) = delayed.take() {
                            sc.handle_event(early);
                            delivered_late = true;
                        }
                    }
                }
            }

            // Pump server endpoint events (e.g. multi-packet PQ ClientHello 0-RTT nonce checks).
            if let (Some(sh), Some(sc)) = (self.server_handle, self.server_conn.as_mut()) {
                while let Some(ep_ev) = sc.poll_endpoint_events() {
                    moved = true;
                    if let Some(back) = self.server_ep.handle_event(sh, ep_ev) {
                        sc.handle_event(back);
                    }
                }
            }

            // Server -> Client
            if let Some(sc) = self.server_conn.as_mut() {
                loop {
                    let mut buf = Buffer::new(alloc());
                    let Some(tx) = sc.poll_transmit(self.now, 1, &mut buf) else {
                        break;
                    };
                    buf.truncate(tx.size);
                    moved = true;
                    pkt_counter += 1;
                    if drop_every_n > 0 && pkt_counter % drop_every_n == 0 {
                        continue;
                    }
                    if let Some(DatagramEvent::ConnectionEvent(_h, ev)) =
                        self.client_ep.handle(self.now, SERVER_ADDR, buf.as_slice())
                    {
                        self.client_conn.handle_event(ev);
                    }
                }
            }

            while let Some(ep_ev) = self.client_conn.poll_endpoint_events() {
                moved = true;
                if let Some(back) = self.client_ep.handle_event(self.client_handle, ep_ev) {
                    self.client_conn.handle_event(back);
                }
            }

            while let Some(ev) = self.client_conn.poll() {
                assert!(self.client_events.try_push(ev).is_ok());
            }
            if let Some(sc) = self.server_conn.as_mut() {
                while let Some(ev) = sc.poll() {
                    assert!(self.server_events.try_push(ev).is_ok());
                }
            }
            if !moved {
                break;
            }
        }
        assert_eq!(delivered_late, delay_early_data);
    }

    fn advance(&mut self, delta: Duration) {
        self.now += delta;
        self.client_conn.handle_timeout(self.now);
        if let Some(sc) = self.server_conn.as_mut() {
            sc.handle_timeout(self.now);
        }
        self.pump();
    }
}

#[test]
fn varint_roundtrip_all_widths() {
    let cases = [
        (0u64, 1usize),
        (63, 1),
        (64, 2),
        (16_383, 2),
        (16_384, 4),
        (1_073_741_823, 4),
        (1_073_741_824, 8),
        (VARINT_MAX, 8),
    ];
    for (val, expected_len) in cases {
        let vi = must_ok(VarInt::from_u64(val), "valid QUIC varint");
        assert_eq!(vi.encoded_len(), expected_len);
        let mut buf = [0u8; 8];
        let written = must_some(vi.encode(&mut buf), "encoding fits");
        assert_eq!(written, expected_len);
        for end in 0..written {
            let prefix = must_some(buf.get_mut(..end), "short varint prefix");
            assert!(VarInt::decode(prefix).is_none());
            assert!(vi.encode(prefix).is_none());
        }
        let encoded = must_some(buf.get(..written), "encoded varint");
        let (decoded, used) = must_some(VarInt::decode(encoded), "decode varint");
        assert_eq!(decoded.into_inner(), val);
        assert_eq!(used, expected_len);
    }
    assert!(VarInt::from_u64(VARINT_MAX + 1).is_err());
}

#[test]
fn failed_frame_writes_preserve_prior_output() {
    let mut bytes = Buffer::new(alloc());
    assert_eq!(crate::wire::put_varint(&mut bytes, 1), Ok(()));
    // The highest ACK range fits, but the next range overlaps it.
    let invalid = crate::TransportErrorCode::FRAME_ENCODING_ERROR;
    assert_eq!(bytes.put_ack(&[(2, 4), (4, 6)], 0), Err(invalid.into()));
    assert_eq!(bytes.put_max_data(VARINT_MAX + 1), Err(invalid.into()));
    assert_eq!(bytes.as_slice(), &[1]);
}

#[test]
fn packet_number_window_and_exhaustion() {
    use crate::wire::decode_packet_number;

    assert_eq!(decode_packet_number(None, 255, 8), 255);
    assert_eq!(decode_packet_number(Some(127), 0, 8), 256);
    assert_eq!(decode_packet_number(Some(255), 128, 8), 384);
    assert_eq!(decode_packet_number(Some(255), 129, 8), 129);
    assert_eq!(decode_packet_number(Some(VARINT_MAX), 255, 8), VARINT_MAX);
    assert_eq!(decode_packet_number(Some(VARINT_MAX), 0, 8), VARINT_MAX + 1);
    assert_eq!(decode_packet_number(None, 256, 8), VARINT_MAX + 1);
    assert_eq!(decode_packet_number(None, 0, 64), VARINT_MAX + 1);
}

#[test]
fn frame_bounds_and_ack_underflow() {
    use crate::wire::{decode_frame, inspect_packet};

    assert!(inspect_packet(&[0x40], usize::MAX - 1).is_err());
    assert!(decode_frame(&[0x40, 1], alloc()).is_err());
    assert!(decode_frame(&[0x10, 0x40, 1], alloc()).is_ok());
    assert!(decode_frame(&[2, 0, 0, 0, 1], alloc()).is_err());
    assert!(decode_frame(&[2, 2, 0, 1, 0, 1, 0], alloc()).is_err());
    assert!(decode_frame(&[2, 2, 0, 1, 0, 0, 1], alloc()).is_err());
    assert!(decode_frame(&[2, 2, 0, 1, 0, 0, 0], alloc()).is_ok());
    let mut crypto = [0xff; 11];
    *must_some(crypto.first_mut(), "first byte") = 6;
    *must_some(crypto.get_mut(9), "valid mutable range") = 1;
    assert!(decode_frame(&crypto, alloc()).is_err());
    let mut stream = [0xff; 11];
    *must_some(stream.first_mut(), "first byte") = 0x0c;
    *must_some(stream.get_mut(1), "valid mutable range") = 0;
    assert!(decode_frame(&stream, alloc()).is_err());
}

#[test]
fn ack_receive_budget_tracks_available_wire_bytes() {
    use crate::wire::{FRAME_ACK, FRAME_ACK_ECN, Frame, decode_frame, put_varint};

    for ty in [FRAME_ACK, FRAME_ACK_ECN] {
        for extra in [1023u64, 1024] {
            let mut bytes = Buffer::new(alloc());
            for field in [ty, 2048, 0, extra, 0] {
                must_ok(put_varint(&mut bytes, field), "encode ACK field");
            }
            for _ in 0..extra {
                must_ok(bytes.try_extend_from_slice(&[0, 0]), "append bytes");
            }
            if ty == FRAME_ACK_ECN {
                must_ok(bytes.try_extend_from_slice(&[0, 0, 0]), "append bytes");
            }
            let (Frame::Ack(ack), used) = must_ok(decode_frame(bytes.as_slice(), alloc()), "decode frame")
            else { panic!("expected ACK") };
            assert_eq!(ack.ranges.len(), must_ok(usize::try_from(extra), "range count") + 1);
            assert_eq!(used, bytes.len());
            let (_, truncated) = must_some(bytes.as_slice().split_last(), "nonempty frame");
            let error = must_err(decode_frame(truncated, alloc()), "truncated ACK");
            assert_eq!(error, crate::TransportErrorCode::FRAME_ENCODING_ERROR);
        }
    }
}

#[test]
fn debug_redacts_new_token_buffers_and_ticket_nonces() {
    use core::fmt::{self, Write};

    struct Output<'a>(&'a mut Vec<u8>);
    impl Write for Output<'_> {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            with alloc = alloc().local() { self.0.try_extend_from_slice(s.as_bytes()).map_err(|_| fmt::Error) }
        }
    }
    with alloc = alloc().local() {
        let mut out = Vec::new();
        let (frame, _) = must_ok(crate::wire::decode_frame(&[7, 3, 11, 22, 33], self::alloc()), "decode frame");
        must_ok(write!(Output(&mut out), "{frame:?}"), "format frame");
        assert_eq!(out.as_slice(), b"NewToken([REDACTED])");

        let render = |byte: u8, dst: &mut Vec<u8>| {
            let mut bytes = Buffer::new(self::alloc());
            must_ok(bytes.try_extend_from_slice(&[byte; 8]), "append bytes");
            let event = crate::EndpointEvent::CheckTicketNonce([byte; 8]);
            must_ok(write!(Output(dst), "{bytes:?} {event:?}"), "format bytes and event");
        };
        let mut first = Vec::new();
        let mut second = Vec::new();
        render(11, &mut first);
        render(22, &mut second);
        assert_eq!(first.as_slice(), second.as_slice());
    }
}

#[test]
fn version_negotiation_requires_whole_versions_and_bounded_cids() {
    use crate::wire::inspect_packet;

    let packet = [0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
    for end in 7..packet.len() {
        assert!(inspect_packet(must_some(packet.get(..end), "packet prefix"), 0).is_err());
    }
    assert!(inspect_packet(&packet, 0).is_ok());
    let mut long_cid = [0u8; 32];
    *must_some(long_cid.first_mut(), "first byte") = 0x80;
    *must_some(long_cid.get_mut(5), "valid mutable range") = 21;
    *must_some(long_cid.last_mut(), "last byte") = 2;
    assert!(inspect_packet(&long_cid, 0).is_err());
}

#[test]
fn version_negotiation_requires_an_initial_and_no_v1_echo() {
    use crate::wire::{PacketHeader, inspect_packet};

    // Read the deterministic IDs without advancing the client under test.
    let mut initial = Buffer::new(alloc());
    let (original, local) = {
        let mut reference = LoopbackPair::new();
        let tx = must_some(reference.client_conn.poll_transmit(reference.now, 1, &mut initial), "outgoing packet");
        initial.truncate(tx.size);
        let PacketHeader::Long { dcid, scid, .. } = must_ok(inspect_packet(initial.as_slice(), 0), "inspect header")
        else { panic!("expected Initial") };
        (dcid, scid)
    };
    with alloc = alloc().local() {
        let mut vn = Vec::from_slice(&[0x80, 0, 0, 0, 0]);
        for cid in [local, original] {
            vn.push(must_ok(u8::try_from(cid.len()), "value fits byte"));
            vn.extend_from_slice(cid.as_bytes());
        }
        vn.extend_from_slice(&2u32.to_be_bytes());
        let mut pair = LoopbackPair::new();
        pair.deliver_to_client(&vn);
        assert!(!pair.client_conn.is_closed());

        initial.clear();
        assert!(pair.client_conn.poll_transmit(pair.now, 1, &mut initial).is_some());
        let without_echo = vn.len();
        vn.extend_from_slice(&crate::QUIC_VERSION_1.to_be_bytes());
        pair.deliver_to_client(&vn);
        assert!(!pair.client_conn.is_closed());
        pair.deliver_to_client(must_some(vn.as_slice().get(..without_echo), "valid byte range"));
        assert!(pair.client_conn.is_drained());
    }
}

#[test]
fn transport_parameters_reject_duplicate_ids_and_invalid_limits() {
    assert!(TransportParams::decode(&[4, 1, 0, 4, 1, 1]).is_err());
    assert!(TransportParams::decode(&[0x21, 0, 0x40, 0x21, 0]).is_err());
    assert!(TransportParams::decode(&[0x0e, 1, 1]).is_err());
    assert!(TransportParams::decode(&[0x0e, 1, 2]).is_ok());
    assert!(TransportParams::decode_for_peer(&[0, 0], crate::Side::Server, None).is_err());
    assert!(TransportParams::decode_for_peer(&[0x10, 0], crate::Side::Client, None).is_err());
}

#[test]
fn transport_params_roundtrip() {
    let cfg = TransportConfig::default();
    let scid = must_some(crate::ConnectionId::from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]), "valid CID");
    let orig = must_some(crate::ConnectionId::from_slice(&[9, 8, 7, 6, 5, 4, 3, 2]), "valid CID");
    let tp = TransportParams::from_config(&cfg, scid, Some(orig), 1200);
    let mut buf = [0u8; 256];
    let n = must_some(tp.encode(&mut buf), "encoding fits");
    let encoded = must_some(buf.get(..n), "encoded parameters");
    let decoded = must_ok(TransportParams::decode(encoded), "decode parameters");
    assert_eq!(decoded.orig_dcid, Some(orig));
    assert_eq!(decoded.initial_scid, Some(scid));
    assert_eq!(decoded.initial_max_data, cfg.initial_max_data);
    assert_eq!(decoded.initial_max_streams_bidi, cfg.initial_max_streams_bidi);
    assert_eq!(decoded.max_datagram_frame_size, cfg.max_datagram_frame_size);
}

#[test]
fn failed_authentication_does_not_consume_datagram_packet_number() {
    let mut pair = LoopbackPair::new();
    pair.pump();
    must_ok(pair.client_conn.datagrams().send(b"once"), "send datagram");
    let mut packet = Buffer::new(alloc());
    let tx = must_some(pair.client_conn.poll_transmit(pair.now, 1, &mut packet), "outgoing packet");
    packet.truncate(tx.size);
    let server = must_some(pair.server_conn.as_mut(), "server accepted");
    // Corrupt the tag, restore it, then replay the authenticated packet.
    for (mask, deliver) in [(1u8, false), (1, true), (0, false)] {
        *must_some(packet.as_mut_slice().last_mut(), "last byte") ^= mask;
        let Some(DatagramEvent::ConnectionEvent(_, event)) =
            pair.server_ep.handle(pair.now, CLIENT_ADDR, packet.as_slice())
        else {
            panic!("expected routed short packet");
        };
        server.handle_event(event);
        let received = server.datagrams().pop_received();
        if deliver {
            assert_eq!(must_some(received, "authenticated datagram").as_slice(), b"once");
        } else {
            assert!(received.is_none());
        }
    }
    assert!(server.datagrams().pop_received().is_none());
}

#[test]
fn closing_before_server_flight_sends_one_datagram_per_level() {
    use crate::wire::{LongPacketType, PacketHeader, inspect_packet};

    let mut pair = LoopbackPair::new();
    let mut buf = Buffer::new(alloc());
    while let Some(tx) = pair.client_conn.poll_transmit(pair.now, 1, &mut buf) {
        if let Some(ev) = pair.route_to_server(must_some(buf.as_slice().get(..tx.size), "valid byte range")) {
            must_some(pair.server_conn.as_mut(), "server accepted").handle_event(ev);
        }
        buf.clear();
    }

    let server = must_some(pair.server_conn.as_mut(), "server accepted");
    assert!(server.is_handshaking());
    server.close(pair.now, VarInt::from_u32(42), b"bye");
    assert!(server.poll_transmit(pair.now, 0, &mut buf).is_none());
    assert!(buf.is_empty());
    for expected in [Some(LongPacketType::Initial), Some(LongPacketType::Handshake), None] {
        let start = buf.len();
        let tx = must_some(server.poll_transmit(pair.now, 1, &mut buf), "outgoing packet");
        let packet = must_some(buf.as_slice().get(start..), "valid byte range");
        assert_eq!(tx.size, packet.len());
        assert!(tx.size <= 1200);
        let (level, end) = match must_ok(inspect_packet(packet, crate::DEFAULT_CID_LEN), "inspect header") {
            PacketHeader::Long { ty, packet_end, .. } => (Some(ty), packet_end),
            PacketHeader::Short { packet_end, .. } => (None, packet_end),
        };
        assert_eq!(level, expected);
        assert_eq!(end, tx.size);
    }
    assert!(server.poll_transmit(pair.now, 1, &mut buf).is_none());
}

#[test]
fn loopback_handshake_streams_datagrams_and_close() {
    let mut pair = LoopbackPair::new();
    pair.pump();

    assert!(!pair.client_conn.is_handshaking(), "client connected");
    let server_conn = must_some(pair.server_conn.as_mut(), "server accepted");
    assert!(!server_conn.is_handshaking(), "server connected");

    // 1. Bidirectional stream echo (multi-packet 8 KiB payload).
    let sid = must_some(pair.client_conn.streams().open(Dir::Bi), "open bi stream");
    let payload: [u8; 8192] = core::array::from_fn(|i| {
        let [byte, ..] = (i * 13 + 5).to_le_bytes();
        byte
    });
    let mut off = 0;
    while off < payload.len() {
        let remaining = must_some(payload.get(off..), "remaining payload");
        off += must_ok(pair.client_conn.send_stream(sid).write(remaining), "write stream");
    }
    must_ok(pair.client_conn.send_stream(sid).finish(), "finish stream");
    pair.pump();
    pair.advance(Duration::from_millis(30));

    let sc = must_some(pair.server_conn.as_mut(), "server accepted");
    let accepted = must_some(sc.streams().accept(Dir::Bi), "server accepts stream");
    assert_eq!(accepted, sid);

    with alloc = alloc().local() {
        let mut received = Vec::new();
        let mut got_fin = false;
        {
            let mut rs = sc.recv_stream(accepted);
            let mut chunks = must_ok(rs.read(true), "read stream");
            loop {
                match chunks.next(4096) {
                    Ok(Some(c)) => received.extend_from_slice(c.bytes.as_slice()),
                    Ok(None) => {
                        got_fin = true;
                        break;
                    }
                    Err(ReadError::Blocked) => break,
                    Err(e @ ReadError::Reset(_)) => panic!("unexpected read error: {e:?}"),
                }
            }
            let _ = chunks.finalize();
        }
        assert_eq!(received.as_slice(), payload.as_slice());
        assert!(got_fin);
    }
    assert!(
        pair.client_events
            .as_slice()
            .iter()
            .any(|e| matches!(e, Event::Stream(StreamEvent::Finished { id }) if *id == sid)),
        "client received StreamEvent::Finished after server ACK"
    );

    // 2. Unreliable RFC 9221 DATAGRAM frame.
    must_ok(pair.client_conn.datagrams().send(b"hello-webtransport-dgram"), "send datagram");
    pair.pump();
    let server = must_some(pair.server_conn.as_mut(), "server accepted");
    let dgram = must_some(server.datagrams().pop_received(), "datagram received");
    assert_eq!(dgram.as_slice(), b"hello-webtransport-dgram");

    // 3. Application CONNECTION_CLOSE.
    pair.client_conn.close(pair.now, VarInt::from_u32(0x100), b"done");
    pair.pump();
    assert!(
        pair.server_events.as_slice().iter().any(|e| matches!(
            e,
            Event::ConnectionLost { reason: ConnectionError::ApplicationClosed(c) }
            if c.error_code.into_inner() == 0x100 && c.reason.as_bytes() == b"done"
        )),
        "server observed application close"
    );
}

#[test]
fn zero_rtt_ticket_acceptance_and_fresh_server_refusal() {
    with alloc = alloc().local() {
        let (cert, key, pin) = make_test_identity(11);
        let ticket_key = [0xbb; 32];

        // First connection obtains a session ticket.
        let mut first = LoopbackPair::new_with_ticket(None, ticket_key, &cert, &key, pin);
        first.pump();
        let ticket = first
            .client_events
            .as_slice()
            .iter()
            .find_map(|e| match e {
                Event::Ticket(t) => Some(t.data().clone_ticket()),
                Event::HandshakeDataReady
                | Event::Connected
                | Event::ConnectionLost { .. }
                | Event::Stream(_)
                | Event::DatagramReceived
                | Event::DatagramsUnblocked => None,
            });
        let ticket = must_some(ticket, "server emitted NewSessionTicket");

        // Second connection to SAME server key: 0-RTT accepted and early stream bytes arrive once!
        let mut resumed = LoopbackPair::new_with_ticket(Some(&ticket), ticket_key, &cert, &key, pin);
        assert!(resumed.client_conn.has_0rtt());
        let early_sid = must_some(resumed.client_conn.streams().open(Dir::Bi), "0-RTT stream open");
        must_ok(resumed.client_conn.send_stream(early_sid).write(b"early-get"), "write stream");
        must_ok(resumed.client_conn.send_stream(early_sid).finish(), "finish stream");
        // Let client Finished overtake the original-DCID 0-RTT packet.
        resumed.pump_with_network(0, true);
        assert!(resumed.client_conn.accepted_0rtt(), "same server accepted 0-RTT");
        assert!(must_some(resumed.server_conn.as_ref(), "server accepted").accepted_0rtt());
        let sc = must_some(resumed.server_conn.as_mut(), "server accepted");
        let got_sid = must_some(sc.streams().accept(Dir::Bi), "server accepted 0-RTT stream");
        assert_eq!(got_sid, early_sid);
        let mut early_buf = Vec::new();
        {
            let mut rs = sc.recv_stream(got_sid);
            let mut chunks = must_ok(rs.read(true), "read stream");
            while let Ok(Some(c)) = chunks.next(256) {
                early_buf.extend_from_slice(c.bytes.as_slice());
            }
            let _ = chunks.finalize();
        }
        assert_eq!(early_buf.as_slice(), b"early-get");
        assert!(sc.streams().accept(Dir::Bi).is_none(), "early stream delivered exactly once");

        // Third connection to FRESH server with DIFFERENT ticket_key: 0-RTT refused cleanly & 1-RTT resend succeeds!
        let mut refused = LoopbackPair::new_with_ticket(Some(&ticket), [0xcc; 32], &cert, &key, pin);
        assert!(refused.client_conn.has_0rtt());
        let early_sid2 = must_some(refused.client_conn.streams().open(Dir::Bi), "0-RTT stream open");
        must_ok(refused.client_conn.send_stream(early_sid2).write(b"early-get"), "write stream");
        must_ok(refused.client_conn.send_stream(early_sid2).finish(), "finish stream");
        refused.pump();
        assert!(!refused.client_conn.is_handshaking());
        assert!(!refused.client_conn.accepted_0rtt(), "fresh server refused 0-RTT");
        let server = must_some(refused.server_conn.as_mut(), "server accepted");
        assert!(!server.accepted_0rtt());
        assert!(
            server.streams().accept(Dir::Bi).is_none(),
            "rejected 0-RTT data was not delivered"
        );
        // Client stream IDs rolled back cleanly to 0; resending on 1-RTT delivers exact bytes.
        let retry_sid = must_some(refused.client_conn.streams().open(Dir::Bi), "1-RTT resend open");
        assert_eq!(retry_sid, early_sid2);
        must_ok(refused.client_conn.send_stream(retry_sid).write(b"retry-1rtt"), "write stream");
        must_ok(refused.client_conn.send_stream(retry_sid).finish(), "finish stream");
        refused.pump();
        let sc2 = must_some(refused.server_conn.as_mut(), "server accepted");
        let got_sid2 = must_some(sc2.streams().accept(Dir::Bi), "server accepted 1-RTT resend stream");
        let mut retry_buf = Vec::new();
        {
            let mut rs = sc2.recv_stream(got_sid2);
            let mut chunks = must_ok(rs.read(true), "read stream");
            while let Ok(Some(c)) = chunks.next(256) {
                retry_buf.extend_from_slice(c.bytes.as_slice());
            }
            let _ = chunks.finalize();
        }
        assert_eq!(retry_buf.as_slice(), b"retry-1rtt");
    }
}

#[test]
fn loss_recovery_delivers_stream_under_packet_drops() {
    let mut pair = LoopbackPair::new();
    pair.pump();

    let sid = must_some(pair.client_conn.streams().open(Dir::Uni), "open uni stream");
    let data: [u8; 12000] = core::array::from_fn(|i| {
        let [byte, ..] = (i * 7).to_le_bytes();
        byte
    });
    must_ok(pair.client_conn.send_stream(sid).write(&data), "write stream");
    must_ok(pair.client_conn.send_stream(sid).finish(), "finish stream");

    // Drop every 3rd packet initially, then advance timers to trigger loss/PTO recovery.
    pair.pump_with_network(3, false);
    for _ in 0..8 {
        pair.advance(Duration::from_millis(400));
    }

    let sc = must_some(pair.server_conn.as_mut(), "server accepted");
    let accepted = must_some(sc.streams().accept(Dir::Uni), "server accepted uni stream");
    with alloc = alloc().local() {
        let mut got = Vec::new();
        let mut fin = false;
        {
            let mut rs = sc.recv_stream(accepted);
            let mut chunks = must_ok(rs.read(true), "read stream");
            loop {
                match chunks.next(4096) {
                    Ok(Some(c)) => got.extend_from_slice(c.bytes.as_slice()),
                    Ok(None) => {
                        fin = true;
                        break;
                    }
                    Err(ReadError::Blocked) => break,
                    Err(e @ ReadError::Reset(_)) => panic!("{e:?}"),
                }
            }
            let _ = chunks.finalize();
        }
        assert_eq!(got.as_slice(), data.as_slice());
        assert!(fin);
    }
}

#[test]
fn initial_padding_and_exhausted_clock() {
    let mut pair = LoopbackPair::new();
    let mut packet = Buffer::new(alloc());
    assert!(pair.client_conn.poll_transmit(pair.now, 0, &mut packet).is_none());
    assert!(packet.is_empty());
    let tx = must_some(pair.client_conn.poll_transmit(pair.now, 1, &mut packet), "outgoing packet");
    assert_eq!(tx.size, 1200);
    let short = must_some(packet.as_slice().get(..1199), "undersized Initial");
    assert!(pair.server_ep.handle(pair.now, CLIENT_ADDR, short).is_none());
    pair.client_conn.close(Duration::MAX, VarInt::ZERO, b"done");
    assert_eq!(pair.client_conn.poll_timeout(), Some(Duration::MAX));
    pair.client_conn.handle_timeout(Duration::MAX);
    assert!(pair.client_conn.is_drained());
}

fn retry_packet(odcid: &[u8], dcid: &[u8], scid: &[u8], token: &[u8]) -> Vec<u8> using alloc: Alloc<'_> {
    let mut packet = Vec::from_slice(&[0xff, 0, 0, 0, 1]);
    for cid in [dcid, scid] {
        packet.push(must_ok(u8::try_from(cid.len()), "value fits byte"));
        packet.extend_from_slice(cid);
    }
    packet.extend_from_slice(token);
    let tag = must_some(blaze_tls::compute_quic_retry_integrity_tag(odcid, &packet), "Retry tag");
    packet.extend_from_slice(&tag);
    packet
}

#[test]
fn retry_rfc9001_appendix_a4() {
    use crate::wire::{LongPacketType, PacketHeader, inspect_packet};

    let odcid = 0x8394_c8f0_3e51_5708u64.to_be_bytes();
    let source = 0xf067_a550_2a42_62b5u64.to_be_bytes();
    with alloc = alloc().local() {
        let packet = retry_packet(&odcid, &[], &source, b"token");
        assert_eq!(packet.as_slice(), &[
            0xff, 0, 0, 0, 1, 0, 8, 0xf0, 0x67, 0xa5, 0x50, 0x2a, 0x42, 0x62, 0xb5,
            0x74, 0x6f, 0x6b, 0x65, 0x6e, 0x04, 0xa2, 0x65, 0xba, 0x2e, 0xff, 0x4d,
            0x82, 0x90, 0x58, 0xfb, 0x3f, 0x0f, 0x24, 0x96, 0xba,
        ]);
        let PacketHeader::Long { ty: LongPacketType::Retry, scid, pn_offset, packet_end, .. } =
            must_ok(inspect_packet(&packet, 0), "inspect header")
        else {
            panic!("expected Retry");
        };
        assert_eq!(scid.as_bytes(), &source);
        let tag_offset = must_some(packet_end.checked_sub(16), "packet includes tag");
        let aad_packet = must_some(packet.as_slice().get(..tag_offset), "valid byte range");
        let tag = must_some(packet.as_slice().get(tag_offset..), "valid byte range");
        assert_eq!(must_some(aad_packet.get(pn_offset..), "Retry token"), b"token");
        assert!(blaze_tls::verify_quic_retry_integrity_tag(&odcid, aad_packet, tag));
        let empty = retry_packet(&odcid, &[], &source, b"");
        assert!(inspect_packet(&empty, 0).is_err());
    }
}

#[test]
fn only_first_authenticated_retry_rekeys_and_replays_client_hello() {
    use crate::wire::{
        Frame, LongPacketType, PacketHeader, decode_frame, initial_token, inspect_packet,
        unprotect_and_open,
    };

    let mut pair = LoopbackPair::new();
    let mut packet = Buffer::new(alloc());
    with alloc = alloc().local() {
        let mut hello = Vec::new();
        let mut next_pn = 0;
        let mut ids = None;
        let retry_scid = b"retrycid";
        for token in [b"".as_slice(), b"token".as_slice()] {
            let mut flight = Vec::new();
            loop {
                packet.clear();
                let Some(tx) = pair.client_conn.poll_transmit(pair.now, 1, &mut packet) else {
                    break;
                };
                packet.truncate(tx.size);
                let PacketHeader::Long { ty: LongPacketType::Initial, dcid, scid, pn_offset, .. } =
                    must_ok(inspect_packet(packet.as_slice(), 0), "inspect header")
                else {
                    panic!("expected Initial");
                };
                let (original, local) = *ids.get_or_insert((dcid, scid));
                assert_eq!(scid, local);
                if token.is_empty() {
                    assert_eq!(dcid, original);
                } else {
                    assert_eq!(dcid.as_bytes(), retry_scid);
                }
                assert_eq!(must_ok(initial_token(packet.as_slice()), "Initial token"), token);
                let keys = blaze_tls::derive_initial_keys(dcid.as_bytes(), false);
                let opened = must_ok(unprotect_and_open(packet.as_mut_slice(), pn_offset, true, None, &keys.remote), "open Initial");
                assert_eq!(opened.pn, next_pn);
                next_pn += 1;
                let payload = must_some(packet.as_slice().get(opened.payload_start..opened.payload_end), "valid byte range");
                let (Frame::Crypto { offset, data }, _) = must_ok(decode_frame(payload, self::alloc()), "decode frame") else {
                    panic!("expected ClientHello CRYPTO");
                };
                assert_eq!(offset, must_ok(u64::try_from(flight.len()), "flight length"));
                flight.extend_from_slice(data);
            }
            assert!(!flight.is_empty());
            if !token.is_empty() {
                assert_eq!(flight.as_slice(), hello.as_slice());
                // An exact replay after the second flight must not rewind CRYPTO either.
                let (original, local) = must_some(ids, "Initial CIDs");
                let replay = retry_packet(original.as_bytes(), local.as_bytes(), retry_scid, token);
                pair.deliver_to_client(&replay);
                assert!(pair.client_conn.poll_transmit(pair.now, 1, &mut packet).is_none());
                break;
            }
            blaze_own::swap_linear(&mut hello, &mut flight);
            let (original, local) = must_some(ids, "Initial CIDs");
            let odcid = original.as_bytes();
            let dcid = local.as_bytes();
            let mut forged = retry_packet(odcid, dcid, retry_scid, b"forged");
            *must_some(forged.last_mut(), "last byte") ^= 1;
            let mut modified = retry_packet(odcid, dcid, retry_scid, b"modified");
            *must_some(modified.first_mut(), "first byte") ^= 1; // Even the unused Retry bits are covered by the tag.
            pair.deliver_to_client(&forged);
            pair.deliver_to_client(&modified);
            for (original_id, source_id, payload) in [
                (b"wrongcid".as_slice(), retry_scid.as_slice(), b"wrong".as_slice()),
                (odcid, odcid, b"same".as_slice()),
                (odcid, retry_scid.as_slice(), b"token".as_slice()),
                (odcid, b"othercid".as_slice(), b"second".as_slice()),
            ] {
                let bytes = retry_packet(original_id, dcid, source_id, payload);
                pair.deliver_to_client(&bytes);
            }
        }
    }
}

#[test]
fn authenticated_server_initial_precludes_retry_even_with_matching_scid() {
    use crate::wire::{
        FRAME_PING, Frame, LongPacketType, PacketHeader, decode_frame, initial_token,
        inspect_packet, unprotect_and_open, write_long_packet,
    };

    let mut pair = LoopbackPair::new();
    let mut packet = Buffer::new(alloc());
    must_some(pair.client_conn.poll_transmit(pair.now, 1, &mut packet), "outgoing packet");
    let PacketHeader::Long { dcid: original, scid: local, .. } = must_ok(inspect_packet(packet.as_slice(), 0), "inspect header")
    else {
        panic!("expected client Initial");
    };
    let server = must_some(crate::ConnectionId::from_slice(b"serverid"), "valid CID");
    let keys = blaze_tls::derive_initial_keys(original.as_bytes(), false);
    packet.clear();
    assert_eq!(write_long_packet(
        LongPacketType::Initial, &local, &server, 0, &[must_ok(u8::try_from(FRAME_PING), "PING")], 1200,
        &keys.local, &mut packet,
    ), Ok(()));
    pair.deliver_to_client(packet.as_slice());
    with alloc = alloc().local() {
        let retry = retry_packet(original.as_bytes(), local.as_bytes(), server.as_bytes(), b"late");
        pair.deliver_to_client(&retry);
    }

    // The PING must be ACKed with the original keys and no Retry token.
    packet.clear();
    must_some(pair.client_conn.poll_transmit(pair.now, 1, &mut packet), "outgoing packet");
    let PacketHeader::Long { ty: LongPacketType::Initial, dcid, pn_offset, .. } =
        must_ok(inspect_packet(packet.as_slice(), 0), "inspect header")
    else {
        panic!("expected client Initial ACK");
    };
    assert_eq!(dcid, server);
    assert!(must_ok(initial_token(packet.as_slice()), "Initial token").is_empty());
    let opened = must_ok(unprotect_and_open(packet.as_mut_slice(), pn_offset, true, None, &keys.remote), "open Initial");
    let payload = must_some(packet.as_slice().get(opened.payload_start..opened.payload_end), "valid byte range");
    assert!(matches!(decode_frame(payload, alloc()), Ok((Frame::Ack(_), _))));
}

#[test]
fn sparse_bidi_stream_opens_lower_ids_in_order() {
    let mut pair = LoopbackPair::new();
    pair.pump();
    let first = must_some(pair.client_conn.streams().open(Dir::Bi), "stream available");
    let second = must_some(pair.client_conn.streams().open(Dir::Bi), "stream available");
    must_ok(pair.client_conn.send_stream(second).finish(), "finish stream");
    pair.pump();
    let server = must_some(pair.server_conn.as_mut(), "server accepted");
    assert_eq!(server.streams().accept(Dir::Bi), Some(first));
    assert_eq!(server.streams().accept(Dir::Bi), Some(second));
    assert_eq!(server.streams().accept(Dir::Bi), None);
    assert_eq!(must_ok(server.send_stream(first).write(b"x"), "write stream"), 1);
    pair.pump();
    let mut stream = pair.client_conn.recv_stream(first);
    let mut chunks = must_ok(stream.read(true), "read stream");
    let chunk = must_some(must_ok(chunks.next(1), "read stream"), "next byte");
    assert_eq!(chunk.bytes.as_slice(), b"x");
    let _ = chunks.finalize();
}

#[test]
fn small_ordered_reads_preserve_partial_stream_and_fin() {
    let mut pair = LoopbackPair::new();
    pair.pump();
    let id = must_some(pair.client_conn.streams().open(Dir::Uni), "stream available");
    assert_eq!(must_ok(pair.client_conn.send_stream(id).write(b"abc"), "write stream"), 3);
    must_ok(pair.client_conn.send_stream(id).finish(), "finish stream");
    pair.pump();
    let server = must_some(pair.server_conn.as_mut(), "server accepted");
    assert_eq!(server.streams().accept(Dir::Uni), Some(id));
    let mut stream = server.recv_stream(id);
    let mut chunks = must_ok(stream.read(true), "read stream");
    for byte in b"abc" {
        let chunk = must_some(must_ok(chunks.next(1), "read stream"), "next byte");
        assert_eq!(chunk.bytes.as_slice(), &[*byte]);
    }
    assert!(must_ok(chunks.next(1), "read stream").is_none());
    let _ = chunks.finalize();
}
