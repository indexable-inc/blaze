//! Sans-IO QUIC [`Endpoint`] multiplexing connections over a single UDP socket.

#![blaze::sans_io]

use core::net::SocketAddr;
use core::time::Duration;

use blaze_own::{BTreeMap, BTreeSet, SharedAlloc};
use blaze_tls::{HandshakeError, QuicTicketData, TlsError, derive_initial_keys};

use crate::Buffer;
use crate::config::{ClientConfig, EndpointConfig, ServerConfig};
use crate::conn::{ClientOpen, Connection, ServerOpen};
use crate::types::{
    CloseReason, ConnectError, ConnectionError, ConnectionEvent, ConnectionHandle, ConnectionId,
    ConnectionRefused, DEFAULT_CID_LEN, DatagramEvent, EndpointEvent, Incoming, Transmit,
    TransportError, TransportErrorCode,
};
use crate::wire::{
    LongPacketType, PacketHeader, QUIC_VERSION_1, StatelessResetToken, inspect_packet,
    write_long_packet,
};

const MAX_REPLAY_NONCES: usize = 1024;
// Each live handle owns at most two routes, the local CID and the original DCID.
const MAX_ACTIVE_HANDLES: usize = 65_536;

/// Sans-IO QUIC endpoint routing inbound UDP datagrams to [`Connection`]s by Connection ID.
pub struct Endpoint<'a> {
    config: EndpointConfig,
    server_config: Option<ServerConfig>,
    cids: CidSequence,
    next_handle: usize,
    cid_map: BTreeMap<ConnectionId, ConnectionHandle, SharedAlloc<'a>>,
    handle_cids: BTreeMap<usize, HandleRoutes, SharedAlloc<'a>>,
    reset_routes: BTreeMap<(SocketAddr, [u8; 32]), ConnectionHandle, SharedAlloc<'a>>,
    seen_ticket_nonces: BTreeSet<[u8; 8], SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
}

struct HandleRoutes {
    local: ConnectionId,
    original: Option<ConnectionId>,
    remote: SocketAddr,
    reset_key: Option<[u8; 32]>,
}

struct CidSequence {
    seed: [u8; 32],
    seq: u64,
}

impl CidSequence {
    fn next_cid(&mut self, tag: u8) -> ConnectionId {
        let mut h = blaze_sha256::Sha256::new();
        h.update(b"blaze-quic-cid-v1:");
        h.update(&[tag]);
        h.update(&self.seed);
        h.update(&self.seq.to_le_bytes());
        let digest = h.finish();
        // Start a fresh sequence under a new seed rather than repeating generated CIDs.
        if let Some(next) = self.seq.checked_add(1) {
            self.seq = next;
        } else {
            self.seed = digest;
            self.seq = 0;
        }
        ConnectionId::from_prefix(&digest, DEFAULT_CID_LEN)
    }
}

impl<'a> Endpoint<'a> {
    /// Create a new QUIC endpoint with explicit deterministic `cid_seed` (no ambient RNG).
    #[must_use]
    pub fn new(
        config: EndpointConfig,
        server_config: Option<ServerConfig>,
        cid_seed: [u8; 32],
        alloc: SharedAlloc<'a>,
    ) -> Self {
        Self {
            config,
            server_config,
            cids: CidSequence { seed: cid_seed, seq: 0 },
            next_handle: 0,
            cid_map: BTreeMap::new_in(alloc),
            handle_cids: BTreeMap::new_in(alloc),
            reset_routes: BTreeMap::new_in(alloc),
            seen_ticket_nonces: BTreeSet::new_in(alloc),
            alloc,
        }
    }

    /// Replace the server configuration used for newly accepted connections.
    pub fn set_server_config(&mut self, server_config: Option<ServerConfig>) {
        self.server_config = server_config;
    }

    fn alloc_handle(
        &mut self,
        remote: SocketAddr,
        local_cid: ConnectionId,
        orig_dcid: Option<ConnectionId>,
    ) -> Option<ConnectionHandle> {
        if self.handle_cids.len() >= MAX_ACTIVE_HANDLES
            || self.cid_map.contains_key(&local_cid)
            || orig_dcid.is_some_and(|orig| orig == local_cid || self.cid_map.contains_key(&orig))
        {
            return None;
        }
        let handle = ConnectionHandle(self.next_handle);
        let next = self.next_handle.checked_add(1)?;
        if self.cid_map.try_insert(local_cid, handle).is_err() {
            return None;
        }
        if let Some(orig) = orig_dcid {
            if self.cid_map.try_insert(orig, handle).is_err() {
                self.cid_map.remove(&local_cid);
                return None;
            }
        }
        let routes = HandleRoutes { local: local_cid, original: orig_dcid, remote, reset_key: None };
        if self.handle_cids.try_insert(handle.0, routes).is_err() {
            self.cid_map.remove(&local_cid);
            if let Some(orig) = orig_dcid {
                self.cid_map.remove(&orig);
            }
            return None;
        }
        self.next_handle = next;
        Some(handle)
    }

    fn try_consume_ticket_nonce(&mut self, nonce: [u8; 8]) -> bool {
        if self.seen_ticket_nonces.len() >= MAX_REPLAY_NONCES {
            // Replay filter full: fail closed (reject 0-RTT rather than evicting active nonces).
            return false;
        }
        matches!(self.seen_ticket_nonces.try_insert(nonce), Ok(true))
    }

    /// Initiate a new outbound client QUIC connection to `remote`.
    pub fn connect(
        &mut self,
        now: Duration,
        config: ClientConfig<'a>,
        remote: SocketAddr,
        server_name: &str,
        ticket: Option<&QuicTicketData>,
        conn_seed: [u8; 64],
        now_unix_secs: u64,
    ) -> Result<(ConnectionHandle, Connection<'a>), ConnectError> {
        let mut config = config;
        config.transport.normalize_timers().map_err(|()| {
            ConnectError::Tls(TlsError::Handshake(HandshakeError::PolicyViolation(
                "QUIC idle timeout exceeds the wire limit",
            )))
        })?;
        let local_cid = self.cids.next_cid(b'C');
        let remote_cid = self.cids.next_cid(b'D');
        let conn = Connection::new_client(
            ClientOpen {
                now,
                remote,
                local_cid,
                remote_cid,
                max_udp_payload: self.config.max_udp_payload_size.clamp(1200, 1452),
                config,
                seed: conn_seed,
                now_unix_secs,
            },
            server_name,
            ticket,
            self.alloc,
        )?;
        let handle = self.alloc_handle(remote, local_cid, None).ok_or(ConnectError::TooManyConnections)?;
        Ok((handle, conn))
    }

    /// Inspect an incoming UDP datagram from `remote` and route it to an existing connection or
    /// surface a [`DatagramEvent::NewConnection`].
    pub fn handle(
        &mut self,
        now: Duration,
        remote: SocketAddr,
        datagram: &[u8],
    ) -> Option<DatagramEvent<'a>> {
        if datagram.len() > crate::wire::MAX_UDP_PAYLOAD {
            return None;
        }
        let hdr = inspect_packet(datagram, DEFAULT_CID_LEN);
        let route = match hdr {
            Ok(PacketHeader::Long { dcid, .. } | PacketHeader::Short { dcid, .. }) => self.cid_map.get(&dcid),
            Err(()) => None,
        };
        let copy_datagram = || {
            let mut bytes = Buffer::new(self.alloc);
            match bytes.try_extend_from_slice(datagram) {
                Ok(()) => Some(bytes),
                Err(_) => None,
            }
        };
        // A reset can be too short for header protection and has a random prefix.
        // Prefer normal CID routing. Connection verifies the full token after
        // packet processing fails, so a digest hit alone never closes a connection.
        if let Some(&handle) = route.or_else(|| {
            let token = StatelessResetToken::candidate(datagram)?;
            self.reset_routes.get(&(remote, token.route_key()))
        }) {
            return Some(DatagramEvent::ConnectionEvent(
                handle,
                ConnectionEvent::Datagram {
                    now,
                    remote,
                    bytes: copy_datagram()?,
                },
            ));
        }
        // RFC 9000 §7.2 + §14.1: New connection requires QUIC v1 Initial, DCID >= 8 bytes, datagram >= 1200 bytes.
        let Ok(PacketHeader::Long {
            ty: LongPacketType::Initial, version: QUIC_VERSION_1, dcid, scid, ..
        }) = hdr else {
            return None;
        };
        if dcid.len() < 8 || datagram.len() < 1200 {
            return None;
        }
        Some(DatagramEvent::NewConnection(Incoming {
            refusal_budget: core::cell::Cell::new(Some(datagram.len().checked_mul(3)?)),
            now,
            remote,
            dcid,
            scid,
            bytes: copy_datagram()?,
        }))
    }

    /// Accept an [`Incoming`] connection using this endpoint's [`ServerConfig`].
    pub fn accept(
        &mut self,
        incoming: Incoming<'a>,
        now: Duration,
        conn_seed: [u8; 64],
        now_unix_secs: u64,
        response_out: &mut Buffer<'_, u8>,
    ) -> Result<(ConnectionHandle, Connection<'a>), ConnectionRefused> {
        if incoming.refusal_budget.get().is_none() {
            return Err(ConnectionRefused {
                cause: ConnectionError::TransportError(TransportError {
                    code: TransportErrorCode::CONNECTION_REFUSED,
                    reason: CloseReason::from_bytes(b"Initial already refused"),
                }),
                response: None,
            });
        }
        // An earlier Incoming with the same original DCID may already have been accepted.
        if self.cid_map.contains_key(&incoming.dcid) {
            return Err(ConnectionRefused {
                cause: ConnectionError::TransportError(TransportError {
                    code: TransportErrorCode::CONNECTION_REFUSED,
                    reason: CloseReason::from_bytes(b"original connection ID already routed"),
                }),
                response: None,
            });
        }
        let Some(server_cfg) = self.server_config.as_mut() else {
            let tx = self.refuse(&incoming, response_out);
            return Err(ConnectionRefused {
                cause: ConnectionError::TransportError(TransportError {
                    code: TransportErrorCode::CONNECTION_REFUSED,
                    reason: CloseReason::from_bytes(b"endpoint has no server config"),
                }),
                response: (tx.size != 0).then_some(tx),
            });
        };
        server_cfg.transport.normalize_timers().map_err(|()| ConnectionRefused {
            cause: ConnectionError::TransportError(TransportError {
                code: TransportErrorCode::INTERNAL_ERROR,
                reason: CloseReason::from_bytes(b"QUIC idle timeout exceeds the wire limit"),
            }),
            response: None,
        })?;
        // A refusal has its own CID. Only advance the server sequence for an open.
        let local_cid = self.cids.next_cid(b'S');
        let max_udp_payload = self.config.max_udp_payload_size.clamp(1200, 1452);
        let conn_res = Connection::new_server(
            ServerOpen {
                now,
                remote: incoming.remote,
                local_cid,
                orig_dcid: incoming.dcid,
                remote_cid: incoming.scid,
                max_udp_payload,
                seed: conn_seed,
                now_unix_secs,
            },
            server_cfg,
            self.alloc,
        );
        let mut conn = match conn_res {
            Ok(c) => c,
            Err(err) => {
                let tx = self.refuse(&incoming, response_out);
                return Err(ConnectionRefused {
                    cause: ConnectionError::TransportError(TransportError {
                        code: TransportErrorCode::INTERNAL_ERROR,
                        reason: CloseReason::from_display(&err),
                    }),
                    response: (tx.size != 0).then_some(tx),
                });
            }
        };

        // Feed the Initial datagram into the new server connection immediately.
        let consumed_nonce = conn.handle_datagram_with_replay_check(
            incoming.now,
            incoming.remote,
            incoming.bytes.as_slice(),
            &|nonce| {
                self.seen_ticket_nonces.len() >= MAX_REPLAY_NONCES
                    || self.seen_ticket_nonces.contains(nonce)
            },
        );
        if !conn.has_received_authenticated_packet() {
            return Err(ConnectionRefused {
                cause: ConnectionError::TransportError(TransportError {
                    code: TransportErrorCode::PROTOCOL_VIOLATION,
                    reason: CloseReason::from_bytes(b"initial packet failed authentication"),
                }),
                response: None,
            });
        }
        if let Some(nonce) = consumed_nonce {
            if !self.try_consume_ticket_nonce(nonce) {
                return Err(ConnectionRefused {
                    cause: ConnectionError::TransportError(TransportError {
                        code: TransportErrorCode::CONNECTION_REFUSED,
                        reason: CloseReason::from_bytes(b"ticket nonce reservation failed"),
                    }),
                    response: None,
                });
            }
        }

        let handle = self.alloc_handle(incoming.remote, local_cid, Some(incoming.dcid)).ok_or_else(|| {
            // No connection or early data escaped this failed admission.
            if let Some(nonce) = consumed_nonce {
                self.seen_ticket_nonces.remove(&nonce);
            }
            ConnectionRefused {
                cause: ConnectionError::TransportError(TransportError {
                    code: TransportErrorCode::CONNECTION_REFUSED,
                    reason: CloseReason::from_bytes(b"connection ID or handle unavailable"),
                }),
                response: None,
            }
        })?;
        Ok((handle, conn))
    }

    /// Refuse an [`Incoming`] connection by emitting an Initial `CONNECTION_CLOSE(CONNECTION_REFUSED)`.
    /// A zero size means the response was already issued or could not be sent.
    pub fn refuse(
        &mut self,
        incoming: &Incoming<'a>,
        response_out: &mut Buffer<'_, u8>,
    ) -> Transmit {
        let Some(budget) = incoming.refusal_budget.get() else {
            return Transmit { destination: incoming.remote, size: 0 };
        };
        let start = response_out.len();
        let keys = derive_initial_keys(incoming.dcid.as_bytes(), false);
        let mut payload = Buffer::new(self.alloc);
        if payload.put_connection_close_transport(
            TransportErrorCode::CONNECTION_REFUSED,
            b"connection refused",
        ).is_err() {
            return Transmit { destination: incoming.remote, size: 0 };
        }
        let local_cid = self.cids.next_cid(b'R');
        if write_long_packet(
            LongPacketType::Initial,
            &incoming.scid,
            &local_cid,
            0,
            payload.as_slice(),
            0,
            &keys.local,
            response_out,
        ).is_err() {
            return Transmit { destination: incoming.remote, size: 0 };
        }
        let Some(size) = response_out.len().checked_sub(start).filter(|&n| n != 0 && n <= budget) else {
            response_out.truncate(start);
            return Transmit { destination: incoming.remote, size: 0 };
        };
        incoming.refusal_budget.set(None);
        Transmit { destination: incoming.remote, size }
    }

    /// Handle an [`EndpointEvent`] produced by a connection (CID routing cleanup & 0-RTT anti-replay).
    pub fn handle_event(
        &mut self,
        handle: ConnectionHandle,
        event: EndpointEvent,
    ) -> Option<ConnectionEvent<'a>> {
        match event {
            EndpointEvent::Drained => {
                if let Some(routes) = self.handle_cids.remove(&handle.0) {
                    self.cid_map.remove(&routes.local);
                    if let Some(orig) = routes.original {
                        self.cid_map.remove(&orig);
                    }
                    if let Some(key) = routes.reset_key {
                        self.reset_routes.remove(&(routes.remote, key));
                    }
                }
                None
            }
            EndpointEvent::StatelessResetToken(token) => {
                let routes = self.handle_cids.get_mut(&handle.0)?;
                let key = token.route_key();
                let route = (routes.remote, key);
                if routes.reset_key.is_some() || self.reset_routes.contains_key(&route)
                    || self.reset_routes.try_insert(route, handle).is_err()
                {
                    return Some(ConnectionEvent::ResetRouteFailed);
                }
                routes.reset_key = Some(key);
                None
            }
            EndpointEvent::CheckTicketNonce(nonce) => {
                let accepted = self.handle_cids.contains_key(&handle.0)
                    && self.try_consume_ticket_nonce(nonce);
                Some(ConnectionEvent::TicketNonceResult { accepted })
            }
        }
    }
}

#[test]
fn initial_refusal_spends_amplification_budget_once() {
    let alloc = blaze_own::testing::heap().shared();
    let mut endpoint = Endpoint::new(EndpointConfig::default(), None, [7; 32], alloc);
    let remote = SocketAddr::from(([127, 0, 0, 1], 4433));
    // A syntactically valid Initial envelope suffices to exercise refusal
    // before authentication. Its 18-byte header leaves 1182 packet bytes.
    let header = [0xc0, 0, 0, 0, 1, 8, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0x44, 0x9e];
    let mut packet = [0; 1200];
    crate::must_some(packet.get_mut(..header.len()), "Initial header fits").copy_from_slice(&header);
    let Some(DatagramEvent::NewConnection(incoming)) = endpoint.handle(Duration::ZERO, remote, &packet)
    else {
        panic!("expected an unrouted Initial");
    };
    assert_eq!(incoming.refusal_budget.get(), Some(3600));
    let mut output = Buffer::new(alloc);
    let tx = endpoint.refuse(&incoming, &mut output);
    assert!((1..=3600).contains(&tx.size));
    assert_eq!(output.len(), tx.size);
    assert_eq!(endpoint.refuse(&incoming, &mut output).size, 0);
    assert_eq!(output.len(), tx.size);
}
