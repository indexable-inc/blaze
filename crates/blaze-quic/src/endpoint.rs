//! Sans-IO QUIC [`Endpoint`] multiplexing connections over a single UDP socket.

#![blaze::sans_io]

use core::net::SocketAddr;
use core::time::Duration;

use blaze_own::{BTreeMap, SharedAlloc, Vec, VecDeque};
use blaze_tls::{QuicTicketData, derive_initial_keys};

use crate::config::{ClientConfig, EndpointConfig, ServerConfig};
use crate::conn::{ClientOpen, Connection, ServerOpen};
use crate::types::{
    CloseReason, ConnectError, ConnectionError, ConnectionEvent, ConnectionHandle, ConnectionId,
    ConnectionRefused, DEFAULT_CID_LEN, DatagramEvent, EndpointEvent, Incoming, Transmit,
    TransportError, TransportErrorCode,
};
use crate::wire::{
    LongPacketType, PacketHeader, QUIC_VERSION_1, inspect_packet, put_connection_close_transport,
    write_long_packet,
};

const MAX_REPLAY_NONCES: usize = 1024;

/// Sans-IO QUIC endpoint routing inbound UDP datagrams to [`Connection`]s by Connection ID.
pub struct Endpoint<'a> {
    config: EndpointConfig,
    server_config: Option<ServerConfig>,
    cid_seed: [u8; 32],
    next_cid_seq: u64,
    next_handle: usize,
    cid_map: BTreeMap<ConnectionId, ConnectionHandle, SharedAlloc<'a>>,
    handle_cids: BTreeMap<usize, (ConnectionId, Option<ConnectionId>), SharedAlloc<'a>>,
    seen_ticket_nonces: VecDeque<[u8; 8], SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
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
            cid_seed,
            next_cid_seq: 0,
            next_handle: 0,
            cid_map: BTreeMap::new_in(alloc),
            handle_cids: BTreeMap::new_in(alloc),
            seen_ticket_nonces: VecDeque::new_in(alloc),
            alloc,
        }
    }

    /// Replace the server configuration used for newly accepted connections.
    pub fn set_server_config(&mut self, server_config: Option<ServerConfig>) {
        self.server_config = server_config;
    }

    fn next_cid(&mut self, tag: u8) -> ConnectionId {
        let seq = self.next_cid_seq;
        self.next_cid_seq = self.next_cid_seq.wrapping_add(1);
        let mut h = blaze_sha256::Sha256::new();
        h.update(b"blaze-quic-cid-v1:");
        h.update(&[tag]);
        h.update(&self.cid_seed);
        h.update(&seq.to_le_bytes());
        let digest = h.finish();
        ConnectionId::from_slice(&digest[..DEFAULT_CID_LEN]).expect("8 <= 20")
    }

    fn alloc_handle(
        &mut self,
        local_cid: ConnectionId,
        orig_dcid: Option<ConnectionId>,
    ) -> ConnectionHandle {
        let handle = ConnectionHandle(self.next_handle);
        self.next_handle = self.next_handle.wrapping_add(1);
        self.cid_map.insert(local_cid, handle);
        if let Some(orig) = orig_dcid
            && orig != local_cid
        {
            self.cid_map.insert(orig, handle);
        }
        self.handle_cids.insert(handle.0, (local_cid, orig_dcid));
        handle
    }

    fn try_consume_ticket_nonce(&mut self, nonce: [u8; 8]) -> bool {
        if self.seen_ticket_nonces.iter().any(|n| *n == nonce) {
            return false;
        }
        if self.seen_ticket_nonces.len() >= MAX_REPLAY_NONCES {
            // Replay filter full: fail closed (reject 0-RTT rather than evicting active nonces).
            return false;
        }
        self.seen_ticket_nonces.push_back(nonce);
        true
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
        let local_cid = self.next_cid(b'C');
        let remote_cid = self.next_cid(b'D');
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
        let handle = self.alloc_handle(local_cid, None);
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
        let hdr = inspect_packet(datagram, DEFAULT_CID_LEN).ok()?;
        let dcid = match hdr {
            PacketHeader::Long { dcid, .. } | PacketHeader::Short { dcid, .. } => dcid,
        };
        if let Some(&handle) = self.cid_map.get(&dcid) {
            return Some(DatagramEvent::ConnectionEvent(
                handle,
                ConnectionEvent::Datagram {
                    now,
                    remote,
                    bytes: Vec::from_slice_in(datagram, self.alloc),
                },
            ));
        }
        // RFC 9000 §7.2 + §14.1: New connection requires QUIC v1 Initial, DCID >= 8 bytes, datagram >= 1200 bytes.
        if let PacketHeader::Long { ty: LongPacketType::Initial, version, dcid, scid, .. } = hdr
            && version == QUIC_VERSION_1
            && dcid.len() >= 8
            && datagram.len() >= 1200
        {
            return Some(DatagramEvent::NewConnection(Incoming {
                now,
                remote,
                dcid,
                scid,
                bytes: Vec::from_slice_in(datagram, self.alloc),
            }));
        }
        None
    }

    /// Accept an [`Incoming`] connection using this endpoint's [`ServerConfig`].
    pub fn accept<A: core::alloc::Allocator>(
        &mut self,
        incoming: Incoming<'a>,
        now: Duration,
        conn_seed: [u8; 64],
        now_unix_secs: u64,
        response_out: &mut Vec<u8, A>,
    ) -> Result<(ConnectionHandle, Connection<'a>), ConnectionRefused> {
        if self.server_config.is_none() {
            let tx = self.refuse(&incoming, response_out);
            return Err(ConnectionRefused {
                cause: ConnectionError::TransportError(TransportError {
                    code: TransportErrorCode::CONNECTION_REFUSED,
                    reason: CloseReason::from_bytes(b"endpoint has no server config"),
                }),
                response: Some(tx),
            });
        }
        let local_cid = self.next_cid(b'S');
        let max_udp_payload = self.config.max_udp_payload_size.clamp(1200, 1452);
        let conn_res = {
            let server_cfg = self.server_config.as_ref().expect("checked server_config");
            Connection::new_server(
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
            )
        };
        let mut conn = match conn_res {
            Ok(c) => c,
            Err(_) => {
                let tx = self.refuse(&incoming, response_out);
                return Err(ConnectionRefused {
                    cause: ConnectionError::TransportError(TransportError {
                        code: TransportErrorCode::INTERNAL_ERROR,
                        reason: CloseReason::from_bytes(b"failed to initialize QUIC TLS server"),
                    }),
                    response: Some(tx),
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
                    || self.seen_ticket_nonces.iter().any(|n| n == nonce)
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
            let _ = self.try_consume_ticket_nonce(nonce);
        }

        let handle = self.alloc_handle(local_cid, Some(incoming.dcid));
        Ok((handle, conn))
    }

    /// Refuse an [`Incoming`] connection by emitting an Initial `CONNECTION_CLOSE(CONNECTION_REFUSED)`.
    pub fn refuse<A: core::alloc::Allocator>(
        &mut self,
        incoming: &Incoming<'a>,
        response_out: &mut Vec<u8, A>,
    ) -> Transmit {
        let start = response_out.len();
        let keys = derive_initial_keys(incoming.dcid.as_bytes(), false);
        let mut payload = Vec::new_in(self.alloc);
        put_connection_close_transport(
            &mut payload,
            TransportErrorCode::CONNECTION_REFUSED,
            b"connection refused",
        );
        let local_cid = self.next_cid(b'R');
        write_long_packet(
            LongPacketType::Initial,
            &incoming.scid,
            &local_cid,
            0,
            &payload,
            0,
            &keys.local,
            response_out,
        );
        Transmit { destination: incoming.remote, size: response_out.len() - start }
    }

    /// Handle an [`EndpointEvent`] produced by a connection (CID routing cleanup & 0-RTT anti-replay).
    pub fn handle_event(
        &mut self,
        handle: ConnectionHandle,
        event: EndpointEvent,
    ) -> Option<ConnectionEvent<'a>> {
        match event {
            EndpointEvent::Drained => {
                if let Some((local_cid, orig_dcid)) = self.handle_cids.remove(&handle.0) {
                    self.cid_map.remove(&local_cid);
                    if let Some(orig) = orig_dcid {
                        self.cid_map.remove(&orig);
                    }
                }
                None
            }
            EndpointEvent::CheckTicketNonce(nonce) => {
                let accepted = self.try_consume_ticket_nonce(nonce);
                Some(ConnectionEvent::TicketNonceResult { accepted })
            }
        }
    }
}
