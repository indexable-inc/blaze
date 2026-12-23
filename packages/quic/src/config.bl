//! Configuration types for [`crate::Endpoint`], [`crate::ClientConfig`], and [`crate::ServerConfig`].

#![blaze::sans_io]

use core::fmt;
use core::time::Duration;

use blaze_own::{Arc, SharedAlloc};
use blaze_tls::{CertVerifier, TlsClientConfig, TlsServerConfig};

use crate::varint::VARINT_MAX;

/// Default maximum UDP datagram payload size (RFC 9000 §14.1 minimum MTU: 1200 bytes).
pub const DEFAULT_MAX_UDP_PAYLOAD: usize = 1200;

/// QUIC transport parameters and connection limits.
#[derive(Clone, Copy, Debug)]
pub struct TransportConfig {
    /// Maximum idle timeout (`None` = disabled).
    pub max_idle_timeout: Option<Duration>,
    /// Periodic `PING` interval (`None` = disabled).
    pub keep_alive_interval: Option<Duration>,
    /// Initial connection-level receive flow control limit (capped at 16 MiB).
    pub initial_max_data: u64,
    /// Initial per-stream receive flow control limit (capped at 16 MiB).
    pub initial_max_stream_data: u64,
    /// Initial maximum concurrent peer-initiated bidirectional streams.
    pub initial_max_streams_bidi: u64,
    /// Initial maximum concurrent peer-initiated unidirectional streams.
    pub initial_max_streams_uni: u64,
    /// Maximum RFC 9221 `DATAGRAM` frame size advertised (`None` = datagrams disabled).
    pub max_datagram_frame_size: Option<u64>,
    /// Byte budget for buffered inbound datagrams, including overhead (capped at 16 MiB).
    pub datagram_receive_buffer_size: usize,
}

impl Default for TransportConfig {
    fn default() -> Self {
        Self {
            max_idle_timeout: Some(Duration::from_secs(30)),
            keep_alive_interval: None,
            initial_max_data: 16 << 20,
            initial_max_stream_data: 1 << 20,
            initial_max_streams_bidi: 100,
            initial_max_streams_uni: 100,
            max_datagram_frame_size: Some(65_535),
            datagram_receive_buffer_size: 65_536,
        }
    }
}

impl TransportConfig {
    /// Set `max_idle_timeout`, validating that its milliseconds fit in a QUIC `VarInt`.
    pub fn max_idle_timeout(&mut self, timeout: Option<Duration>) -> Result<&mut Self, ()> {
        if timeout.is_some_and(|d| d.as_millis() > u128::from(VARINT_MAX)) {
            return Err(());
        }
        self.max_idle_timeout = timeout.filter(|d| d.as_millis() != 0);
        Ok(self)
    }

    /// Set periodic keep-alive `PING` interval.
    pub fn keep_alive_interval(&mut self, interval: Option<Duration>) -> &mut Self {
        self.keep_alive_interval = interval.filter(|d| !d.is_zero());
        self
    }

    // Public fields can bypass the setters. Interpret zero as disabled, matching the
    // millisecond wire value for idle timeout and avoiding a perpetual PING deadline.
    pub(crate) fn normalize_timers(&mut self) -> Result<(), ()> {
        self.max_idle_timeout(self.max_idle_timeout)?;
        self.keep_alive_interval(self.keep_alive_interval);
        Ok(())
    }

    // Apply the same budget to advertised and replenished credit. Leave
    // invalid wire values for the transport parameter encoder to reject.
    pub(crate) fn bounded_receive(mut self) -> Self {
        if self.initial_max_data <= VARINT_MAX {
            self.initial_max_data = self.initial_max_data.min(crate::conn::MAX_RECEIVE_WINDOW);
        }
        if self.initial_max_stream_data <= VARINT_MAX {
            self.initial_max_stream_data = self.initial_max_stream_data.min(crate::conn::MAX_RECEIVE_WINDOW);
        }
        self
    }
}

/// Endpoint-wide QUIC configuration.
#[derive(Clone, Copy, Debug)]
pub struct EndpointConfig {
    /// Maximum outgoing UDP payload size (clamped to `1200..=1452`).
    pub max_udp_payload_size: usize,
}

impl Default for EndpointConfig {
    fn default() -> Self {
        Self { max_udp_payload_size: DEFAULT_MAX_UDP_PAYLOAD }
    }
}

/// Server-side QUIC configuration (TLS 1.3 identity + transport limits).
#[derive(Debug)]
pub struct ServerConfig {
    pub tls: TlsServerConfig,
    pub transport: TransportConfig,
}

impl ServerConfig {
    #[must_use]
    pub fn new(tls: TlsServerConfig, transport: TransportConfig) -> Self {
        Self { tls, transport }
    }

    #[must_use]
    pub fn clone_config(&self) -> Self {
        Self { tls: self.tls.clone_config(), transport: self.transport }
    }
}

/// Client-side QUIC configuration (TLS 1.3 client config + certificate verifier + transport limits).
pub struct ClientConfig<'a> {
    pub tls: TlsClientConfig,
    pub verifier: Arc<dyn CertVerifier + Send + Sync, SharedAlloc<'a>>,
    pub transport: TransportConfig,
}

impl<'a> ClientConfig<'a> {
    #[must_use]
    pub fn new(
        tls: TlsClientConfig,
        verifier: Arc<dyn CertVerifier + Send + Sync, SharedAlloc<'a>>,
        transport: TransportConfig,
    ) -> Self {
        Self { tls, verifier, transport }
    }
}

impl<'a> Clone for ClientConfig<'a> {
    fn clone(&self) -> Self {
        Self {
            tls: self.tls.clone(),
            verifier: Arc::clone(&self.verifier),
            transport: self.transport,
        }
    }
}

impl fmt::Debug for ClientConfig<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientConfig")
            .field("tls", &self.tls)
            .field("transport", &self.transport)
            .finish_non_exhaustive()
    }
}
