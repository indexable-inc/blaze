//! Blaze's native zero-third-party-dependency, `#![no_std]`, `#![forbid(unsafe_code)]`,
//! `#![blaze::sans_io]` RFC 9000 / 9001 / 9002 / 9221 QUIC core.
//!
//! Built exclusively over Blaze's in-house cryptography and collections (`blaze-tls`,
//! `blaze-pqc`, `blaze-sha256`, `blaze-own`) with zero ambient RNG, zero ambient clock,
//! zero threads, and zero sockets.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod config;
pub mod conn;
pub mod endpoint;
pub mod types;
pub mod varint;
pub mod wire;

#[cfg(test)]
mod tests;

pub use config::{ClientConfig, DEFAULT_MAX_UDP_PAYLOAD, EndpointConfig, ServerConfig, TransportConfig};
pub use conn::{Chunk, Chunks, Connection, Datagrams, RecvStream, SendStream, Streams};
pub use endpoint::Endpoint;
pub use types::{
    ApplicationClose, Buffer, CloseReason, ClosedStream, ConnectError, ConnectionClose, ConnectionError,
    ConnectionEvent, ConnectionHandle, ConnectionId, ConnectionRefused, DEFAULT_CID_LEN,
    DatagramEvent, Dir, EndpointEvent, Event, FinishError, Incoming, MAX_CID_LEN,
    MAX_CLOSE_REASON_LEN, ReadError, SendDatagramError, SessionTicket, Side, StreamEvent, StreamId, Transmit,
    TransportError, TransportErrorCode, WriteError,
};
pub use varint::{VARINT_MAX, VarInt, VarIntBoundsExceeded};
pub use wire::{LongPacketType, QUIC_VERSION_1, TransportParams};
