//! blaze's own HTTP/2 (RFC 9113) with HPACK (RFC 7541), as a sans-IO machine: no dependency but
//! blaze-own, `no_std`, no IO, no thread, no global state. Bytes go in ([`Connection::received`]),
//! bytes come out ([`Connection::transmit`]), events come out ([`Connection::poll_event`]) and the
//! time goes in: every timeout is a deadline the caller is told to wake at
//! ([`Connection::next_deadline`], then [`Connection::timed_out`]).
//!
//! The client role is the first user (the remote cache's many small record fetches over one TLS
//! connection where UDP, and so HTTP/3, is blocked); the server role is the same machine with the
//! other preface ([`Connection::server`]), which the tests wire back to back with a client.
//!
//! Layers, each its own module and each quoting the RFC sections it follows:
//! - [`hpack`]: prefix integers, the Huffman code, the static and dynamic tables, the decoder and
//!   the encoder (RFC 7541);
//! - [`frame`]: the frame header and every frame's payload (RFC 9113 section 4 and 6);
//! - [`settings`]: the SETTINGS values, the RFC's limits on them, and ours ([`Limits`]);
//! - [`stream`]: the stream state machine of RFC 9113 section 5.1, as a pure transition function;
//! - [`head`]: field names and values (section 8.2) and the pseudo-headers (section 8.3);
//! - [`conn`]: the connection: preface, SETTINGS exchange, flow control, the stream table, the
//!   caps that stop the known attacks, deadlines.
//!
//! Trust: every peer input is held to the caller's [`Limits`] before it is buffered; a peer that
//! exceeds one gets a typed stream or connection error with the RFC's error code, never unbounded
//! memory. Nothing here makes the bytes trusted: a record fetched over it is checked against its
//! digest by the caller.

#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(test, feature(allocator_api))]
// `#![blaze::sans_io]` in the modules names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// Below bstd (bstd depends on it): core and blaze-own only, every `std`/`alloc` path outside the
// tests an error at the lint stage.
#![deny(blaze::std_use)]

#[cfg(test)]
extern crate alloc;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

fn wire_len(what: &'static str, additional: usize) -> Result<u32, AllocFailure> {
    let Ok(len) = u32::try_from(additional) else {
        return Err(AllocFailure::CapacityOverflow { what, len: 0, additional });
    };
    Ok(len)
}

// Connection state and queued events outlive individual calls. Keep the originating grant
// for teardown, including when a stream is removed or a partially built event is discarded.
type Cleanup<'a, T> = LinearGuard<(Vec<T>, Alloc<'a>), for<'b> fn((Vec<T>, Alloc<'b>))>;

struct Buffer<'a, T> {
    inner: Cleanup<'a, T>,
}

impl<'a, T> Buffer<'a, T> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        fn release<T>(#[blaze::consumes] (buf, alloc): (Vec<T>, Alloc<'_>)) {
            buf.drop_with(alloc);
        }
        Self { inner: LinearGuard::new((Vec::new(), alloc), release::<T>) }
    }

    fn alloc(&self) -> Alloc<'a> {
        self.inner.1
    }

    fn as_slice(&self) -> &[T] {
        self.inner.0.as_slice()
    }

    fn capacity(&self) -> usize {
        self.inner.0.capacity()
    }

    fn as_mut_slice(&mut self) -> &mut [T] {
        self.inner.0.as_mut_slice()
    }

    fn vec_mut(&mut self) -> &mut Vec<T> {
        &mut self.inner.0
    }
}

impl Buffer<'_, u8> {
    fn discard_prefix(&mut self, count: usize) {
        let bytes = self.vec_mut();
        if count >= bytes.len() {
            bytes.clear();
            return;
        }
        let live = bytes.len().saturating_sub(count);
        bytes.as_mut_slice().copy_within(count.., 0);
        bytes.truncate(live);
    }
}

pub mod conn;
mod error;
pub mod frame;
pub mod head;
pub mod hpack;
mod plant;
pub mod settings;
pub mod stream;
mod time;

#[cfg(test)]
mod tests;

pub use conn::{Connection, Event, ResetBy, Role, Windows};
pub use error::{ErrorCode, Fault, H2Error, Refusal, Rule};
pub use frame::{FrameKind, StreamId};
pub use head::{Field, Fields, HeadFault, HeadWhy, RequestHead, ResponseHead};
pub use settings::{Limits, LimitsFault, Settings};
pub use stream::State;
pub use time::Instant;
