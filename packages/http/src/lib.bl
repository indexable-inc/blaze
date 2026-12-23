//! blaze's HTTP, sans-IO: the HTTP/1.1 client, a synchronous state machine ([`Client`]) that
//! owns no socket, runtime, thread, timer or clock, and its driver on blaze-core's effects
//! ([`driver`]), which does the IO for it on the native driver (io_uring, kqueue) or the
//! simulation; and, behind the `h3` feature, HTTP/3 with WebTransport (`h3`), a core of the
//! same shape over blaze-quic with its own driver contract and driver on the same effects.
//! No runtime is under either: each driver's thread runs one plain blocking loop over its
//! machine, and a caller waits for an answer with one timed receive ([`mailbox::answer`]).
//!
//! # The core
//!
//! [`Client`] speaks HTTP/1.1 over TLS (blaze-tls) or plain TCP: it writes
//! requests and reads answers with blaze-h1 (heads and bodies framed by `Content-Length`,
//! `chunked` or the connection's close, ambiguous framing refused), asks only the addresses
//! blaze-url checks (ASCII hosts, no user part), decodes gzip where it asked for it,
//! holds each body to its bound, follows redirects (at most [`REDIRECTS`]), keeps connections
//! between requests in a pool keyed by origin (scheme, host, port) with an idle expiry and an
//! idle cap, goes through the proxy its config names for an origin ([`proxy`]: an HTTP
//! `CONNECT` tunnel, a request in absolute form, or SOCKS5 or SOCKS4), and turns every timeout
//! into a deadline on the clock it is given ([`Client::advance_clock`]). Bytes and completions
//! go in; IO to do ([`Io`]), events for the asker ([`Event`]) and the next deadline come out.
//!
//! # The driver contract
//!
//! This is the seam a driver is written against; [`driver`] (on blaze-core's `Effect`s) is
//! the one in the tree.
//!
//! 1. **Clock.** Before handing the core anything, and whenever [`Client::next_deadline`]
//!    passes, call [`Client::advance_clock`] with the time since the driver started, from a
//!    monotonic clock. Request timeouts depend on these updates.
//! 2. **Asks.** [`Client::request`] with a [`RequestId`] the driver picks, unique among the
//!    requests in flight; [`Client::consumed`] as the asker takes each [`Event::Body`] (the
//!    core asks for no more of that body than [`WINDOW`] bytes ahead of the asker);
//!    [`Client::cancel`] when the asker goes away.
//! 3. **IO.** After every call into the core, drain [`Client::next_io`] and do each [`Io`]:
//!    - [`Io::Connect`]: resolve the host and open a TCP connection to it, then
//!      [`Completion::Connected`] or [`Completion::ConnectFailed`] (with why, from the
//!      system). TLS is the core's, and so is a proxy's handshake: the driver only moves
//!      bytes, and `host` is the proxy's when the connection goes through one.
//!    - [`Io::Resolve`]: resolve the name, then [`Completion::Resolved`] with its addresses
//!      or [`Completion::ResolveFailed`] (with why). Asked only for a proxy given the origin
//!      by its address (`socks4://`, `socks5://`); the connection's [`Io::Connect`] follows.
//!    - [`Io::Send`]: write all of the bytes, then [`Completion::Sent`] or
//!      [`Completion::Broken`]. At most one send per connection is in flight.
//!    - [`Io::Recv`]: read what the peer sent, up to [`WINDOW`] bytes per completion ([`driver`]
//!      reads at most [`driver::RECV_MOST`]), then [`Client::received`] with the bytes lent
//!      (empty when the peer closed) or [`Completion::Broken`]. At most one receive per connection is
//!      in flight. The core keeps one asked of every idle connection, so it hears when a
//!      server closes one.
//!    - [`Io::Close`]: drop the connection, abandoning what is in flight on it. No completion;
//!      one that arrives for it anyway is ignored, as is any for a connection the core no
//!      longer knows. Connection ids are never reused.
//! 4. **Events.** Drain [`Client::next_event`] and hand each to the asker of its request:
//!    [`Event::Head`] once, then [`Event::Body`] pieces, then [`Event::Done`]; or
//!    [`Event::Failed`] at any point. After `Done` or `Failed` the request is gone.
//! 5. **Waits.** Sleep until the next completion, ask or [`Client::next_deadline`], whichever
//!    is first. Every request ends by its deadline, so no wait of the asker's is open.
//!
//! The core has no recorder. The driver's waits go through blaze-core: its loop's poll of the
//! driver to its deadline, and an asker's timed receive in [`mailbox::answer`], which takes
//! how long it may wait and, when that passes, is [`mailbox::Unanswered::TimedOut`] naming what
//! it waited for (every-wait-says-what).
//!
//! # What the core reads that is not its input
//!
//! TLS startup draws OS randomness for handshakes and reads Unix time to check certificates.
//! [`roots`] reads the machine's root certificates, outside the core, once per client;
//! [`proxy_env`] the proxy variables, the same way.
//!
//! # Memory
//!
//! A queued HTTP/1.1 request (head and body combined) is limited to 64 MiB. TLS drains
//! the encrypted request in batches of at most [`WINDOW`] bytes per send.
//!
//! The HTTP/1.1 client's queues and buffers use [`Config::alloc`]. Drivers use `std` for
//! threads, channels and effect payloads. TLS and QUIC use it for shared configuration,
//! trust storage and clocks.

#![no_std]
#![feature(register_tool, custom_inner_attributes, allocator_api, btreemap_alloc)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

extern crate std;

mod scratch {
    use core::fmt;
    use blaze_own::{AllocFailure, DropWith, SharedAlloc, cap, replace_linear};

    /// HTTP buffers may outlive a driver turn or cross a mailbox. Keep the
    /// shared grant with the owner and use the same local view for growth
    /// and teardown. The vector itself never escapes this module.
    pub struct Scratch<'a, T> {
        values: cap::Vec<T>,
        grant: SharedAlloc<'a>,
    }

    impl<'a, T> Scratch<'a, T> {
        /// Creates an empty buffer without allocating.
        pub fn new(grant: SharedAlloc<'a>) -> Self {
            Self { values: cap::Vec::new(), grant }
        }

        #[cfg(all(test, feature = "h3"))]
        pub(super) fn from_iter_in(iter: impl IntoIterator<Item = T>, grant: SharedAlloc<'a>) -> Self {
            let mut result = Self::new(grant);
            with alloc = grant.local() { result.values.extend_from_iter(iter) };
            result
        }

        /// Borrows the buffered values in insertion order.
        pub fn as_slice(&self) -> &[T] {
            self.values.as_slice()
        }

        /// Borrows the buffered values for in-place edits.
        pub fn as_mut_slice(&mut self) -> &mut [T] {
            self.values.as_mut_slice()
        }

        /// Number of buffered values.
        pub fn len(&self) -> usize {
            self.values.len()
        }

        /// Whether the buffer holds no values.
        pub fn is_empty(&self) -> bool {
            self.values.is_empty()
        }

        pub(super) fn push(&mut self, value: T) {
            with alloc = self.grant.local() { self.values.push(value) }
        }

        pub(crate) fn try_push(&mut self, value: T) -> Result<(), AllocFailure> {
            with alloc = self.grant.local() { self.values.try_push(value).map_err(|refused| refused.why) }
        }

        pub(super) fn try_extend_from_iter(&mut self, iter: impl IntoIterator<Item = T>) -> Result<(), AllocFailure> {
            with alloc = self.grant.local() { self.values.try_extend_from_iter(iter) }
        }

        /// Removes the last value, retaining the allocation.
        pub fn pop(&mut self) -> Option<T> {
            self.values.pop()
        }

        /// Drops all values, retaining the allocation for reuse.
        pub fn clear(&mut self) {
            self.values.clear();
        }

        pub(super) fn truncate(&mut self, len: usize) {
            self.values.truncate(len);
        }

        pub(super) fn try_reserve(&mut self, more: usize) -> Result<(), AllocFailure> {
            with alloc = self.grant.local() { self.values.try_reserve(more) }
        }
    }

    impl<'a, T: Clone> Scratch<'a, T> {
        /// Clones the slice into a buffer backed by `grant`, reporting any reservation failure.
        pub fn try_from_slice_in(slice: &[T], grant: SharedAlloc<'a>) -> Result<Self, AllocFailure> {
            let mut result = Self::new(grant);
            result.try_extend_from_slice(slice)?;
            Ok(result)
        }

        pub(super) fn from_slice_in(slice: &[T], grant: SharedAlloc<'a>) -> Self {
            let mut result = Self::new(grant);
            result.extend_from_slice(slice);
            result
        }

        pub(super) fn extend_from_slice(&mut self, slice: &[T]) {
            with alloc = self.grant.local() { self.values.extend_from_slice(slice) }
        }

        pub(super) fn try_extend_from_slice(&mut self, slice: &[T]) -> Result<(), AllocFailure> {
            with alloc = self.grant.local() { self.values.try_extend_from_slice(slice) }
        }

        pub(super) fn try_resize(&mut self, len: usize, value: T) -> Result<(), AllocFailure> {
            with alloc = self.grant.local() { self.values.try_resize(len, value) }
        }
    }

    impl Scratch<'_, u8> {
        pub(super) fn discard_prefix(&mut self, consumed: usize) {
            let remaining = self.len().saturating_sub(consumed);
            if remaining != 0 {
                self.as_mut_slice().copy_within(consumed.., 0);
            }
            self.truncate(remaining);
        }
    }

    impl<T> Drop for Scratch<'_, T> {
        #[blaze::consumes]
        fn drop(&mut self) {
            replace_linear(&mut self.values, cap::Vec::new()).drop_with(self.grant.local());
        }
    }

    impl<T: Clone> Clone for Scratch<'_, T> {
        fn clone(&self) -> Self {
            Self::from_slice_in(self.as_slice(), self.grant)
        }
    }

    impl<T: fmt::Debug> fmt::Debug for Scratch<'_, T> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(self.as_slice(), f)
        }
    }

    impl<T: PartialEq> PartialEq for Scratch<'_, T> {
        fn eq(&self, other: &Self) -> bool {
            self.as_slice() == other.as_slice()
        }
    }

    impl<T: Eq> Eq for Scratch<'_, T> {}
}

pub use scratch::Scratch;

/// Completions used by the HTTP drivers. Keep the original completion for
/// diagnostics when neither driver handles it.
pub(crate) enum NetDone {
    Read(std::vec::Vec<u8>),
    Accepted(blaze_core::Conn),
    Connected(blaze_core::Conn),
    Sent(std::vec::Vec<u8>),
    Broken(blaze_core::IoError),
    HungUp,
    Resolved(std::vec::Vec<core::net::SocketAddr>),
    Unresolved(blaze_core::dgram::Unresolved),
    Bound {
        sock: blaze_core::Dgram,
        local: core::net::SocketAddr,
    },
    Datagrams(blaze_core::dgram::Batch),
    SentDatagrams(blaze_core::dgram::Batch),
    DatagramsFailed {
        batch: blaze_core::dgram::Batch,
        error: std::boxed::Box<blaze_core::dgram::DgramError>,
    },
    Fired,
    Failed(blaze_core::IoError),
    Other(blaze_core::Done),
}

/// Batch::each slices consecutive runs and chunks each by its segment size.
/// Validate the entire layout against the slots requested before delivering any bytes.
fn check_batch(batch: &blaze_core::dgram::Batch, slots: blaze_core::dgram::Slots) -> Option<()> {
    if batch.heads.len() > usize::from(slots.most) {
        return None;
    }
    let mut remaining = batch.bytes.as_slice();
    for head in &batch.heads {
        if head.len > slots.size || (head.len != 0 && head.segment == 0) {
            return None;
        }
        let Ok(len) = usize::try_from(head.len) else { return None };
        if usize::try_from(head.segment).is_err() {
            return None;
        }
        remaining = remaining.get(len..)?;
    }
    remaining.is_empty().then_some(())
}

impl NetDone {
    pub(crate) fn classify(done: blaze_core::Done) -> Self {
        use blaze_core::Done;

        match done {
            Done::Read(bytes) => Self::Read(bytes),
            Done::Accepted { conn } => Self::Accepted(conn),
            Done::Connected { conn } => Self::Connected(conn),
            Done::Sent(bytes) => Self::Sent(bytes),
            Done::Broken { error, .. } => Self::Broken(error),
            Done::HungUp => Self::HungUp,
            Done::Resolved(addrs) => Self::Resolved(addrs),
            Done::Unresolved(error) => Self::Unresolved(error),
            Done::Bound { sock, local, .. } => Self::Bound { sock, local },
            Done::Datagrams(batch) => Self::Datagrams(batch),
            Done::SentDatagrams(batch) => Self::SentDatagrams(batch),
            Done::DatagramsFailed { batch, error } => Self::DatagramsFailed { batch, error },
            Done::Fired => Self::Fired,
            Done::Failed(error) => Self::Failed(error),
            Done::ReadInto { .. }
            | Done::ReadMany(_)
            | Done::Appended
            | Done::Synced
            | Done::Ordered
            | Done::WrittenBack
            | Done::Truncated
            | Done::Written
            | Done::Listed(_)
            | Done::Renamed
            | Done::Moded
            | Done::Private(_)
            | Done::Timed
            | Done::Cloned
            | Done::Copied { .. }
            | Done::Prewarmed { .. }
            | Done::Linked
            | Done::Stat(_)
            | Done::Removed
            | Done::Locked
            | Done::Contended
            | Done::Unlocked
            | Done::Changed { .. }
            | Done::Journaled(_)
            | Done::Stamped(_)
            | Done::Entries(_)
            | Done::Unwatched
            | Done::Pressed { .. }
            | Done::Flushed
            | Done::Mapped(_)
            | Done::MappedWrite(_)
            | Done::Exited(_)
            | Done::Unlistened
            | Done::Unbound
            | Done::Wall(_)
            | Done::Random(_)
            | Done::Roots(_)
            | Done::Untrusted(_)
            | Done::MadeDir
            | Done::RemovedDir
            | Done::Ancestors(_)
            | Done::Allocated
            | Done::Discarded
            | Done::Advised
            | Done::Swapped
            | Done::WrittenMany { .. } => Self::Other(done),
        }
    }
}

impl core::fmt::Debug for NetDone {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Read(bytes) => f.debug_tuple("Read").field(bytes).finish(),
            Self::Accepted(conn) => f.debug_tuple("Accepted").field(conn).finish(),
            Self::Connected(conn) => f.debug_tuple("Connected").field(conn).finish(),
            Self::Sent(bytes) => f.debug_tuple("Sent").field(bytes).finish(),
            Self::Broken(error) => f.debug_tuple("Broken").field(error).finish(),
            Self::HungUp => f.write_str("HungUp"),
            Self::Resolved(addrs) => f.debug_tuple("Resolved").field(addrs).finish(),
            Self::Unresolved(error) => f.debug_tuple("Unresolved").field(error).finish(),
            Self::Bound { sock, local } => f
                .debug_struct("Bound")
                .field("sock", sock)
                .field("local", local)
                .finish(),
            Self::Datagrams(batch) => f.debug_tuple("Datagrams").field(batch).finish(),
            Self::SentDatagrams(batch) => f.debug_tuple("SentDatagrams").field(batch).finish(),
            Self::DatagramsFailed { batch, error } => f
                .debug_struct("DatagramsFailed")
                .field("batch", batch)
                .field("error", error)
                .finish(),
            Self::Fired => f.write_str("Fired"),
            Self::Failed(error) => f.debug_tuple("Failed").field(error).finish(),
            Self::Other(done) => core::fmt::Debug::fmt(done, f),
        }
    }
}

pub mod client;
pub mod driver;
mod gzip;
#[cfg(feature = "h3")]
pub mod h3;
pub mod mailbox;
mod method;
mod pool;
pub mod proxy;
pub mod proxy_env;
pub mod roots;
mod tls;

#[cfg(test)]
mod test_cert;
#[cfg(test)]
mod tests;

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

pub use blaze_h1::Range;
pub use blaze_tls::TlsPolicy;
pub use client::{
    Client, Completion, Config, ConfigOpts, ConnId, Error, Event, HeaderRefused, IDLE_FOR,
    IDLE_MOST, Io, IoWhy, Kind, REDIRECTS, Request, RequestId, Retries, Step, UrlRefused, WINDOW,
};
pub use method::Method;
pub use proxy::{Proxies, Proxy, ProxyError, ProxyKind, ProxyWhy, TunnelWhy, Var};
pub use tls::{Tls, TlsError};

/// Both drivers construct TLS state on their loop thread. On arm64 macOS, stage2's
/// HTTP/1 client used 1.12 MiB + 774 KiB + 72 KiB in three nested frames alone.
/// Reserve space for the caller and handshake scratch beyond the usual 2 MiB,
/// once per driver regardless of how many requests it serves.
fn driver_thread(name: &'static str) -> std::thread::Builder {
    std::thread::Builder::new().name(std::string::String::from(name)).stack_size(8 << 20)
}
