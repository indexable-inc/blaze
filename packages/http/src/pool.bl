//! The idle connections between requests, keyed by [`Origin`]: a connection to one origin is
//! never used for another. It holds at most `most`, each for at most `keep` (the first pass's
//! `Pool`, hyper-util's defaults: 64 and 90 seconds), the one idle longest going first when it
//! is full. It knows connections by id only; the [`crate::Client`] closes what it hands back.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::time::Duration;

use blaze_own::{DropWith, SharedAlloc, String, cap, replace_linear};

use crate::client::ConnId;

/// Where a connection goes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Origin<'a> {
    pub(crate) https: bool,
    /// As the socket and TLS take it: an IPv6 address without its brackets.
    pub(crate) host: String<SharedAlloc<'a>>,
    pub(crate) port: u16,
}

struct Idle<'a> {
    origin: Origin<'a>,
    conn: ConnId,
    since: Duration,
}

pub(crate) struct Pool<'a> {
    /// Idle longest first: each is put at the back, at the clock's time, which never goes back.
    idle: cap::VecDeque<Idle<'a>>,
    alloc: SharedAlloc<'a>,
    most: usize,
    keep: Duration,
}

impl Drop for Pool<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.idle, cap::VecDeque::new()).drop_with(self.alloc.local());
    }
}

impl<'a> Pool<'a> {
    /// Leave a free connection slot for a request to a new origin, even when
    /// the configured ceiling is usize::MAX.
    pub(crate) fn new(most: usize, keep: Duration, alloc: SharedAlloc<'a>) -> Pool<'a> {
        let most = most.min(crate::mailbox::INBOX_LIMIT.saturating_sub(1));
        Pool { idle: cap::VecDeque::new(), alloc, most, keep }
    }

    /// The connection to `origin` idle the shortest, taken out.
    pub(crate) fn take(&mut self, origin: &Origin<'a>) -> Option<(ConnId, String<SharedAlloc<'a>>)> {
        self.take_last(|it| it.origin == *origin).map(|it| (it.conn, it.origin.host))
    }

    /// Shift only the newer entries into the gap, preserving expiry order even
    /// when the ring wraps. No growth is needed for removal.
    fn take_last(&mut self, matches: impl Fn(&Idle<'a>) -> bool) -> Option<Idle<'a>> {
        let at = self.idle.iter().rposition(matches)?;
        let mut tail = self.idle.iter_mut().skip(at);
        let mut gap = tail.next()?;
        for next in tail {
            core::mem::swap(gap, next);
            gap = next;
        }
        self.idle.pop_back()
    }

    /// Reserve a slot before connecting. At most one entry per connection can
    /// be idle, and a full pool evicts before it accepts another connection.
    pub(crate) fn try_reserve(&mut self, connections: usize) -> Result<(), blaze_own::AllocFailure> {
        if self.keep.is_zero() {
            return Ok(());
        }
        let additional = connections.min(self.most).saturating_sub(self.idle.len());
        with alloc = self.alloc.local() { self.idle.try_reserve(additional) }
    }

    /// Keeps `conn`, idle from `now`: the connection that goes for it (the one idle longest,
    /// when the pool is full; `conn` itself, when it keeps none), for the client to close.
    pub(crate) fn put(&mut self, origin: Origin<'a>, conn: ConnId, now: Duration) -> Option<ConnId> {
        if self.most == 0 || self.keep.is_zero() || now == Duration::MAX {
            return Some(conn);
        }
        let gone = if self.idle.len() >= self.most {
            self.idle.pop_front().map(|it| it.conn)
        } else {
            None
        };
        with alloc = self.alloc.local() { self.idle.push_back(Idle { origin, conn, since: now }) };
        gone
    }

    /// Forgets `conn`, which closed while idle.
    pub(crate) fn remove(&mut self, conn: ConnId) -> bool {
        self.take_last(|it| it.conn == conn).is_some()
    }

    /// Take the oldest idle connection if it has expired.
    pub(crate) fn pop_expired(&mut self, now: Duration) -> Option<ConnId> {
        if self.next_expiry()? > now {
            return None;
        }
        self.idle.pop_front().map(|it| it.conn)
    }

    /// When the connection idle longest expires.
    pub(crate) fn next_expiry(&self) -> Option<Duration> {
        self.idle.front().map(|it| it.since.saturating_add(self.keep))
    }
}
