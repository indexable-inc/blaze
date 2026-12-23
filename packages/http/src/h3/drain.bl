//! Drain a completed endpoint step into caller-owned collections.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::time::Duration;

use super::{Endpoint, Event, Transmit};

/// Everything `endpoint` has to send into `transmits` and every event into `events`, in the
/// order it made them; then when it next needs [`Endpoint::advance_clock`], on its epoch's
/// scale (`None`: not until a datagram or an ask comes). A driver calls it after each call into
/// the core; the containers, and so their allocator, are the caller's. An event's text and bytes
/// are in the endpoint's allocator (`'a`).
pub fn drain<'a>(
    endpoint: &mut Endpoint<'a>,
    transmits: &mut impl Extend<Transmit>,
    events: &mut impl Extend<Event<'a>>,
) -> Option<Duration> {
    transmits.extend(core::iter::from_fn(|| endpoint.next_transmit()));
    events.extend(core::iter::from_fn(|| endpoint.next_event()));
    endpoint.next_deadline()
}
