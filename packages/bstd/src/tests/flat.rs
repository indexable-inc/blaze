//! The runtime clock carries authority even inside another type.

use crate::{clock::Clock, flat::AnyAddress, own::{Verdict, reaches}};

#[expect(dead_code, reason = "a shape for the walk to decide, never built")]
struct Authority {
    clock: Clock,
}

const _: () = assert!(matches!(reaches::<Authority, AnyAddress>(), Verdict::Refused(_)));
