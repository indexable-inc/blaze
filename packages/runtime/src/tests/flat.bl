//! The runtime clock carries authority even inside another type.

use blaze_flat::AnyAddress;
use crate::{clock::Clock, own::{Verdict, reaches}};

#[expect(dead_code, reason = "a shape for the walk to decide, never built")]
struct Authority {
    clock: Clock,
}

const _: () = assert!(matches!(reaches::<Authority, AnyAddress>(), Verdict::Refused(_)));
