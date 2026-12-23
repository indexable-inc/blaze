//! refused: is a secret
// A log record asserted to hold no secret, which holds one (`none::<_, AnySecret>`).
use blaze_reach::none;
use blaze_runtime::{keys::Secret, own::AnySecret};

pub struct Event {
    pub at: u64,
    pub key: Option<Secret>,
}

const _: () = assert!(none::<Event, AnySecret>());
