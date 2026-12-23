//! twin of no_secret.rs: the secret removed, so it compiles.
use blaze_reach::none;
use blaze_runtime::own::AnySecret;

pub struct Event {
    pub at: u64,
}

const _: () = assert!(none::<Event, AnySecret>());
