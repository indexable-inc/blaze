//! Host-image marker and panic rethrow helper for native ECS modules.
use core::sync::atomic::{AtomicBool, Ordering};

static HOST: AtomicBool = AtomicBool::new(false);

pub(crate) fn mark_host() {
    HOST.store(true, Ordering::Relaxed);
}

/// True in the image that created the world.
#[must_use]
pub fn is_host() -> bool {
    HOST.load(Ordering::Relaxed)
}

/// Re-raise, in the host, a panic that a module boundary caught.
pub(crate) fn rethrow() {
    let mut buf = [0u8; 1024];
    let n = hyperion_panic::take(&mut buf);
    if n != 0 {
        panic!("{}", blaze_text::Shown(blaze_own::OsStr::from_bytes(&buf[..n.min(buf.len())])));
    }
}
