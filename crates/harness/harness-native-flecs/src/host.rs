//! Host-image marker and module boundary error reporting.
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

/// Copy a caught module failure into the host's checked error channel.
pub(crate) fn module_failed() -> bool {
    let mut buf = [0u8; 1024];
    let n = hyperion_panic::take(&mut buf);
    if n == 0 {
        return false;
    }
    let bytes = buf.get(..n).unwrap_or(&buf);
    crate::checked::record_error(-1, &String::from_utf8_lossy(bytes));
    true
}
