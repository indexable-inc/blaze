//! Host-seeded RFC 8439 ChaCha20 CSPRNG for `target_os = "exo"`.
//!
//! Lazily initializes a [`ChaCha20Rng`](crate::sys::pal::abi::ChaCha20Rng) from the
//! host-provided 256-bit `ExoEnv.rng_seed` (filled by OS CSPRNG in production, or by a
//! recorded deterministic seed under replay/DST) with a `(self_cap, fencing_epoch)`
//! domain-separated 96-bit nonce — zero host syscalls on the hot path.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};

use crate::sys::pal::abi::{self, ChaCha20Rng};

struct RngCell {
    lock: AtomicBool,
    seeded: AtomicBool,
    rng: UnsafeCell<ChaCha20Rng>,
}

// SAFETY: Access to `rng` is strictly serialized by the `lock` spinlock.
unsafe impl Sync for RngCell {}

static RNG: RngCell = RngCell {
    lock: AtomicBool::new(false),
    seeded: AtomicBool::new(false),
    rng: UnsafeCell::new(ChaCha20Rng::zeroed()),
};

pub fn fill_bytes(bytes: &mut [u8]) {
    while RNG
        .lock
        .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {
        core::hint::spin_loop();
    }
    // SAFETY: Spinlock `RNG.lock` is held exclusively by the current caller.
    unsafe {
        let rng = &mut *RNG.rng.get();
        if !RNG.seeded.load(Ordering::Relaxed) {
            let (seed, self_cap, fencing_epoch, now_ms) = abi::entropy_seed();
            *rng = ChaCha20Rng::from_env_fields(seed, self_cap, fencing_epoch, now_ms);
            RNG.seeded.store(true, Ordering::Release);
        }
        rng.fill_bytes(bytes);
    }
    RNG.lock.store(false, Ordering::Release);
}
