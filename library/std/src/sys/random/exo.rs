//! Deterministic pseudo-random byte generator for `target_os = "exo"`.
//!
//! Uses SplitMix64 seeded lazily from `(self_cap, fencing_epoch, now_ms)` in the active
//! [`ExoEnv`](crate::sys::pal::abi::ExoEnv).

use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::sys::pal::abi;

static RNG_SEEDED: AtomicBool = AtomicBool::new(false);
static RNG_STATE: AtomicU64 = AtomicU64::new(0);

#[inline]
fn next_u64() -> u64 {
    if !RNG_SEEDED.load(Ordering::Acquire) {
        let (self_cap, fencing_epoch, now_ms) = abi::entropy_tuple();
        let seed = abi::seed_from_env(self_cap, fencing_epoch, now_ms);
        if RNG_SEEDED
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            RNG_STATE.store(seed, Ordering::Release);
        }
    }
    let mut cur = RNG_STATE.load(Ordering::Acquire);
    loop {
        let mut next = cur;
        let out = abi::splitmix64_next(&mut next);
        match RNG_STATE.compare_exchange_weak(cur, next, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => return out,
            Err(observed) => cur = observed,
        }
    }
}

pub fn fill_bytes(mut bytes: &mut [u8]) {
    while bytes.len() >= 8 {
        let word = next_u64().to_le_bytes();
        bytes[..8].copy_from_slice(&word);
        bytes = &mut bytes[8..];
    }
    if !bytes.is_empty() {
        let word = next_u64().to_le_bytes();
        bytes.copy_from_slice(&word[..bytes.len()]);
    }
}
