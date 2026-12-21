use crate::sync::atomic::{Atomic, Ordering::Relaxed};
use crate::time::{Duration, Instant};

pub type Futex = Atomic<Primitive>;
pub type Primitive = u32;
pub type SmallFutex = Atomic<SmallPrimitive>;
pub type SmallPrimitive = u32;

const SIZE: usize = size_of::<Primitive>();

/// Returns false only on timeout. Durations beyond Darwin's range wait indefinitely.
pub fn futex_wait(futex: &Atomic<u32>, expected: u32, timeout: Option<Duration>) -> bool {
    if futex.load(Relaxed) != expected {
        return true;
    }

    let addr = futex.as_ptr().cast();
    let flags = libc::OS_SYNC_WAIT_ON_ADDRESS_NONE;
    let mut nanos = timeout.and_then(|d| u64::try_from(d.as_nanos()).ok());
    let timer = nanos.map(|ns| (Instant::now(), ns));
    loop {
        // SAFETY: The atomic remains live and naturally aligned for the entire wait.
        let r = match nanos {
            // Darwin rejects a zero timeout with EINVAL.
            Some(0) => return futex.load(Relaxed) != expected,
            Some(ns) => unsafe {
                libc::os_sync_wait_on_address_with_timeout(
                    addr,
                    expected.into(),
                    SIZE,
                    flags,
                    libc::OS_CLOCK_MACH_ABSOLUTE_TIME,
                    ns,
                )
            },
            None => unsafe { libc::os_sync_wait_on_address(addr, expected.into(), SIZE, flags) },
        };
        match (r < 0).then(crate::sys::io::errno) {
            Some(libc::ETIMEDOUT) => return false,
            Some(libc::EINTR | libc::EFAULT) => {
                if futex.load(Relaxed) != expected {
                    return true;
                }
                if let Some((start, budget)) = timer {
                    nanos = Some(budget.saturating_sub(
                        u64::try_from(start.elapsed().as_nanos()).unwrap_or(u64::MAX),
                    ));
                }
            }
            _ => return true,
        }
    }
}

pub fn futex_wake(futex: &Atomic<u32>) -> bool {
    // SAFETY: The address and width match the live atomic used by waiters.
    let r = unsafe {
        libc::os_sync_wake_by_address_any(
            futex.as_ptr().cast(),
            SIZE,
            libc::OS_SYNC_WAKE_BY_ADDRESS_NONE,
        )
    };
    r == 0
}

pub fn futex_wake_all(futex: &Atomic<u32>) {
    // SAFETY: The address and width match the live atomic used by waiters.
    unsafe {
        libc::os_sync_wake_by_address_all(
            futex.as_ptr().cast(),
            SIZE,
            libc::OS_SYNC_WAKE_BY_ADDRESS_NONE,
        );
    }
}
