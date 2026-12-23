//! Apple libdispatch. A permit may outlive the gate and return on another thread.
#![no_std]
#![cfg(target_vendor = "apple")]

type Object = *mut core::ffi::c_void;

unsafe extern "C" {
    #[link_name = "_dispatch_main_q"]
    static MAIN: core::ffi::c_void;
    fn dispatch_async(queue: *const core::ffi::c_void, block: Object);
    fn dispatch_after(time: u64, queue: *const core::ffi::c_void, block: Object);
    fn dispatch_time(base: u64, nanos: i64) -> u64;
    fn dispatch_semaphore_create(value: isize) -> Object;
    fn dispatch_semaphore_wait(object: Object, timeout: u64) -> isize;
    fn dispatch_semaphore_signal(object: Object) -> isize;
    fn dispatch_retain(object: Object);
    fn dispatch_release(object: Object);
}

#[derive(Debug, PartialEq, Eq)]
pub struct DelayOutOfRange;

fn nanos(delay: core::time::Duration) -> Result<i64, DelayOutOfRange> {
    i64::try_from(delay.as_nanos()).map_err(|_| DelayOutOfRange)
}

/// Dispatch copies the block before returning. A zero delay still queues it.
///
/// # Safety
/// Pass a live, copyable Objective-C void block with no arguments. Its captures
/// must be safe to transfer to the main thread and live until the copy is released.
pub unsafe fn enqueue_main(block: Object, delay: core::time::Duration) -> Result<(), DelayOutOfRange> {
    let queue = &raw const MAIN;
    if delay.is_zero() {
        // SAFETY: process-lifetime main queue and caller's block contract.
        unsafe { dispatch_async(queue, block) };
    } else {
        // SAFETY: DISPATCH_TIME_NOW is zero. FOREVER cannot be scheduled.
        let when = unsafe { dispatch_time(0, nanos(delay)?) };
        if when == u64::MAX {
            return Err(DelayOutOfRange);
        }
        // SAFETY: finite deadline, same queue and block contract.
        unsafe { dispatch_after(when, queue, block) };
    }
    Ok(())
}

pub struct Gate(core::ptr::NonNull<core::ffi::c_void>);
pub struct Permit { gate: Gate }

#[derive(Debug)]
pub struct WaitError(pub isize);

// SAFETY: Dispatch synchronizes the count and ownership across threads,
// including signals from threads other than the one that waited.
unsafe impl Send for Gate {}
unsafe impl Sync for Gate {}

impl Gate {
    pub fn new() -> Option<Self> {
        // SAFETY: a positive count and one owned reference on success.
        core::ptr::NonNull::new(unsafe { dispatch_semaphore_create(1) }).map(Self)
    }

    pub fn acquire(&self) -> Result<Permit, WaitError> {
        self.wait(u64::MAX)
    }

    fn wait(&self, deadline: u64) -> Result<Permit, WaitError> {
        let object = self.0.as_ptr();
        // SAFETY: self keeps the semaphore alive throughout the wait.
        let status = unsafe { dispatch_semaphore_wait(object, deadline) };
        if status != 0 {
            return Err(WaitError(status));
        }
        // SAFETY: the permit owns this extra reference until after it signals.
        unsafe { dispatch_retain(object) };
        Ok(Permit { gate: Gate(self.0) })
    }
}

impl Drop for Permit {
    fn drop(&mut self) {
        // SAFETY: each permit balances one successful wait, exactly once.
        unsafe { dispatch_semaphore_signal(self.gate.0.as_ptr()) };
    }
}

impl Drop for Gate {
    fn drop(&mut self) {
        // SAFETY: each handle owns one create or retain.
        unsafe { dispatch_release(self.0.as_ptr()) };
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn only_one_permit_until_completion() {
        let gate = super::Gate::new().unwrap();
        let first = gate.wait(0).unwrap();
        assert!(gate.wait(0).is_err());
        drop(first);
        let last = gate.wait(0).unwrap();
        drop(gate);
        drop(last);
    }

    #[test]
    fn delay_must_fit_signed_nanoseconds() {
        assert_eq!(super::nanos(core::time::Duration::MAX), Err(super::DelayOutOfRange));
        assert_eq!(super::nanos(core::time::Duration::from_millis(1)), Ok(1_000_000));
    }
}
