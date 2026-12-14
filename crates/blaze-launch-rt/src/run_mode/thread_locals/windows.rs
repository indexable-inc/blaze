//! Hosted Windows ARM64 TLS. The host PE owns ROOT. Only a scoped guest entry
//! thread can use it, and its parent owns the copies until the OS join has
//! finished running guest TLS destructors. Guest std uses a process-wide
//! FLS key. Its unload hook must run while the entry can still call guest
//! code, before the code holding the FLS destructor disappears.

use core::cell::Cell;
use core::ptr;
use std::sync::Mutex;
use std::vec::Vec;

use blaze_code::tls::{CAP, DESC_VARS, ROW_ALIGN, ROW_BYTES, ROW_INIT, ROW_INIT_LEN, ROW_SIZE};
use blaze_sys::windows::foundation::{GetLastError, set_last_error};

use super::ThreadKey;
use super::super::in_process::entry_thread;

#[thread_local]
static ROOT: Cell<*const Mutex<Copies>> = Cell::new(ptr::null());

pub(super) fn key() -> ThreadKey {
    ThreadKey { key: 0, root: get as *const () as u64 }
}

/// No pointer to a guest stack frame escapes into a thread destructor. ROOT
/// vanishes with the OS thread, even if the entry panics. The join always
/// happens before this scope can drop the backing storage.
pub(in super::super) fn run<R: Send>(
    stack_bytes: usize,
    entry: impl FnOnce() -> R + Send,
) -> Result<R, &'static str> {
    let owner = Mutex::new(Copies { descriptor: 0, slots: Vec::new(), callbacks: None });
    entry_thread::run(stack_bytes, || {
        ROOT.set(&owner);
        entry()
    })
}

struct Copies {
    descriptor: usize,
    slots: Vec<Option<Slot>>,
    // Closed before guest entry and during the OS thread's final TLS cleanup.
    callbacks: Option<Vec<unsafe extern "C" fn()>>,
}

/// Guest std's Windows TLS guard registers free_fls_key_at_exit here. Never
/// hand a pointer to a guest thunk to the process CRT. A successful caller
/// must keep the non-unwinding callback valid until this entry finishes.
pub(in super::super) unsafe extern "C" fn atexit(callback: Option<unsafe extern "C" fn()>) -> i32 {
    let Some(callback) = callback else { return 1 };
    // SAFETY: only run installs ROOT, and its owner outlives the OS thread.
    let Some(owner) = (unsafe { ROOT.get().as_ref() }) else { return 1 };
    let Ok(mut copies) = owner.try_lock() else { return 1 };
    let Some(callbacks) = &mut copies.callbacks else { return 1 };
    if callbacks.try_reserve(1).is_err() {
        return 1;
    }
    callbacks.push(callback);
    0
}

/// Only the single adopted entry thread may register or invoke callbacks.
/// Keep the queue open during draining so a callback can register another
/// one. Close it before the host drops its table or starts thread teardown.
pub(in super::super) fn with_exit_callbacks<R>(entry: impl FnOnce() -> R) -> R {
    struct Drain<'a>(&'a Mutex<Copies>);
    impl Drop for Drain<'_> {
        fn drop(&mut self) {
            loop {
                let callback = {
                    let Ok(mut copies) = self.0.try_lock() else { std::process::abort() };
                    let Some(callback) = copies.callbacks.as_mut().and_then(Vec::pop) else {
                        copies.callbacks = None;
                        return;
                    };
                    callback
                };
                // SAFETY: atexit requires callbacks valid for this entry.
                // The lock is released before any TLS lookup, lazy call,
                // FLS destructor or nested atexit registration.
                unsafe { callback() };
            }
        }
    }
    // SAFETY: run joins this thread before dropping the owner.
    let Some(owner) = (unsafe { ROOT.get().as_ref() }) else { std::process::abort() };
    {
        let Ok(mut copies) = owner.try_lock() else { std::process::abort() };
        if copies.callbacks.is_some() {
            std::process::abort();
        }
        copies.callbacks = Some(Vec::new());
    }
    let _drain = Drain(owner);
    entry()
}

struct Slot {
    bytes: Vec<u8>,
    start: usize,
}

impl Slot {
    fn address(&mut self) -> *mut u8 {
        self.bytes.as_mut_ptr().wrapping_add(self.start)
    }
}

/// Read only immutable words. The control thread can still be raising DESC_COUNT
/// for another record while a previously published record uses this descriptor.
unsafe fn word(base: *const u8, offset: i32) -> usize {
    // SAFETY: the caller passes a validated descriptor or published VarRow and
    // the corresponding word offset from blaze_code::tls.
    unsafe { base.offset(offset as isize).cast::<usize>().read_unaligned() }
}

impl Copies {
    /// SAFETY: the descriptor and this index's row and template are live for
    /// the guest run. Publication of the record follows publication of its row.
    unsafe fn resolve(&mut self, desc: *const u8, index: usize) -> Option<*mut u8> {
        if desc.is_null() || index >= CAP as usize {
            return None;
        }
        if self.descriptor == 0 {
            self.descriptor = desc.addr();
        }
        if self.descriptor != desc.addr() {
            return None;
        }
        if self.slots.len() <= index {
            self.slots.try_reserve(index + 1 - self.slots.len()).ok()?;
            self.slots.resize_with(index + 1, || None);
        }
        let slot = &mut self.slots[index];
        if let Some(copy) = slot {
            return Some(copy.address());
        }

        // SAFETY: the descriptor reserves CAP rows. This immutable row was
        // installed by index_word before the code naming it became callable.
        let (size, align, init, used) = unsafe {
            let rows = ptr::with_exposed_provenance::<u8>(word(desc, DESC_VARS));
            let row = rows.add(index * ROW_BYTES);
            (word(row, ROW_SIZE), word(row, ROW_ALIGN), word(row, ROW_INIT), word(row, ROW_INIT_LEN))
        };
        if !align.is_power_of_two() || used > size || (used != 0 && init == 0) {
            return None;
        }
        // Growing the slot directory never moves a copy. Reserve a real
        // aligned address even for a zero-sized thread-local.
        let len = size.max(1).checked_add(align - 1)?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len).ok()?;
        bytes.resize(len, 0u8);
        let start = bytes.as_ptr().addr().wrapping_neg() & (align - 1);
        let copy = slot.insert(Slot { bytes, start });
        if used != 0 {
            // SAFETY: the read-only template supplies used bytes. start < align
            // and used <= size, so this fresh allocation has room for them.
            unsafe { ptr::copy_nonoverlapping(ptr::with_exposed_provenance(init), copy.address(), used) };
        }
        Some(copy.address())
    }
}

/// The code generator calls this as a non-unwinding two-argument C function.
/// Invalid descriptors, allocation failure and unregistered guest threads
/// cannot safely return a usable address.
unsafe extern "C" fn get(desc: *const u8, index: usize) -> *mut u8 {
    // SAFETY: reads the calling thread's last error. Lazy allocation may change it.
    let saved = unsafe { GetLastError() };
    // SAFETY: run installed the pointer on this thread only. The parent cannot
    // drop owner until the thread exits, including all its TLS destructors.
    let Some(owner) = (unsafe { ROOT.get().as_ref() }) else { std::process::abort() };
    let result = {
        let Ok(mut copies) = owner.try_lock() else { std::process::abort() };
        // SAFETY: only hosted records with a published descriptor and index call get.
        unsafe { copies.resolve(desc, index) }
    };
    let Some(address) = result else { std::process::abort() };
    set_last_error(saved);
    address
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_code::tls::{DESC_BYTES, descriptor, var_row};

    #[test]
    fn windows_atexit_is_entry_scoped_and_drains_nested_callbacks_first() {
        use crate::run_mode::{Bind, Dlsym, LauncherOwn};
        use std::sync::atomic::{AtomicU32, Ordering};
        static ORDER: AtomicU32 = AtomicU32::new(0);

        fn record(digit: u32) {
            // Only the guest thread writes, and the test reads after join.
            ORDER.store(10 * ORDER.load(Ordering::Relaxed) + digit, Ordering::Relaxed);
        }
        extern "C" fn first() { record(1); }
        extern "C" fn nested() { record(3); }
        extern "C" fn second() {
            record(2);
            // SAFETY: nested is a permanent, non-unwinding function.
            if unsafe { atexit(Some(nested)) } != 0 {
                record(9);
            }
        }

        let mut bind = LauncherOwn::new(Dlsym);
        assert_eq!(bind.intercept("atexit"), Some(atexit as *const () as u64));
        // SAFETY: first is a permanent, non-unwinding function.
        assert_ne!(unsafe { atexit(Some(first)) }, 0);
        run(2 << 20, || {
            // SAFETY: all callbacks have static lifetime. Null is refused.
            assert_ne!(unsafe { atexit(Some(first)) }, 0);
            with_exit_callbacks(|| unsafe {
                assert_ne!(atexit(None), 0);
                assert_eq!(atexit(Some(first)), 0);
                assert_eq!(atexit(Some(second)), 0);
                assert_eq!(ORDER.load(Ordering::Relaxed), 0);
            });
            // SAFETY: first outlives the thread. ROOT is still live but the
            // closed queue must not retain any late callback.
            assert_ne!(unsafe { atexit(Some(first)) }, 0);
        }).expect("guest joined");
        assert_eq!(ORDER.load(Ordering::Relaxed), 231);
        run(2 << 20, || with_exit_callbacks(|| {})).expect("next guest joined");
        assert_eq!(ORDER.load(Ordering::Relaxed), 231);
    }

    #[test]
    fn windows_hosted_tls_first_access_from_destructor() {
        use std::cell::OnceCell;
        use std::sync::atomic::{AtomicU8, Ordering};
        static SEEN: AtomicU8 = AtomicU8::new(0);
        struct OnExit(*const u8);
        impl Drop for OnExit {
            fn drop(&mut self) {
                // SAFETY: the owner keeps the header, row and byte alive through join.
                SEEN.store(unsafe { get(self.0, 0).read() }, Ordering::Release);
            }
        }
        std::thread_local! {
            static END: OnceCell<OnExit> = const { OnceCell::new() };
        }
        let byte = 73u8;
        let row = var_row(1, 1, ptr::from_ref(&byte).expose_provenance() as u64, 1);
        let header = descriptor(0, key().root, 1, CAP, row.as_ptr().expose_provenance() as u64);
        run(2 << 20, || {
            END.with(|slot| assert!(slot.set(OnExit(header.as_ptr())).is_ok()));
        }).expect("guest joined");
        assert_eq!(SEEN.load(Ordering::Acquire), 73);
    }

    #[test]
    fn windows_hosted_tls_copies_are_aligned_stable_and_thread_private() {
        let template = [0x51u8, 0x7a];
        let mut rows = [[0u8; ROW_BYTES]; 2];
        rows[0] = var_row(16, 256, template.as_ptr().expose_provenance() as u64, 2);
        rows[1] = var_row(0, 64, 0, 0);
        let header: [u8; DESC_BYTES] = descriptor(0, key().root, 2, CAP, rows.as_ptr().expose_provenance() as u64);
        let guest = || run(2 << 20, || {
            set_last_error(817);
            // SAFETY: both immutable rows and the template live through both joins.
            unsafe {
                let first = get(header.as_ptr(), 0);
                assert_eq!(GetLastError(), 817);
                assert_eq!(first.addr() % 256, 0);
                assert_eq!(first.read(), 0x51);
                assert_eq!(first.add(1).read(), 0x7a);
                assert_eq!(first.add(15).read(), 0);
                first.write(42);
                let second = get(header.as_ptr(), 1);
                assert_eq!(second.addr() % 64, 0);
                assert_ne!(first, second);
                assert_eq!(get(header.as_ptr(), 0), first);
                assert_eq!(first.read(), 42);
            }
        }).expect("guest joined");
        guest();
        guest();
        assert_eq!(template[0], 0x51);
    }
}
