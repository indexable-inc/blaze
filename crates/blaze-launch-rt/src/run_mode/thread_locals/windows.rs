//! Hosted Windows ARM64 TLS. The host PE owns ROOT. Only a scoped guest entry
//! thread can use it, and its parent owns the copies until the OS join has
//! finished running guest TLS destructors. There is no process-wide FLS key
//! or callback into executable memory that may later be unmapped.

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
    let owner = Mutex::new(Copies { descriptor: 0, slots: Vec::new() });
    entry_thread::run(stack_bytes, || {
        ROOT.set(&owner);
        entry()
    })
}

struct Copies {
    descriptor: usize,
    slots: Vec<Option<Slot>>,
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
