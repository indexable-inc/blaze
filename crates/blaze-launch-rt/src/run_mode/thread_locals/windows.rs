//! Hosted Windows ARM64 TLS. The entry and its CreateThread descendants
//! each own independent copies until their kernel thread handle is signaled.
//! The run shares one exit stack for guest std's process-wide FLS key.

use core::cell::Cell;
use core::ffi::c_void;
use core::ptr;
use std::sync::{Arc, Mutex};
use std::vec::Vec;

use blaze_code::tls::{CAP, DESC_VARS, ROW_ALIGN, ROW_BYTES, ROW_INIT, ROW_INIT_LEN, ROW_SIZE};
use blaze_sys::windows::{Bool, Handle, OwnedHandle};
use blaze_sys::windows::foundation::{
    DUPLICATE_SAME_ACCESS, DuplicateHandle, ERROR_INVALID_PARAMETER, ERROR_NOT_SUPPORTED,
    GetLastError, set_last_error,
};
use blaze_sys::windows::threading::{INFINITE, Wait, get_current_process, wait_for_single_object};

use super::ThreadKey;
use super::super::{Bind, Dlsym, in_process::entry_thread};
use crate::sys::Handoff;
use crate::table::{Birth, Shared};

#[thread_local]
static ROOT: Cell<*const Mutex<Copies>> = Cell::new(ptr::null());
#[thread_local]
static SESSION: Cell<*const Session> = Cell::new(ptr::null());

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
    let owner = Mutex::new(Copies::default());
    entry_thread::run(stack_bytes, || {
        ROOT.set(&owner);
        entry()
    })
}

#[derive(Default)]
struct Copies {
    descriptor: usize,
    slots: Vec<Option<Slot>>,
}

struct Session {
    shared: Arc<Shared>,
    state: Mutex<State>,
}

#[derive(Default)]
struct State {
    callbacks: Vec<unsafe extern "C" fn()>,
    children: Vec<(OwnedHandle, Arc<Child>)>,
    closing: bool,
}

struct Child {
    copies: Mutex<Copies>,
    birth: Birth,
    start: Handoff<Option<Start>>,
}

type Routine = unsafe extern "system" fn(*mut c_void) -> u32;
type CreateThread = unsafe extern "system" fn(*const c_void, usize, Option<Routine>, *mut c_void, u32, *mut u32) -> Handle;
const STACK_RESERVATION: u32 = 0x0001_0000;

struct Start {
    session: *const Session,
    routine: Routine,
    argument: *mut c_void,
}

// SAFETY: Drain pins the shared session until every child exits. The caller
// of CreateThread transfers the argument to precisely this routine.
unsafe impl Send for Start {}

unsafe extern "system" fn start_child(arg: *mut c_void) -> u32 {
    // SAFETY: launch retains the allocation until ownership passes to Drain.
    let child = unsafe { &*arg.cast::<Child>() };
    let Some(start) = child.start.take() else { return 0 };
    ROOT.set(&child.copies);
    SESSION.set(start.session);
    // SAFETY: the routine receives its argument once. Do not clear the birth
    // or either TLS pointer on return: FLS cleanup can still enter the JIT.
    unsafe {
        child.birth.enter_until_join();
        (start.routine)(start.argument)
    }
}

fn duplicate(source: Handle) -> Result<OwnedHandle, u32> {
    let process = get_current_process();
    let mut copy = Handle::NULL;
    // SAFETY: source is our live OS handle. copy receives a fresh handle
    // in the same process, with inheritance disabled.
    unsafe {
        if !DuplicateHandle(process, source, process, &raw mut copy, 0, Bool::FALSE, DUPLICATE_SAME_ACCESS).is_true() {
            return Err(GetLastError());
        }
        Ok(OwnedHandle::from_raw(copy))
    }
}

/// Intercept std's null-security-attributes, non-suspended CreateThread.
/// The caller supplies a valid Windows start routine, argument and optional
/// writable thread ID. Only scoped guests whose workers terminate can use it.
pub(in super::super) unsafe extern "system" fn create_thread(
    attributes: *const c_void,
    stack: usize,
    routine: Option<Routine>,
    argument: *mut c_void,
    flags: u32,
    id: *mut u32,
) -> Handle {
    let result = if !attributes.is_null() || flags & !STACK_RESERVATION != 0 {
        Err(ERROR_NOT_SUPPORTED)
    } else if let Some(routine) = routine {
        // SAFETY: installed only by the entry and start_child. Drain keeps
        // the session live through all descendants and every exit callback.
        unsafe { launch(Start { session: SESSION.get(), routine, argument }, stack, flags, id, duplicate) }
    } else {
        Err(ERROR_INVALID_PARAMETER)
    };
    match result {
        Ok(handle) => handle.into_raw(),
        Err(code) => {
            set_last_error(code);
            Handle::NULL
        }
    }
}

unsafe fn launch(
    start: Start,
    stack: usize,
    flags: u32,
    id: *mut u32,
    copy: fn(Handle) -> Result<OwnedHandle, u32>,
) -> Result<OwnedHandle, u32> {
    // SAFETY: caller supplies this thread's scoped session or null.
    let session = unsafe { start.session.as_ref() }.ok_or(ERROR_NOT_SUPPORTED)?;
    if session.state.lock().unwrap_or_else(|_| std::process::abort()).closing {
        return Err(ERROR_NOT_SUPPORTED);
    }
    let address = Dlsym.address("kernel32.dll!CreateThread", c"kernel32.dll!CreateThread")
        .map_err(|_| ERROR_NOT_SUPPORTED)?;
    // SAFETY: the pinned system export has exactly the Windows CreateThread ABI.
    let create = unsafe { core::mem::transmute::<u64, CreateThread>(address) };
    let child = Arc::new(Child {
        copies: Mutex::new(Copies::default()),
        birth: session.shared.birth(),
        start: Handoff::new(),
    });
    let mut thread_id = 0;
    // SAFETY: child is pinned by our Arc and then by the session. The
    // trampoline waits for us before touching any guest-owned memory.
    let handle = unsafe {
        let handle = create(ptr::null(), stack, Some(start_child), Arc::as_ptr(&child).cast_mut().cast(), flags, &raw mut thread_id);
        if handle.is_null() {
            return Err(GetLastError());
        }
        OwnedHandle::from_raw(handle)
    };
    let guest = copy(handle.handle());
    {
        let mut state = session.state.lock().unwrap_or_else(|_| std::process::abort());
        // Bound handle growth for repeated spawn/join without waiting here.
        while let Some((previous, _)) = state.children.last() {
            if !matches!(wait_for_single_object(previous.handle(), 0), Ok(Wait::Signaled)) {
                break;
            }
            state.children.pop();
        }
        state.children.push((handle, Arc::clone(&child)));
    }
    // Even a cancelled child is joined. Do not wait synchronously here:
    // CreateThread can be called from inside an OS thread exit callback.
    if guest.is_ok() {
        if !id.is_null() {
            // SAFETY: caller supplied a writable thread ID for this call.
            unsafe { id.write(thread_id) };
        }
        child.start.put(Some(start));
    } else {
        // std reclaims the argument on failure. Never hand it to the child.
        child.start.put(None);
    }
    guest
}

/// Guest std's Windows TLS guard registers free_fls_key_at_exit here. Never
/// hand a pointer to a guest thunk to the process CRT. A successful caller
/// must keep the non-unwinding callback valid until this entry finishes.
pub(in super::super) unsafe extern "C" fn atexit(callback: Option<unsafe extern "C" fn()>) -> i32 {
    let Some(callback) = callback else { return 1 };
    // SAFETY: Drain outlives each worker and clears SESSION before returning.
    let Some(session) = (unsafe { SESSION.get().as_ref() }) else { return 1 };
    let Ok(mut state) = session.state.lock() else { return 1 };
    if state.callbacks.try_reserve(1).is_err() {
        return 1;
    }
    state.callbacks.push(callback);
    0
}

/// A new child can only be started by the entry, a queued worker or the
/// worker currently being joined. After the last join the queue stays empty.
/// Close creation before freeing guest FLS keys, allowing nested atexit.
pub(in super::super) fn with_exit_callbacks<R>(shared: &Arc<Shared>, entry: impl FnOnce() -> R) -> R {
    struct Drain<'a>(&'a Session);
    impl Drop for Drain<'_> {
        fn drop(&mut self) {
            loop {
                let child = {
                    let mut state = self.0.state.lock().unwrap_or_else(|_| std::process::abort());
                    let Some(child) = state.children.pop() else {
                        state.closing = true;
                        break;
                    };
                    child
                };
                // No session lock held across waits, destructors or callbacks.
                // A failed wait cannot prove it is safe to unmap the JIT.
                if !matches!(wait_for_single_object(child.0.handle(), INFINITE), Ok(Wait::Signaled)) {
                    std::process::abort();
                }
                drop(child);
            }
            loop {
                let callback = self.0.state.lock().unwrap_or_else(|_| std::process::abort()).callbacks.pop();
                let Some(callback) = callback else { break };
                // SAFETY: atexit requires callbacks valid for this entry.
                unsafe { callback() };
            }
            SESSION.set(ptr::null());
        }
    }
    if ROOT.get().is_null() || !SESSION.get().is_null() {
        std::process::abort();
    }
    let session = Session { shared: Arc::clone(shared), state: Mutex::new(State::default()) };
    SESSION.set(&session);
    let _drain = Drain(&session);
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
    // SAFETY: the entry or child trampoline installed this thread's pointer.
    // The parent retains its owner through the last OS thread destructor.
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
    use std::sync::atomic::{AtomicU32, Ordering};
    use crate::run_mode::LauncherOwn;
    use crate::table::{Event, Told};

    fn shared() -> Arc<Shared> {
        let heap = blaze_own::testing::heap();
        let waiters = crate::stub_wait::Waiters::reserve(core::num::NonZeroU32::MIN).expect("waiters");
        Arc::new(Shared::new(0, 0, 0, 0, 0..0, waiters, heap.shared()))
    }

    #[test]
    fn windows_create_thread_refuses_unsafe_starts() {
        static RAN: AtomicU32 = AtomicU32::new(0);
        extern "system" fn unexpected(_: *mut c_void) -> u32 {
            RAN.fetch_add(1, Ordering::Relaxed);
            0
        }
        let mut bind = LauncherOwn::new(Dlsym);
        let mut restricted = LauncherOwn::new(crate::run_mode::Table::no_data(blaze_comptime_sys::Os::Linux));
        for name in ["CreateThread", "kernel32.dll!CreateThread", "KERNEL32.DLL!CreateThread"] {
            assert_eq!(bind.intercept(name), Some(create_thread as *const () as u64));
            assert_eq!(restricted.intercept(name), None);
        }
        assert_eq!(bind.intercept("other.dll!CreateThread"), None);
        assert_eq!(bind.intercept("kernel32.dll!createthread"), None);

        let shared = shared();
        run(2 << 20, || {
            // SAFETY: static routine, no guest data. Missing session and
            // suspended starts are rejected before creating an OS thread.
            unsafe {
                assert!(create_thread(ptr::null(), 0, Some(unexpected), ptr::null_mut(), 0, ptr::null_mut()).is_null());
                assert_eq!(GetLastError(), ERROR_NOT_SUPPORTED);
            }
            with_exit_callbacks(&shared, || unsafe {
                assert!(create_thread(ptr::null(), 0, Some(unexpected), ptr::null_mut(), 4, ptr::null_mut()).is_null());
                assert_eq!(GetLastError(), ERROR_NOT_SUPPORTED);
                assert!(create_thread(ptr::null(), 0, None, ptr::null_mut(), 0, ptr::null_mut()).is_null());
                assert_eq!(GetLastError(), ERROR_INVALID_PARAMETER);
                // Simulate DuplicateHandle failure after the OS thread is running.
                let start = Start { session: SESSION.get(), routine: unexpected, argument: ptr::null_mut() };
                let mut id = 0;
                assert!(matches!(launch(start, 0, 0, &raw mut id, |_| Err(1234)), Err(1234)));
                assert_eq!(id, 0);
            });
        }).expect("guest joined");
        assert_eq!(RAN.load(Ordering::Relaxed), 0);
        let Some(Event::Thread(Told::Began { thread, .. })) = shared.next() else { panic!("no birth") };
        assert!(matches!(shared.next(), Some(Event::Thread(Told::Ended { thread: end })) if end == thread));
        assert!(shared.next().is_none());
    }

    #[test]
    fn windows_children_keep_tls_live_through_exit() {
        static SEEN: AtomicU32 = AtomicU32::new(0);
        struct OnExit(*const u8);
        impl Drop for OnExit {
            fn drop(&mut self) {
                // SAFETY: the descriptor lives through the final OS join.
                SEEN.fetch_add(u32::from(unsafe { get(self.0, 0).read() }), Ordering::Relaxed);
            }
        }
        std::thread_local! {
            static END: std::cell::OnceCell<OnExit> = const { std::cell::OnceCell::new() };
        }
        extern "C" fn after_children() {
            // Both destructors have run. Creation is closed even though
            // registration of another atexit callback is still allowed.
            // SAFETY: never passes the null argument to a guest on success.
            let handle = unsafe { create_thread(ptr::null(), 0, Some(never), ptr::null_mut(), 0, ptr::null_mut()) };
            if handle.is_null() && SEEN.load(Ordering::Relaxed) == 73 {
                SEEN.store(100, Ordering::Relaxed);
            }
        }
        extern "system" fn never(_: *mut c_void) -> u32 { 0 }

        fn detach(routine: Routine, argument: *mut c_void) -> bool {
            let mut id = 0;
            // SAFETY: the descriptor lives in the test through every join.
            unsafe {
                let child = create_thread(ptr::null(), 2 << 20, Some(routine), argument, STACK_RESERVATION, &raw mut id);
                if child.is_null() {
                    return false;
                }
                drop(OwnedHandle::from_raw(child));
            }
            id != 0
        }
        extern "system" fn nested(arg: *mut c_void) -> u32 {
            // SAFETY: the caller passes the live descriptor. Each worker
            // must begin with the template, independent of both parents.
            unsafe {
                let value = get(arg.cast(), 0);
                if value.read() == 7 {
                    value.write(31);
                    END.with(|slot| { let _ = slot.set(OnExit(arg.cast())); });
                }
            }
            0
        }
        extern "system" fn worker(arg: *mut c_void) -> u32 {
            // SAFETY: same descriptor as nested, permanent exit callback.
            unsafe {
                let value = get(arg.cast(), 0);
                if value.read() == 7 {
                    value.write(42);
                    if atexit(Some(after_children)) == 0 && detach(nested, arg) {
                        END.with(|slot| { let _ = slot.set(OnExit(arg.cast())); });
                    }
                }
            }
            0
        }
        let byte = 7u8;
        let row = var_row(1, 1, ptr::from_ref(&byte).expose_provenance() as u64, 1);
        let header = descriptor(0, key().root, 1, CAP, row.as_ptr().expose_provenance() as u64);
        let shared = shared();
        run(2 << 20, || {
            with_exit_callbacks(&shared, || {
                // SAFETY: the descriptor and immutable template outlive the session.
                unsafe { get(header.as_ptr(), 0).write(17) };
                assert!(detach(worker, header.as_ptr().cast_mut().cast()));
            });
            // SAFETY: ROOT and the descriptor are still alive on entry.
            assert_eq!(unsafe { get(header.as_ptr(), 0).read() }, 17);
        }).expect("guest joined");
        assert_eq!(SEEN.load(Ordering::Relaxed), 100);
    }

    #[test]
    fn windows_atexit_is_entry_scoped_and_drains_nested_callbacks_first() {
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
            with_exit_callbacks(&shared(), || unsafe {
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
        run(2 << 20, || with_exit_callbacks(&shared(), || {})).expect("next guest joined");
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
