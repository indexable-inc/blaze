//! Stack mappings retain their guard page until sigaltstack has been disabled.

#[cfg(unix)]
use blaze_sys::posix::io::{MapFlags, Prot, mmap_anonymous, mprotect, munmap};
#[cfg(unix)]
use core::{ffi::c_void, ptr::NonNull};

#[cfg(windows)]
pub(in crate::sys) use blaze_sys::windows::system::get_system_info as system_info;

#[cfg(unix)]
pub(in crate::sys) fn os_page_size() -> usize {
    use blaze_sys::facts::Aux;
    static PAGE: crate::sync::OnceLock<usize> = crate::sync::OnceLock::new();
    *PAGE.get_or_init(|| {
        #[cfg(target_os = "macos")]
        let facts = Aux::from_system();
        #[cfg(target_os = "linux")]
        let facts = match Aux::from_prctl() {
            // Kernels before 6.4 do not recognize PR_GET_AUXV.
            Err(blaze_sys::facts::AuxError::Prctl(blaze_sys::Errno::Inval)) => Aux::from_proc(),
            result => result,
        };
        facts.unwrap_or_else(|e| panic!("cannot determine page size: {e}")).page_size()
    })
}

/// A non-null address must designate an unused, page-aligned part of the
/// calling thread's stack which may be replaced. The first page is the guard.
#[cfg(unix)]
pub(in crate::sys) unsafe fn map_stack(at: *mut c_void, len: usize, page: usize) -> *mut c_void {
    let hint = NonNull::new(at.cast::<u8>());
    let flags = if hint.is_some() {
        MapFlags::FIXED
    } else {
        #[cfg(target_os = "linux")]
        {
            MapFlags::STACK
        }
        #[cfg(target_os = "macos")]
        {
            MapFlags::NONE
        }
    };
    // SAFETY: only a caller-owned region is replaced by FIXED.
    let base = unsafe { mmap_anonymous(hint, len, Prot::READ.with(Prot::WRITE), flags) }
        .unwrap_or_else(|e| panic!("failed to map stack: {e:?}"));
    // SAFETY: this mapping contains at least the guard page.
    unsafe { mprotect(base, page, Prot::NONE) }
        .unwrap_or_else(|e| panic!("failed to protect stack guard: {e:?}"));
    base.as_ptr().cast()
}

/// The complete mapping, including its guard, must be unused.
#[cfg(unix)]
pub(in crate::sys) unsafe fn unmap_stack(at: *mut c_void, len: usize) {
    // SAFETY: the caller passes the original non-null mapping base and size.
    unsafe { munmap(NonNull::new_unchecked(at.cast()), len) }
        .unwrap_or_else(|e| panic!("failed to unmap stack: {e:?}"));
}

#[cfg(windows)]
pub(in crate::sys) fn os_page_size() -> usize {
    system_info().dwPageSize as usize
}

/// Keep the heap fast path for ordinary blocks. Over-aligned page allocations
/// use the same layout decision on release, including after realloc_fallback.
#[cfg(windows)]
pub(in crate::sys) fn uses_pages(layout: crate::alloc::Layout) -> bool {
    layout.align() >= os_page_size()
}

#[cfg(windows)]
pub(in crate::sys) fn allocate_pages(bytes: usize) -> *mut u8 {
    use blaze_sys::windows::memory::{Allocation, Protect, virtual_alloc};
    let kind = Allocation::RESERVE.with(Allocation::COMMIT);
    // SAFETY: a null address requests a fresh, zero-filled reservation.
    unsafe { virtual_alloc(core::ptr::null_mut(), bytes, kind, Protect::ReadWrite) }
        .map_or(core::ptr::null_mut(), |base| base.as_ptr().cast())
}

#[cfg(windows)]
pub(in crate::sys) unsafe fn release_pages(base: *mut u8) {
    use blaze_sys::windows::memory::{MemFree, virtual_free};
    // SAFETY: the allocator recovered the original live reservation from its header.
    let base = unsafe { core::ptr::NonNull::new_unchecked(base.cast()) };
    // GlobalAlloc cannot return a deallocation error or unwind.
    if unsafe { virtual_free(base, MemFree::Release) }.is_err() {
        crate::process::abort();
    }
}

#[cfg(all(test, windows))]
#[test]
fn virtual_page_round_trip() {
    use crate::sys::alloc::{alloc_zeroed, dealloc};
    let page = os_page_size();
    let Ok(layout) = crate::alloc::Layout::from_size_align(page, page) else {
        panic!("invalid system page size");
    };
    // SAFETY: use the same nonzero layout to allocate and release the block.
    unsafe {
        let ptr = alloc_zeroed(layout);
        assert!(!ptr.is_null());
        assert_eq!(ptr.addr() % page, 0);
        assert_eq!(ptr.read(), 0);
        dealloc(ptr, layout);
    }
}

#[cfg(all(test, unix))]
#[test]
fn stack_page_round_trip() -> Result<(), blaze_sys::Errno> {
    use blaze_sys::posix::io::{Advice, madvise};
    let page = os_page_size();
    assert!(page.is_power_of_two());
    // SAFETY: the second page is writable and never registered as a signal stack.
    unsafe {
        let base = map_stack(core::ptr::null_mut(), 2 * page, page);
        let data = NonNull::new_unchecked(base.cast::<u8>().add(page));
        let result = madvise(data, page, Advice::Normal);
        unmap_stack(base, 2 * page);
        result
    }
}
