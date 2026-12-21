use super::{MIN_ALIGN, realloc_fallback};
use crate::alloc::Layout;
use crate::ptr;

// Used by rustc for checking the definitions of other function with the same symbol names
//
// See the `invalid_runtime_symbols_definitions` lint.
#[cfg(not(test))]
mod runtime_symbols {
    use core::ffi::{c_size_t, c_void};

    unsafe extern "C" {
        #[rustc_canonical_symbol]
        fn malloc(size: c_size_t) -> *mut c_void;

        #[rustc_canonical_symbol]
        fn realloc(ptr: *mut c_void, size: c_size_t) -> *mut c_void;

        #[rustc_canonical_symbol]
        fn free(ptr: *mut c_void);
    }
}

#[cfg(not(all(target_os = "macos", not(miri))))]
#[inline]
pub unsafe fn alloc(layout: Layout) -> *mut u8 {
    // jemalloc provides alignment less than MIN_ALIGN for small allocations.
    // So only rely on MIN_ALIGN if size >= align.
    // Also see <https://github.com/rust-lang/rust/issues/45955> and
    // <https://github.com/rust-lang/rust/issues/62251#issuecomment-507580914>.
    if layout.align() <= MIN_ALIGN && layout.align() <= layout.size() {
        unsafe { libc::malloc(layout.size()) as *mut u8 }
    } else {
        // `posix_memalign` returns a non-aligned value if supplied a very
        // large alignment on older versions of Apple's platforms (unknown
        // exactly which version range, but the issue is definitely
        // present in macOS 10.14 and iOS 13.3).
        //
        // <https://github.com/rust-lang/rust/issues/30170>
        #[cfg(target_vendor = "apple")]
        {
            if layout.align() > (1 << 31) {
                return ptr::null_mut();
            }
        }
        unsafe { aligned_malloc(&layout) }
    }
}

#[cfg(not(all(target_os = "macos", not(miri))))]
#[inline]
pub unsafe fn alloc_zeroed(layout: Layout) -> *mut u8 {
    // See the comment above in `alloc` for why this check looks the way it does.
    if layout.align() <= MIN_ALIGN && layout.align() <= layout.size() {
        unsafe { libc::calloc(layout.size(), 1) as *mut u8 }
    } else {
        let ptr = unsafe { alloc(layout) };
        if !ptr.is_null() {
            unsafe { ptr::write_bytes(ptr, 0, layout.size()) };
        }
        ptr
    }
}

#[cfg(not(all(target_os = "macos", not(miri))))]
#[inline]
pub unsafe fn dealloc(ptr: *mut u8, _layout: Layout) {
    unsafe { libc::free(ptr as *mut libc::c_void) }
}

#[cfg(not(all(target_os = "macos", not(miri))))]
#[inline]
pub unsafe fn realloc(ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
    if layout.align() <= MIN_ALIGN && layout.align() <= new_size {
        unsafe { libc::realloc(ptr as *mut libc::c_void, new_size) as *mut u8 }
    } else {
        unsafe { realloc_fallback(ptr, layout, new_size) }
    }
}

cfg_select! {
    // We use posix_memalign wherever possible, but some targets have very incomplete POSIX coverage
    // so we need a fallback for those.
    any(target_os = "horizon", target_os = "vita") => {
        #[inline]
        unsafe fn aligned_malloc(layout: &Layout) -> *mut u8 {
            unsafe { libc::memalign(layout.align(), layout.size()) as *mut u8 }
        }
    }
    _ => {
        #[inline]
        #[cfg_attr(target_os = "vxworks", allow(unused_unsafe))]
        unsafe fn aligned_malloc(layout: &Layout) -> *mut u8 {
            let mut out = ptr::null_mut();
            // We prefer posix_memalign over aligned_alloc since it is more widely available, and
            // since with aligned_alloc, implementations are making almost arbitrary choices for
            // which alignments are "supported", making it hard to use. For instance, some
            // implementations require the size to be a multiple of the alignment (wasi emmalloc),
            // while others require the alignment to be at least the pointer size (Illumos, macOS).
            // posix_memalign only has one, clear requirement: that the alignment be a multiple of
            // `sizeof(void*)`. Since these are all powers of 2, we can just use max.
            let align = layout.align().max(size_of::<usize>());
            let ret = unsafe { libc::posix_memalign(&mut out, align, layout.size()) };
            if ret != 0 { ptr::null_mut() } else { out as *mut u8 }
        }
    }
}

#[cfg(all(target_os = "macos", not(miri)))]
pub use darwin::{alloc, alloc_zeroed, dealloc, realloc};

#[cfg(all(target_os = "macos", not(miri)))]
mod darwin {
    use super::{Layout, MIN_ALIGN, aligned_malloc, ptr, realloc_fallback};
    use crate::sync::atomic::{AtomicUsize, Ordering};

    // Apple's libmalloc nanozone already serves align <= MIN_ALIGN (16 B) small allocations
    // in ~2.6 ns. Reserve the per-thread freelist strictly for over-aligned small blocks
    // (32/64/128 B alignment, <= 256 B) where posix_memalign costs ~45 ns.
    const SIZES: [usize; 3] = [64, 256, 256];

    #[inline]
    fn aligned_class(size: usize, align: usize) -> Option<usize> {
        Some(match (align, size) {
            (17..=64, 0..=64) => 0,
            (17..=64, 65..=256) => 1,
            (128, 0..=256) => 2,
            _ => return None,
        })
    }

    #[inline]
    fn alignment(index: usize) -> usize {
        if index == 2 { 128 } else { 64 }
    }

    #[derive(Clone, Copy)]
    struct Bin {
        head: *mut u8,
        count: u8,
    }

    struct TlsCache {
        bins: [Bin; SIZES.len()],
    }

    // Encoded pthread_key_t: 0 = uninitialized, 1 = creating, >= 2 = key + 2.
    static KEY: AtomicUsize = AtomicUsize::new(0);
    // Non-null sentinel installed while creating this thread's TlsCache to block re-entrancy.
    const BUSY: *mut libc::c_void = ptr::without_provenance_mut(1);

    #[inline]
    unsafe fn pop(slot: &mut Bin) -> *mut u8 {
        let head = slot.head;
        if !head.is_null() {
            // SAFETY: Every cached block contains an initialized pointer-sized link.
            let next = unsafe { head.cast::<*mut u8>().read() };
            slot.head = next;
            slot.count -= 1;
        }
        head
    }

    unsafe extern "C" fn destroy(raw: *mut libc::c_void) {
        if raw.is_null() || raw == BUSY {
            return;
        }
        // SAFETY: `raw` is a `TlsCache` exclusively owned by this exiting thread's TSD slot.
        // We never touch `#[thread_local]` here, so teardown is immune to dyld TLV ordering.
        let cache = unsafe { &mut *raw.cast::<TlsCache>() };
        for slot in &mut cache.bins {
            loop {
                let block = unsafe { pop(slot) };
                if block.is_null() {
                    break;
                }
                // SAFETY: Unlinked blocks are original posix_memalign pointers.
                unsafe { libc::free(block.cast()) };
            }
        }
        // SAFETY: `raw` was allocated with `libc::calloc`.
        unsafe { libc::free(raw) };
    }

    #[inline]
    fn get_key() -> Option<libc::pthread_key_t> {
        let encoded = KEY.load(Ordering::Acquire);
        if encoded >= 2 { Some((encoded - 2) as libc::pthread_key_t) } else { None }
    }

    #[cold]
    fn init_key() -> Option<libc::pthread_key_t> {
        let encoded = KEY.load(Ordering::Acquire);
        if encoded >= 2 {
            return Some((encoded - 2) as libc::pthread_key_t);
        }
        if encoded != 0 || KEY.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_err()
        {
            return None;
        }
        let mut key = 0;
        // SAFETY: The key outlives every thread and `destroy` matches the pthread destructor ABI.
        let new_encoded = if unsafe { libc::pthread_key_create(&mut key, Some(destroy)) } == 0 {
            key as usize + 2
        } else {
            0
        };
        KEY.store(new_encoded, Ordering::Release);
        if new_encoded >= 2 { Some((new_encoded - 2) as libc::pthread_key_t) } else { None }
    }

    #[inline]
    fn get_cache() -> *mut TlsCache {
        let Some(key) = get_key() else {
            return ptr::null_mut();
        };
        // SAFETY: `key` was published by `init_key`.
        let raw = unsafe { libc::pthread_getspecific(key) };
        if raw.is_null() || raw == BUSY { ptr::null_mut() } else { raw.cast() }
    }

    #[cold]
    fn get_or_init_cache() -> *mut TlsCache {
        let Some(key) = get_key().or_else(init_key) else {
            return ptr::null_mut();
        };
        // SAFETY: `key` is a valid initialized pthread key.
        let raw = unsafe { libc::pthread_getspecific(key) };
        if !raw.is_null() {
            return if raw == BUSY { ptr::null_mut() } else { raw.cast() };
        }
        // Guard against re-entrant allocations inside `calloc` or `pthread_setspecific`.
        if unsafe { libc::pthread_setspecific(key, BUSY) } != 0 {
            return ptr::null_mut();
        }
        // SAFETY: Zero-initialized `TlsCache` has null heads and zero counts.
        let mem = unsafe { libc::calloc(1, size_of::<TlsCache>()) };
        if mem.is_null() || unsafe { libc::pthread_setspecific(key, mem) } != 0 {
            let _ = unsafe { libc::pthread_setspecific(key, ptr::null()) };
            if !mem.is_null() {
                unsafe { libc::free(mem) };
            }
            return ptr::null_mut();
        }
        mem.cast()
    }

    #[inline]
    fn alloc_over_aligned(layout: Layout, zero: bool) -> *mut u8 {
        let mut backing = layout;
        if let Some(i) = aligned_class(layout.size(), layout.align()) {
            let cache = get_cache();
            if !cache.is_null() {
                // SAFETY: `cache` is exclusively owned by the current thread.
                let block = unsafe { pop(&mut (*cache).bins[i]) };
                if !block.is_null() {
                    if zero {
                        // SAFETY: The class covers the entire requested layout.
                        unsafe { ptr::write_bytes(block, 0, layout.size()) };
                    }
                    return block;
                }
            }
            // SAFETY: Class sizes are bounded and alignments are powers of two.
            backing = unsafe { Layout::from_size_align_unchecked(SIZES[i], alignment(i)) };
        }
        // Older Apple posix_memalign implementations truncate very large alignments.
        if backing.align() > (1 << 31) {
            return ptr::null_mut();
        }
        // SAFETY: The backing layout covers the requested size and alignment.
        unsafe {
            let block = aligned_malloc(&backing);
            if zero && !block.is_null() {
                ptr::write_bytes(block, 0, layout.size());
            }
            block
        }
    }

    #[inline]
    pub unsafe fn alloc(layout: Layout) -> *mut u8 {
        if layout.align() <= MIN_ALIGN {
            // Round sub-align sizes up to `layout.align()` (at most 16 B) so even
            // small over-aligned requests like (8, 16) hit Apple's nanozone directly.
            let size = layout.size().max(layout.align());
            return unsafe { libc::malloc(size).cast() };
        }
        alloc_over_aligned(layout, false)
    }

    #[inline]
    pub unsafe fn alloc_zeroed(layout: Layout) -> *mut u8 {
        if layout.align() <= MIN_ALIGN {
            let size = layout.size().max(layout.align());
            return unsafe { libc::calloc(size, 1).cast() };
        }
        alloc_over_aligned(layout, true)
    }

    #[inline]
    pub unsafe fn dealloc(block: *mut u8, layout: Layout) {
        if layout.align() > MIN_ALIGN {
            if let Some(i) = aligned_class(layout.size(), layout.align()) {
                // In-place shrink can bring a 32-aligned large block into a 64-aligned class.
                if block.addr() % alignment(i) == 0 {
                    let mut cache = get_cache();
                    if cache.is_null() {
                        cache = get_or_init_cache();
                    }
                    if !cache.is_null() {
                        // SAFETY: `cache` is exclusively owned by the current thread.
                        let slot = unsafe { &mut (*cache).bins[i] };
                        if slot.count < 32 {
                            // SAFETY: The caller relinquishes the block. Both allocation and
                            // realloc reserve the full class size, including space for the link.
                            unsafe { block.cast::<*mut u8>().write(slot.head) };
                            slot.head = block;
                            slot.count += 1;
                            return;
                        }
                    }
                }
            }
        }
        // SAFETY: No class retains this libc allocation.
        unsafe { libc::free(block.cast()) };
    }

    #[inline]
    pub unsafe fn realloc(block: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if layout.align() <= MIN_ALIGN {
            let size = new_size.max(layout.align());
            return unsafe { libc::realloc(block.cast(), size).cast() };
        }
        let required_size = aligned_class(new_size, layout.align()).map_or(new_size, |i| SIZES[i]);
        // SAFETY: All paths return the original base of a live Darwin allocation.
        let usable = unsafe { libc::malloc_size(block.cast()) };
        if usable >= required_size
            && (new_size >= layout.size() || usable <= 256 || new_size >= usable / 2)
        {
            return block;
        }
        // SAFETY: Higher alignments require a fresh aligned allocation on growth or large shrink.
        unsafe { realloc_fallback(block, layout, new_size) }
    }
}
