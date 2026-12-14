//! Exokernel memory allocator backed by the `EXO_MEM_ALLOC` / `EXO_MEM_FREE` host gate.
//!
//! Small allocations (`<= 2048` bytes and `<= 2048` alignment) are served from segregated
//! power-of-two free lists backed by a local `EXO_MEM_STATE` bump slab with zero hostcalls on
//! the hot path. Large allocations request dedicated `EXO_MEM_STATE` regions directly from the
//! Exokernel host and release them back on `dealloc`.

use core::cell::UnsafeCell;
use core::mem::{align_of, size_of};
use core::ptr;
use core::sync::atomic::{AtomicBool, Ordering};

use crate::alloc::Layout;
use crate::sys::pal::abi;

const MIN_CLASS_SIZE: usize = 16;
const MAX_SMALL_SIZE: usize = 2048;
/// 8 power-of-two size classes: 16, 32, 64, 128, 256, 512, 1024, 2048.
const NUM_CLASSES: usize = 8;
/// Default local bump slab requested from `EXO_MEM_STATE` (256 KiB).
const SLAB_SIZE: usize = 256 * 1024;

#[repr(C)]
struct FreeNode {
    next: *mut FreeNode,
}

#[repr(C, align(16))]
struct LargeHeader {
    mem_cap: u32,
    _pad: [u32; 3],
}

const _: () = {
    assert!(size_of::<FreeNode>() <= MIN_CLASS_SIZE);
    assert!(size_of::<LargeHeader>() == 16);
    assert!(align_of::<LargeHeader>() == 16);
};

struct SlabState {
    free_lists: [*mut FreeNode; NUM_CLASSES],
    bump_ptr: *mut u8,
    bump_end: *mut u8,
}

impl SlabState {
    const fn new() -> Self {
        Self {
            free_lists: [ptr::null_mut(); NUM_CLASSES],
            bump_ptr: ptr::null_mut(),
            bump_end: ptr::null_mut(),
        }
    }
}

struct SyncSlabState(UnsafeCell<SlabState>);

// SAFETY: Access to `SyncSlabState` is strictly serialized by `ALLOC_LOCK`.
unsafe impl Sync for SyncSlabState {}

static ALLOC_LOCK: AtomicBool = AtomicBool::new(false);
static SLAB_STATE: SyncSlabState = SyncSlabState(UnsafeCell::new(SlabState::new()));

struct AllocGuard;

impl AllocGuard {
    #[inline]
    fn acquire() -> Self {
        while ALLOC_LOCK
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        Self
    }
}

impl Drop for AllocGuard {
    #[inline]
    fn drop(&mut self) {
        ALLOC_LOCK.store(false, Ordering::Release);
    }
}

/// Returns `(class_index, slot_size)` if `layout` fits in a small size class.
#[inline]
fn small_class(layout: Layout) -> Option<(usize, usize)> {
    let needed = layout.size().max(layout.align());
    if needed > MAX_SMALL_SIZE {
        return None;
    }
    let slot_size = needed.max(MIN_CLASS_SIZE).next_power_of_two();
    let idx = (slot_size.trailing_zeros() - MIN_CLASS_SIZE.trailing_zeros()) as usize;
    debug_assert!(idx < NUM_CLASSES);
    Some((idx, slot_size))
}

/// Requests a raw `EXO_MEM_STATE` region of at least `bytes` from the Exokernel host.
/// Returns `(ptr, len, mem_cap)` on success.
unsafe fn host_alloc_state(bytes: usize) -> Option<(*mut u8, usize, u32)> {
    let env = abi::active_env();
    if env.is_null() {
        return None;
    }
    let req = bytes as u64;
    let status = unsafe { abi::mem(abi::EXO_MEM_ALLOC, abi::EXO_MEM_STATE, req, req, req, 0) };
    if status < 0 {
        return None;
    }
    // SAFETY: `env` was checked non-null and holds the updated `last_mem_*` output fields.
    let (ptr_addr, len, cap) =
        unsafe { ((*env).last_mem_ptr, (*env).last_mem_len, (*env).last_mem_cap) };
    let len_usize = usize::try_from(len).ok()?;
    if ptr_addr == 0 || len_usize < bytes {
        return None;
    }
    let ptr = ptr::with_exposed_provenance_mut::<u8>(ptr_addr as usize);
    Some((ptr, len_usize, cap))
}

/// Allocates one slot of `slot_size` (a power of two) from the local bump slab, refilling via
/// `EXO_MEM_ALLOC` only when the current slab has insufficient space.
unsafe fn alloc_from_slab(state: &mut SlabState, slot_size: usize) -> *mut u8 {
    let mask = slot_size - 1;
    let cur = state.bump_ptr.addr();
    let end = state.bump_end.addr();
    let aligned = cur.checked_add(mask).map(|v| v & !mask);

    if let Some(aligned_addr) = aligned
        && let Some(next_addr) = aligned_addr.checked_add(slot_size)
        && next_addr <= end
        && !state.bump_ptr.is_null()
    {
        let out = state.bump_ptr.with_addr(aligned_addr);
        state.bump_ptr = state.bump_ptr.with_addr(next_addr);
        return out;
    }

    // Refill with a fresh `State` slab from the Exokernel host.
    let Some((slab_ptr, slab_len, _cap)) = (unsafe { host_alloc_state(SLAB_SIZE) }) else {
        return ptr::null_mut();
    };
    let slab_end = unsafe { slab_ptr.add(slab_len) };
    let aligned_addr = match slab_ptr.addr().checked_add(mask).map(|v| v & !mask) {
        Some(a) => a,
        None => return ptr::null_mut(),
    };
    let next_addr = match aligned_addr.checked_add(slot_size) {
        Some(n) if n <= slab_end.addr() => n,
        _ => return ptr::null_mut(),
    };
    let out = slab_ptr.with_addr(aligned_addr);
    state.bump_ptr = slab_ptr.with_addr(next_addr);
    state.bump_end = slab_end;
    out
}

unsafe fn alloc_large(layout: Layout) -> *mut u8 {
    let align = layout.align().max(align_of::<LargeHeader>());
    let header_size = size_of::<LargeHeader>();
    let Some(total) = layout.size().checked_add(align).and_then(|v| v.checked_add(header_size))
    else {
        return ptr::null_mut();
    };
    let Some((raw_ptr, raw_len, mem_cap)) = (unsafe { host_alloc_state(total) }) else {
        return ptr::null_mut();
    };
    let base_addr = raw_ptr.addr();
    let Some(user_addr) = base_addr
        .checked_add(header_size)
        .and_then(|v| v.checked_add(align - 1))
        .map(|v| v & !(align - 1))
    else {
        return ptr::null_mut();
    };
    if user_addr.saturating_add(layout.size()) > base_addr.saturating_add(raw_len) {
        return ptr::null_mut();
    }
    let user_ptr = raw_ptr.with_addr(user_addr);
    let header_ptr = unsafe { user_ptr.sub(header_size) }.cast::<LargeHeader>();
    // SAFETY: `user_addr >= base_addr + header_size` and `align >= align_of::<LargeHeader>()`.
    unsafe {
        ptr::write(header_ptr, LargeHeader { mem_cap, _pad: [0; 3] });
    }
    user_ptr
}

#[inline]
pub unsafe fn alloc(layout: Layout) -> *mut u8 {
    if layout.size() == 0 {
        return ptr::without_provenance_mut(layout.align());
    }
    let _guard = AllocGuard::acquire();
    if let Some((class_idx, slot_size)) = small_class(layout) {
        // SAFETY: Serialized by `AllocGuard`.
        let state = unsafe { &mut *SLAB_STATE.0.get() };
        let head = state.free_lists[class_idx];
        if !head.is_null() {
            // SAFETY: `head` was previously pushed in `dealloc` for this class.
            state.free_lists[class_idx] = unsafe { (*head).next };
            return head.cast::<u8>();
        }
        return unsafe { alloc_from_slab(state, slot_size) };
    }
    unsafe { alloc_large(layout) }
}

#[inline]
pub unsafe fn dealloc(ptr: *mut u8, layout: Layout) {
    if layout.size() == 0 || ptr.is_null() {
        return;
    }
    let _guard = AllocGuard::acquire();
    if let Some((class_idx, _slot_size)) = small_class(layout) {
        // SAFETY: Serialized by `AllocGuard`; `ptr` is valid for at least `MIN_CLASS_SIZE` bytes
        // and aligned to at least `align_of::<FreeNode>()`.
        let state = unsafe { &mut *SLAB_STATE.0.get() };
        let node = ptr.cast::<FreeNode>();
        unsafe {
            (*node).next = state.free_lists[class_idx];
        }
        state.free_lists[class_idx] = node;
        return;
    }
    // Large allocation: read stored `LargeHeader` immediately preceding `ptr` and release via host.
    let header_ptr = unsafe { ptr.sub(size_of::<LargeHeader>()) }.cast::<LargeHeader>();
    let header = unsafe { ptr::read(header_ptr) };
    let _ = unsafe { abi::mem(abi::EXO_MEM_FREE, abi::EXO_MEM_STATE, 0, 0, 0, header.mem_cap as u64) };
}

#[inline]
pub unsafe fn realloc(ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
    if let Some((old_idx, _)) = small_class(layout)
        && new_size > 0
        && let Ok(new_layout) = Layout::from_size_align(new_size, layout.align())
        && let Some((new_idx, _)) = small_class(new_layout)
        && old_idx == new_idx
    {
        return ptr;
    }
    // SAFETY: Caller upholds `GlobalAlloc::realloc` invariants.
    unsafe { super::realloc_fallback(ptr, layout, new_size) }
}
