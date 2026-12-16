//! Zero-import, `#![no_std]`, `#![blaze::sans_io]` WebAssembly (`wasm32-unknown-unknown`)
//! client runtime over [`blaze_ecs::World`] for the Blaze website.
//!
//! Replaces all legacy client TypeScript (`site/client/*.ts`, `site/client/lib/*.ts`) with one
//! freestanding WASM module driven by a minimal plain JS DOM shim (`site/static/blaze_shim.js`).
//!
//! ## C-ABI Exports
//! - `site_wasm_new() -> u32`: allocate a per-instance arena + `blaze-ecs` client state handle
//! - `site_wasm_free(handle: u32)`: tear down the instance cleanly
//! - `site_wasm_alloc(handle: u32, len: u32) -> u32`: allocate linear-memory bytes for host writes
//! - `site_wasm_dealloc(handle: u32, ptr: u32, len: u32)`: release host-written buffer bytes
//! - `site_wasm_out_ptr(handle: u32) -> u32` / `site_wasm_out_len(handle: u32) -> u32`: read output buffer
//! - `site_wasm_load_search(handle: u32, ptr: u32, len: u32) -> i32`: ingest `search.json`
//! - `site_wasm_query_search(handle: u32, ptr: u32, len: u32) -> i32`: rank docs/RFCs search matches
//! - `site_wasm_dispatch(handle: u32, event_kind: u32, ptr: u32, len: u32) -> i32`: handle UI event -> JSON DOM patches
//! - `site_wasm_tick(handle: u32, now_ms: u32) -> i32`: advance scoreboard replay -> JSON DOM patches
//!
//! String calls return 0 on success, -1 for a rejected handle, -2 for a bad span, -3 for
//! invalid UTF-8, -4 for an invalid index or event code, and -5 for allocation failure.
//! Only consume output on success, before the next query, dispatch, tick or free.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]
#![blaze::trust(
    unsafe,
    reason = "wasm32 C-ABI boundary and freestanding linear-memory allocator over wasm32::memory_grow"
)]
#![expect(
    unsafe_code,
    reason = "C-ABI raw pointer exports and freestanding wasm32 linear-memory allocator"
)]

#[cfg(test)]
extern crate std;

mod href;
pub mod state;

use core::alloc::{AllocError, Allocator, Layout};
use core::ptr::{self, NonNull};

use blaze_own::{Alloc, Box as OwnBox, Erased, String as OwnString};

use crate::state::{EventKind, SearchError, SiteClient};

#[cfg(all(target_arch = "wasm32", not(test)))]
#[panic_handler]
fn wasm_panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

// =============================================================================
// Freestanding `#![no_std]` Per-Handle Segregated Free-List Allocator (Zero Statics)
// =============================================================================

const HEADER_BYTES: usize = 16;
const NUM_CLASSES: usize = 20;
const MIN_CLASS_SHIFT: u32 = 4;
const WASM_PAGE_BYTES: usize = 65_536;

#[repr(C)]
struct FreeNode {
    next: *mut FreeNode,
}

#[repr(C)]
struct ArenaState {
    free_lists: [*mut FreeNode; NUM_CLASSES],
    bump_ptr: usize,
    bump_end: usize,
}

/// Copy-able handle to a per-instance freestanding WASM linear-memory arena (zero globals).
#[derive(Clone, Copy)]
pub struct WasmAlloc(*mut ArenaState);

fn size_to_class(total: usize) -> Option<(usize, usize)> {
    let mut cls = 0usize;
    let mut cap = 1usize << MIN_CLASS_SHIFT;
    while cls < NUM_CLASSES {
        if cap >= total {
            return Some((cls, cap));
        }
        cls += 1;
        cap <<= 1;
    }
    None
}

fn align_up(addr: usize, align: usize) -> Option<usize> {
    let mask = align.checked_sub(1)?;
    addr.checked_add(mask).map(|v| v & !mask)
}

fn grow_arena(st: &mut ArenaState, need: usize) -> bool {
    #[cfg(target_arch = "wasm32")]
    {
        let pages = need.div_ceil(WASM_PAGE_BYTES).max(4);
        let prev = core::arch::wasm32::memory_grow(0, pages);
        if prev == usize::MAX {
            return false;
        }
        let base = prev.saturating_mul(WASM_PAGE_BYTES);
        let end = base.saturating_add(pages.saturating_mul(WASM_PAGE_BYTES));
        st.bump_ptr = base;
        st.bump_end = end;
        true
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let _ = (st, need);
        false
    }
}

fn new_arena_ptr() -> *mut ArenaState {
    #[cfg(target_arch = "wasm32")]
    {
        let pages = 8usize;
        let prev = core::arch::wasm32::memory_grow(0, pages);
        if prev == usize::MAX {
            return ptr::null_mut();
        }
        let base = prev.saturating_mul(WASM_PAGE_BYTES);
        let end = base.saturating_add(pages.saturating_mul(WASM_PAGE_BYTES));
        let st_ptr: *mut ArenaState = ptr::with_exposed_provenance_mut(base);
        let first_free = match align_up(base.saturating_add(core::mem::size_of::<ArenaState>()), HEADER_BYTES) {
            Some(v) => v,
            None => return ptr::null_mut(),
        };
        // SAFETY: freshly grown wasm32 linear memory region `[base, end)`.
        unsafe {
            st_ptr.write(ArenaState {
                free_lists: [ptr::null_mut(); NUM_CLASSES],
                bump_ptr: first_free,
                bump_end: end,
            });
        }
        st_ptr
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        ptr::null_mut()
    }
}

// SAFETY: returns properly aligned, uniquely owned blocks from linear memory and recycles them
// into power-of-two size-class free lists.
unsafe impl Allocator for WasmAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if self.0.is_null() {
            return Err(AllocError);
        }
        let size = layout.size().max(1);
        let align = layout.align().max(HEADER_BYTES);
        let total = size.checked_add(align).ok_or(AllocError)?;
        let (cls, block_size) = size_to_class(total).ok_or(AllocError)?;

        // SAFETY: single-threaded wasm32 guest linear memory owned by Handle's arena.
        let st = unsafe { &mut *self.0 };
        let head_slot = st.free_lists.get_mut(cls).ok_or(AllocError)?;
        let raw_block: *mut u8 = if !head_slot.is_null() {
            let node = *head_slot;
            // SAFETY: node was placed onto free_lists[cls] by deallocate.
            *head_slot = unsafe { (*node).next };
            node.cast::<u8>()
        } else {
            let aligned_start = align_up(st.bump_ptr, HEADER_BYTES).ok_or(AllocError)?;
            let next_end = aligned_start.checked_add(block_size).ok_or(AllocError)?;
            if next_end > st.bump_end {
                if !grow_arena(st, block_size.saturating_add(HEADER_BYTES)) {
                    return Err(AllocError);
                }
                let start2 = align_up(st.bump_ptr, HEADER_BYTES).ok_or(AllocError)?;
                let end2 = start2.checked_add(block_size).ok_or(AllocError)?;
                if end2 > st.bump_end {
                    return Err(AllocError);
                }
                st.bump_ptr = end2;
                ptr::with_exposed_provenance_mut(start2)
            } else {
                st.bump_ptr = next_end;
                ptr::with_exposed_provenance_mut(aligned_start)
            }
        };

        // Deallocation recovers the header outside the caller's payload range.
        // Expose the whole block before handing out the narrower user pointer.
        let base_addr = raw_block.expose_provenance();
        let user_addr = align_up(base_addr.checked_add(HEADER_BYTES).ok_or(AllocError)?, align)
            .ok_or(AllocError)?;
        let header_ptr = raw_block.with_addr(user_addr - HEADER_BYTES).cast::<usize>();
        // SAFETY: HEADER_BYTES precede user_addr inside the allocated block.
        unsafe {
            header_ptr.write(base_addr);
            header_ptr.add(1).write(cls);
        }
        let user_ptr = raw_block.with_addr(user_addr);
        let nn = NonNull::new(user_ptr).ok_or(AllocError)?;
        Ok(NonNull::slice_from_raw_parts(nn, size))
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 || self.0.is_null() {
            return;
        }
        let user_addr = ptr.as_ptr().addr();
        if user_addr < HEADER_BYTES {
            return;
        }
        let header_ptr: *mut usize = ptr::with_exposed_provenance_mut(user_addr - HEADER_BYTES);
        // SAFETY: written by `allocate` right before `ptr`.
        let (base_addr, cls) = unsafe { (header_ptr.read(), header_ptr.add(1).read()) };
        // SAFETY: single-threaded wasm32 guest; raw block is >= 16 bytes aligned for FreeNode.
        let st = unsafe { &mut *self.0 };
        let Some(head_slot) = st.free_lists.get_mut(cls) else { return };
        let node = header_ptr.with_addr(base_addr).cast::<FreeNode>();
        // SAFETY: block is uniquely owned and >= 16 bytes.
        unsafe {
            node.write(FreeNode { next: *head_slot });
        }
        *head_slot = node;
    }
}

// =============================================================================
// Per-Instance Handle & C-ABI Exports
// =============================================================================

const HANDLE_MAGIC: u64 = 0x425A_5349_5445_0001;

struct Handle {
    magic: u64,
    wasm_alloc: WasmAlloc,
    erased: *mut Erased<WasmAlloc>,
    client: SiteClient<'static>,
    output: OwnString<Alloc<'static>>,
}

// Range checks cannot establish allocation ownership or liveness. Those remain
// caller obligations. Compare page counts so a full 4 GiB memory fits in usize.
fn host_address(raw: u32, len: usize, alignment: usize) -> Option<usize> {
    #[cfg(target_arch = "wasm32")]
    {
        let addr = usize::try_from(raw).ok()?;
        if addr == 0 || addr % alignment != 0 || isize::try_from(len).is_err() {
            return None;
        }
        let end = addr.checked_add(len)?;
        if end.div_ceil(WASM_PAGE_BYTES) > core::arch::wasm32::memory_size(0) {
            return None;
        }
        Some(addr)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let _ = (raw, len, alignment);
        None
    }
}

/// # Safety
/// `h` must be a live handle previously returned by [`site_wasm_new`] and not yet passed to
/// [`site_wasm_free`].
unsafe fn handle_from_u32(h: u32) -> Option<&'static mut Handle> {
    let addr = host_address(h, core::mem::size_of::<Handle>(), core::mem::align_of::<Handle>())?;
    let ptr: *mut Handle = ptr::with_exposed_provenance_mut(addr);
    // SAFETY: caller guarantees `h` came from `site_wasm_new` and is still live.
    if unsafe { (*ptr).magic } != HANDLE_MAGIC {
        return None;
    }
    // SAFETY: the caller grants exclusive access during this ABI call.
    Some(unsafe { &mut *ptr })
}

/// # Safety
/// When `len_u32 > 0`, `ptr_u32` must point to `len_u32` initialized bytes previously allocated by
/// [`site_wasm_alloc`] in this module's linear memory.
unsafe fn slice_from_host<'a>(ptr_u32: u32, len_u32: u32) -> Option<&'a [u8]> {
    let len = usize::try_from(len_u32).ok()?;
    if len == 0 {
        return Some(&[]);
    }
    let addr = host_address(ptr_u32, len, core::mem::align_of::<u8>())?;
    let raw: *const u8 = ptr::with_exposed_provenance(addr);
    // SAFETY: host wrote `len` initialized bytes at an address from `site_wasm_alloc`.
    Some(unsafe { core::slice::from_raw_parts(raw, len) })
}

#[unsafe(no_mangle)]
pub extern "C" fn site_wasm_new() -> u32 {
    let arena = new_arena_ptr();
    if arena.is_null() {
        return 0;
    }
    let wasm_alloc = WasmAlloc(arena);
    let erased_box = OwnBox::new_in(Erased::new(wasm_alloc), wasm_alloc);
    let erased_ptr: *mut Erased<WasmAlloc> = OwnBox::into_raw_with_allocator(erased_box).0;
    // SAFETY: `erased_ptr` lives in `wasm_alloc` until `site_wasm_free`.
    let alloc: Alloc<'static> = unsafe { (*erased_ptr).handle() };
    let Ok(client) = SiteClient::new(alloc) else {
        // SAFETY: `erased_ptr` was allocated in `wasm_alloc` right above and no handles escaped.
        drop(unsafe { OwnBox::from_raw_in(erased_ptr, wasm_alloc) });
        return 0;
    };
    let output = OwnString::with_capacity_in(1024, alloc);
    let handle_box = OwnBox::new_in(
        Handle { magic: HANDLE_MAGIC, wasm_alloc, erased: erased_ptr, client, output },
        wasm_alloc,
    );
    let raw = OwnBox::into_raw_with_allocator(handle_box).0;
    u32::try_from(raw.expose_provenance()).unwrap_or(0)
}

/// # Safety
/// `handle` must be `0` or a live handle returned by [`site_wasm_new`] and freed at most once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_free(handle: u32) {
    if handle == 0 {
        return;
    }
    // SAFETY: the caller guarantees a live handle for nonzero values.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return };
    h.magic = 0;
    let wasm_alloc = h.wasm_alloc;
    let raw = ptr::from_mut(h);
    // SAFETY: reclaim `Handle` allocated in `wasm_alloc` and unwrap before dropping fields.
    let Handle { erased, client, output, .. } =
        OwnBox::into_inner(unsafe { OwnBox::from_raw_in(raw, wasm_alloc) });
    client.free();
    drop(output);
    // SAFETY: `erased` came from `OwnBox::into_raw_with_allocator` in `site_wasm_new`, and all
    // collections holding `Alloc<'static>` derived from it have already been freed above.
    drop(unsafe { OwnBox::from_raw_in(erased, wasm_alloc) });
}

/// # Safety
/// `handle` must be a live handle returned by [`site_wasm_new`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_alloc(handle: u32, len: u32) -> u32 {
    // SAFETY: upheld by caller contract.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return 0 };
    let Ok(size) = usize::try_from(len) else { return 0 };
    let Ok(layout) = Layout::from_size_align(size.max(1), 8) else { return 0 };
    match h.wasm_alloc.allocate(layout) {
        Ok(nn) => u32::try_from(nn.as_ptr().cast::<u8>().expose_provenance()).unwrap_or(0),
        Err(_) => 0,
    }
}

/// # Safety
/// `handle` must be live; `(ptr_u32, len)` must match a single prior [`site_wasm_alloc`] call on `handle`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_dealloc(handle: u32, ptr_u32: u32, len: u32) {
    // SAFETY: upheld by caller contract.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return };
    let Ok(size) = usize::try_from(len) else { return };
    let Ok(layout) = Layout::from_size_align(size.max(1), 8) else { return };
    let Some(addr) = host_address(ptr_u32, layout.size(), HEADER_BYTES) else { return };
    if addr <= HEADER_BYTES {
        return;
    }
    if let Some(nn) = NonNull::new(ptr::with_exposed_provenance_mut::<u8>(addr)) {
        // SAFETY: pointer and size match a prior `site_wasm_alloc` call on `handle`.
        unsafe { h.wasm_alloc.deallocate(nn, layout) };
    }
}

/// # Safety
/// `handle` must be a live handle returned by [`site_wasm_new`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_out_ptr(handle: u32) -> u32 {
    // SAFETY: upheld by caller contract.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return 0 };
    u32::try_from(h.output.as_ptr().expose_provenance()).unwrap_or(0)
}

/// # Safety
/// `handle` must be a live handle returned by [`site_wasm_new`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_out_len(handle: u32) -> u32 {
    // SAFETY: upheld by caller contract.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return 0 };
    u32::try_from(h.output.len()).unwrap_or(0)
}

/// Return -4 for malformed index data or -5 on allocation failure, preserving the live index.
///
/// # Safety
/// `handle` must be live; when `len > 0`, `(ptr_u32, len)` must be a readable buffer allocated via [`site_wasm_alloc`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_load_search(handle: u32, ptr_u32: u32, len: u32) -> i32 {
    // SAFETY: upheld by caller contract.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return -1 };
    // SAFETY: upheld by caller contract.
    let Some(bytes) = (unsafe { slice_from_host(ptr_u32, len) }) else { return -2 };
    let Ok(text) = core::str::from_utf8(bytes) else { return -3 };
    match h.client.load_search_json(text) {
        Ok(()) => 0,
        Err(SearchError::InvalidIndex) => -4,
        Err(SearchError::Capacity(_)) => -5,
    }
}

/// # Safety
/// `handle` must be live; when `len > 0`, `(ptr_u32, len)` must be a readable buffer allocated via [`site_wasm_alloc`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_query_search(handle: u32, ptr_u32: u32, len: u32) -> i32 {
    // SAFETY: upheld by caller contract.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return -1 };
    // SAFETY: upheld by caller contract.
    let Some(bytes) = (unsafe { slice_from_host(ptr_u32, len) }) else { return -2 };
    let Ok(query) = core::str::from_utf8(bytes) else { return -3 };
    h.output.clear();
    if h.client.query_search_html(query, &mut h.output).is_err() {
        h.output.clear();
        return -5;
    }
    0
}

/// # Safety
/// `handle` must be live; when `len > 0`, `(ptr_u32, len)` must be a readable buffer allocated via [`site_wasm_alloc`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_dispatch(handle: u32, event_code: u32, ptr_u32: u32, len: u32) -> i32 {
    // SAFETY: upheld by caller contract.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return -1 };
    // SAFETY: upheld by caller contract.
    let Some(bytes) = (unsafe { slice_from_host(ptr_u32, len) }) else { return -2 };
    let Ok(arg) = core::str::from_utf8(bytes) else { return -3 };
    let Some(kind) = EventKind::from_code(event_code) else { return -4 };
    h.output.clear();
    if h.client.dispatch(kind, arg, &mut h.output).is_err() {
        h.output.clear();
        return -5;
    }
    0
}

/// # Safety
/// `handle` must be a live handle returned by [`site_wasm_new`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn site_wasm_tick(handle: u32, now_ms: u32) -> i32 {
    // SAFETY: upheld by caller contract.
    let Some(h) = (unsafe { handle_from_u32(handle) }) else { return -1 };
    h.output.clear();
    if h.client.tick(now_ms, &mut h.output) { 1 } else { 0 }
}
