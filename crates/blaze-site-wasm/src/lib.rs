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
//! Tick returns 1 to continue, 0 to stop, -1 for a rejected handle or -5 for allocation failure.
//! Dispatch and tick return -6 for other ECS or formatting errors.
//! Only consume output on success, before the next query, dispatch, tick or free.
//! Handles are opaque tokens. A host must serialize calls, never reenter, and write
//! only to live input buffers between calls. Free invalidates every associated span.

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

mod href;
pub mod state;

use core::alloc::{AllocError, Allocator, Layout};
use core::ptr::{self, NonNull};
use core::sync::atomic::{AtomicPtr, AtomicU32, Ordering};

use blaze_ecs::EcsError;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Box as OwnBox, Erased, String as OwnString};

use crate::state::{EventKind, PatchError, SearchError, SiteClient};

#[cfg(all(target_arch = "wasm32", not(test)))]
#[panic_handler]
fn wasm_panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

// =============================================================================
// Freestanding `#![no_std]` Per-Handle Segregated Free-List Allocator
// =============================================================================

#[repr(C)]
struct BlockHeader {
    base: *mut u8,
    owner: *mut ArenaState,
    class: usize,
    size: usize,
}

// Four words, hence 16 bytes on wasm32. The block and payload both start
// on this boundary, including when Layout requests stronger alignment.
const HEADER_BYTES: usize = core::mem::size_of::<BlockHeader>();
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
    next_spare: *mut ArenaState,
}

// Only non-shared wasm32 memory admits arenas. No imports or callbacks run
// during a list operation, so no other entry can observe a partial update.
#[cfg(all(target_arch = "wasm32", not(target_feature = "atomics")))]
static SPARES: core::sync::atomic::AtomicPtr<ArenaState> =
    core::sync::atomic::AtomicPtr::new(ptr::null_mut());

/// The private raw pointer makes this arena capability neither Send nor Sync.
/// Copies share the state, and none may escape their owning instance.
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

fn grow_pages(pages: usize, required: usize) -> Option<(usize, usize)> {
    #[cfg(target_arch = "wasm32")]
    {
        let bytes = pages.checked_mul(WASM_PAGE_BYTES)?;
        // Growth is irreversible. Reject a block ending exactly at 2^32
        // before consuming the last pages or abandoning the old bump tail.
        let start = core::arch::wasm32::memory_size::<0>().checked_mul(WASM_PAGE_BYTES)?;
        if start == 0 || required > bytes {
            return None;
        }
        start.checked_add(required)?;
        let prev = core::arch::wasm32::memory_grow::<0>(pages);
        if prev == usize::MAX || prev == 0 {
            return None;
        }
        let base = prev.checked_mul(WASM_PAGE_BYTES)?;
        // A successful growth ends at most at 2^32. Exclude the final byte
        // when the exclusive end is unrepresentable, never wrap it to zero.
        Some((base, base.saturating_add(bytes)))
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let _ = (pages, required);
        None
    }
}

fn new_arena_ptr() -> *mut ArenaState {
    #[cfg(all(target_arch = "wasm32", not(target_feature = "atomics")))]
    {
        use core::sync::atomic::Ordering;
        let spare = SPARES.load(Ordering::Relaxed);
        if !spare.is_null() {
            // SAFETY: release_arena linked this permanent, initialized state
            // only after the former instance gave up all access. Unlink it
            // before returning ownership, preserving its reusable blocks.
            unsafe(ptr) {
                SPARES.store((*spare).next_spare, Ordering::Relaxed);
                (*spare).next_spare = ptr::null_mut();
            }
            return spare;
        }
        let Some((base, end)) = grow_pages(8, core::mem::size_of::<ArenaState>()) else {
            return ptr::null_mut();
        };
        let Some(first_free) = base.checked_add(core::mem::size_of::<ArenaState>())
            .and_then(|addr| align_up(addr, HEADER_BYTES))
        else {
            return ptr::null_mut();
        };
        if first_free > end || !base.is_multiple_of(core::mem::align_of::<ArenaState>()) {
            return ptr::null_mut();
        }
        let st_ptr: *mut ArenaState = ptr::with_exposed_provenance_mut(base);
        // SAFETY: memory.grow reserved this fresh, nonzero, aligned range.
        // The entire state fits before first_free and is never handed out
        // as payload. Growth preserves all existing linear addresses.
        unsafe(contract) {
            st_ptr.write(ArenaState {
                free_lists: [ptr::null_mut(); NUM_CLASSES],
                bump_ptr: first_free,
                bump_end: end,
                next_spare: ptr::null_mut(),
            });
        }
        st_ptr
    }
    #[cfg(not(all(target_arch = "wasm32", not(target_feature = "atomics"))))]
    {
        ptr::null_mut()
    }
}

/// # Safety
/// Return a live arena exactly once, after all users and allocations have
/// been retired. No copy of its WasmAlloc may subsequently be used.
// SAFETY: returning the same state twice would form a cycle and let two
// instances obtain the same blocks. Only the final owner may publish it.
unsafe(contract) fn release_arena(arena: *mut ArenaState) {
    #[cfg(all(target_arch = "wasm32", not(target_feature = "atomics")))]
    {
        use core::sync::atomic::Ordering;
        // SAFETY: the caller gives up exclusive ownership of this initialized
        // state. No reentrant call can interleave the link and publication.
        unsafe(ptr) { (*arena).next_spare = SPARES.load(Ordering::Relaxed) };
        SPARES.store(arena, Ordering::Relaxed);
    }
    #[cfg(not(all(target_arch = "wasm32", not(target_feature = "atomics"))))]
    let _ = arena;
}

fn block_layout(layout: Layout) -> Option<(usize, usize, usize)> {
    // A block starts on a HEADER_BYTES boundary. Rounding its header end
    // up to align therefore costs at most align - HEADER_BYTES in padding.
    let align = layout.align().max(HEADER_BYTES);
    let (class, bytes) = size_to_class(layout.size().checked_add(align)?)?;
    Some((class, bytes, align))
}

fn payload_address(base: usize, bytes: usize, align: usize, size: usize) -> Option<usize> {
    if base == 0 || base % HEADER_BYTES != 0 {
        return None;
    }
    let user = align_up(base.checked_add(HEADER_BYTES)?, align)?;
    if user.checked_add(size)? > base.checked_add(bytes)? {
        return None;
    }
    Some(user)
}

// SAFETY: each live instance owns disjoint pages. Bump allocation advances
// monotonically through aligned blocks. Only relinquished blocks reenter
// the list of their original size class. Copies use the same permanent
// arena state and each operation completes without callbacks or suspension.
unsafe impl Allocator for WasmAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if self.0.is_null() {
            return Err(AllocError);
        }
        let size = layout.size();
        if size == 0 {
            let dangling = NonNull::new(ptr::without_provenance_mut::<u8>(layout.align()))
                .ok_or(AllocError)?;
            return Ok(NonNull::slice_from_raw_parts(dangling, 0));
        }
        let (class, bytes, align) = block_layout(layout).ok_or(AllocError)?;
        // SAFETY: only the current instance can reach this initialized state.
        // No other operation runs during this borrow. memory.grow is an
        // intrinsic and cannot call back into Rust or move linear addresses.
        let st = unsafe(ptr) { &mut *self.0 };
        let head = st.free_lists.get_mut(class).ok_or(AllocError)?;
        let raw_block: *mut u8 = if !head.is_null() {
            let node = *head;
            // SAFETY: deallocate initialized this aligned node in a free
            // block of the same class, disjoint from st and all live payloads.
            *head = unsafe(ptr) { (*node).next };
            node.cast()
        } else {
            if st.bump_end.checked_sub(st.bump_ptr).ok_or(AllocError)? < bytes {
                // The new range begins on a page boundary. Both the initial
                // bump pointer and every block size are HEADER_BYTES aligned.
                let pages = bytes.div_ceil(WASM_PAGE_BYTES);
                let (base, end) = grow_pages(pages.max(4), bytes).ok_or(AllocError)?;
                st.bump_ptr = base;
                st.bump_end = end;
            }
            let start = st.bump_ptr;
            let end = start.checked_add(bytes).ok_or(AllocError)?;
            if end > st.bump_end {
                return Err(AllocError);
            }
            st.bump_ptr = end;
            ptr::with_exposed_provenance_mut(start)
        };

        // A caller can reborrow only the payload. Expose the original block
        // for recovery of the disjoint header without widening that borrow.
        let base = raw_block.expose_provenance();
        let user = payload_address(base, bytes, align, size).ok_or(AllocError)?;
        let header = raw_block.with_addr(user.strict_sub(HEADER_BYTES)).cast::<BlockHeader>();
        // SAFETY: payload_address puts the complete aligned header inside
        // the exclusively owned block and strictly before the user bytes.
        unsafe(contract) { header.write(BlockHeader { base: raw_block, owner: self.0, class, size }) };
        let nn = NonNull::new(raw_block.with_addr(user)).ok_or(AllocError)?;
        Ok(NonNull::slice_from_raw_parts(nn, size))
    }

    // SAFETY: as required by Allocator, ptr must be a live grant from this
    // arena with a fitting layout. Returning exactly layout.size() makes
    // the fitting size unique. Header checks cannot establish liveness.
    unsafe(contract) fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 || self.0.is_null() {
            return;
        }
        let user = ptr.as_ptr().addr();
        let Some((class, bytes, align)) = block_layout(layout) else { return };
        if user <= HEADER_BYTES || !user.is_multiple_of(align) {
            return;
        }
        let header: *mut BlockHeader = ptr::with_exposed_provenance_mut(user.strict_sub(HEADER_BYTES));
        // SAFETY: the live grant has an initialized, aligned header outside
        // its payload. allocate exposed the full block before returning it.
        let info = unsafe(contract) { header.read() };
        if info.owner != self.0
            || info.class != class
            || info.size != layout.size()
            || payload_address(info.base.addr(), bytes, align, info.size) != Some(user)
        {
            return;
        }
        // SAFETY: the same single-threaded, callback-free access as allocate.
        // The permanent state does not overlap any allocated block.
        let st = unsafe(ptr) { &mut *self.0 };
        let Some(head) = st.free_lists.get_mut(class) else { return };
        let node = info.base.cast::<FreeNode>();
        // SAFETY: the caller relinquished the entire block. Invalidate its
        // owner before reusing the first word for the aligned free link.
        // The original base pointer retains provenance for that word.
        unsafe(ptr | contract) {
            (*header).owner = ptr::null_mut();
            node.write(FreeNode { next: *head });
        }
        *head = node;
    }
}

// =============================================================================
// Per-Instance Handle & C-ABI Exports
// =============================================================================

const HANDLE_MAGIC: u64 = 0x425A_5349_5445_0001;

// Only single-threaded, zero-import wasm32 can acquire an arena. On other targets
// LIVE remains null. Relaxed loads/stores preserve pointer provenance, but do
// not provide synchronization for the list or the arenas.
static LIVE: AtomicPtr<Handle> = AtomicPtr::new(ptr::null_mut());
static LAST_TOKEN: AtomicU32 = AtomicU32::new(0);

struct HostBuffer {
    data: NonNull<u8>,
    layout: Layout,
    alloc: WasmAlloc,
}

impl Drop for HostBuffer {
    fn drop(&mut self) {
        // SAFETY: this unique record owns one nonzero allocation from alloc.
        // Removal or teardown ends host access and no input slice can outlive
        // the borrow of the buffer list. The original pointer and layout match.
        unsafe(contract) { self.alloc.deallocate(self.data, self.layout) };
    }
}

struct Handle {
    magic: u64,
    token: u32,
    next: AtomicPtr<Handle>,
    wasm_alloc: WasmAlloc,
    client: SiteClient<'static>,
    output: OwnString<Alloc<'static>>,
    inputs: Vec<HostBuffer>,
    // Keep the allocator at a stable address and drop it last.
    erased: OwnBox<Erased<WasmAlloc>, WasmAlloc>,
}

impl Handle {
    fn patch_error(&mut self, error: PatchError) -> i32 {
        self.output.clear();
        match error {
            PatchError::Capacity(_) | PatchError::Ecs(EcsError::Alloc(_)) => -5,
            PatchError::Ecs(_) | PatchError::Format(_) => -6,
        }
    }

    fn dispose(self) {
        let Self { client, output, inputs, erased, .. } = self;
        drop(client);
        drop(output);
        with alloc = erased.handle() {
            inputs.free();
        }
        drop(erased);
    }
}

/// # Safety
/// The caller has exclusive access to the module and borrows the list and
/// selected handle only until the end of this call. No lookup or reentry may
/// overlap that borrow. Only free may unlink and reclaim the selected node.
// SAFETY: all links originate from live boxes published by site_wasm_new.
// Look up opaque tokens without interpreting a host integer as a pointer.
unsafe(contract) fn handle_from_u32<'a>(token: u32) -> Option<(&'a AtomicPtr<Handle>, &'a mut Handle)> {
    let align = core::mem::align_of::<Handle>();
    let Ok(addr) = usize::try_from(token) else { return None };
    if token == 0 || !addr.is_multiple_of(align) {
        return None;
    }
    let mut link = &LIVE;
    loop {
        let raw = link.load(Ordering::Relaxed);
        if raw.is_null() || !raw.is_aligned() {
            return None;
        }
        // SAFETY: this nonnull link owns a distinct live Handle. Each step
        // follows a fresh node in an acyclic list, so earlier link borrows
        // are disjoint from this exclusive borrow. Free unlinks before drop.
        let h = unsafe(ptr) { &mut *raw };
        if h.magic != HANDLE_MAGIC {
            return None;
        }
        if h.token == token {
            return Some((link, h));
        }
        link = &h.next;
    }
}

fn slice_from_host(inputs: &[HostBuffer], ptr_u32: u32, len_u32: u32) -> Option<&[u8]> {
    if len_u32 == 0 {
        return Some(&[]);
    }
    let Ok(addr) = usize::try_from(ptr_u32) else { return None };
    let Ok(len) = usize::try_from(len_u32) else { return None };
    if addr == 0 || isize::try_from(len).is_err() {
        return None;
    }
    let end = addr.checked_add(len)?;
    for input in inputs {
        let base = input.data.as_ptr();
        let start = base.addr();
        if start <= addr && end <= start.checked_add(input.layout.size())? {
            // SAFETY: one live zero-initialized byte allocation covers the
            // entire nonempty span. Its original pointer supplies provenance.
            // The list borrow prevents removal, the ABI excludes concurrent
            // host writes, and no client, handle or output shares this block.
            return Some(unsafe(contract) { core::slice::from_raw_parts(base.add(addr.checked_sub(start)?), len) });
        }
    }
    None
}

fn build_handle(wasm_alloc: WasmAlloc, token: u32) -> Option<OwnBox<Handle, WasmAlloc>> {
    let Ok(erased) = OwnBox::try_new_in(Erased::new(wasm_alloc), wasm_alloc) else { return None };
    // SAFETY: moving the box never moves its pointee. The private Handle
    // confines all copies of this extended borrow. Local error paths drop
    // consumers first, and dispose frees every consumer before the box.
    let alloc: Alloc<'static> = unsafe(ptr) { (*OwnBox::as_ptr(&erased)).handle() };
    let Ok(output) = OwnString::try_with_capacity_in(1024, alloc) else { return None };
    let Ok(client) = SiteClient::new(alloc) else { return None };
    let value = Handle {
        magic: HANDLE_MAGIC,
        token,
        next: AtomicPtr::new(LIVE.load(Ordering::Relaxed)),
        wasm_alloc,
        client,
        output,
        inputs: Vec::new(),
        erased,
    };
    match OwnBox::try_new_in(value, wasm_alloc) {
        Ok(boxed) => Some(boxed),
        Err(refused) => {
            refused.value.dispose();
            None
        }
    }
}

// SAFETY: this module uniquely defines the site_wasm_new C symbol. It can
// publish handles only on the single-threaded, zero-import wasm32 target.
#[unsafe(no_mangle)]
pub extern "C" fn site_wasm_new() -> u32 {
    let Ok(step) = u32::try_from(core::mem::align_of::<Handle>()) else { return 0 };
    // Fail closed on exhaustion. Reusing the same arena or box address must
    // never reactivate a previously issued handle.
    let Some(token) = LAST_TOKEN.load(Ordering::Relaxed).checked_add(step) else { return 0 };
    let arena = new_arena_ptr();
    if arena.is_null() {
        return 0;
    }
    let Some(boxed) = build_handle(WasmAlloc(arena), token) else {
        // SAFETY: no handle was published and all local owners have dropped.
        unsafe(contract) { release_arena(arena) };
        return 0;
    };
    LAST_TOKEN.store(token, Ordering::Relaxed);
    LIVE.store(OwnBox::into_raw_with_allocator(boxed).0, Ordering::Relaxed);
    token
}

/// # Safety
/// Serialize module access and cease all use of the handle's buffers before free.
// SAFETY: unique C export. Exclusive module access permits unlinking this node.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_free(handle: u32) {
    // SAFETY: caller excludes concurrent access and reentry during teardown.
    let Some((link, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return };
    h.magic = 0;
    let alloc = h.wasm_alloc;
    let next = h.next.load(Ordering::Relaxed);
    let raw = link.load(Ordering::Relaxed);
    link.store(next, Ordering::Relaxed);
    // SAFETY: after unlinking, raw is the original pointer from the sole
    // owning box. Neither the list nor h is used to access this node again.
    let boxed = unsafe(contract) { OwnBox::from_raw_in(raw, alloc) };
    OwnBox::into_inner(boxed).dispose();
    // SAFETY: all consumers, the erased allocator, and the handle are gone.
    unsafe(contract) { release_arena(alloc.0) };
}

/// Returns zero for an empty request or allocation failure.
///
/// # Safety
/// Serialize module access. Write only within this allocation, between calls,
/// until dealloc or free. Never write to the module's other memory.
// SAFETY: unique C export. The returned offset names a dedicated input block.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_alloc(handle: u32, len: u32) -> u32 {
    // SAFETY: caller excludes concurrent access and reentry through publication.
    let Some((_, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return 0 };
    if len == 0 {
        return 0;
    }
    let Ok(size) = usize::try_from(len) else { return 0 };
    let Ok(layout) = Layout::from_size_align(size, 8) else { return 0 };
    let Ok(block) = h.wasm_alloc.allocate_zeroed(layout) else { return 0 };
    let input = HostBuffer { data: block.cast::<u8>(), layout, alloc: h.wasm_alloc };
    let Ok(addr) = u32::try_from(input.data.as_ptr().expose_provenance()) else { return 0 };
    with alloc = h.erased.handle() {
        if h.inputs.try_push(input).is_err() {
            return 0;
        }
    }
    addr
}

/// # Safety
/// Serialize module access. Pass the original pair once and cease using it.
/// An address can be reissued after deallocation.
// SAFETY: unique C export. Only an exact live allocation can be removed.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_dealloc(handle: u32, ptr_u32: u32, len: u32) {
    // SAFETY: caller excludes concurrent access and all uses of this buffer.
    let Some((_, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return };
    let Ok(size) = usize::try_from(len) else { return };
    let Ok(addr) = usize::try_from(ptr_u32) else { return };
    if let Some(index) = h.inputs.as_slice().iter().position(|input| {
        input.data.as_ptr().addr() == addr && input.layout.size() == size
    }) {
        drop(h.inputs.remove_swap(index));
    }
}

/// # Safety
/// Serialize module access. Read output only between calls, within its reported length.
// SAFETY: unique C export. No host access overlaps the call.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_out_ptr(handle: u32) -> u32 {
    // SAFETY: the caller grants exclusive, non-reentrant access for this call.
    let Some((_, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return 0 };
    u32::try_from(h.output.as_ptr().expose_provenance()).unwrap_or(0)
}

/// # Safety
/// Serialize module access. Read output only between calls, within its reported length.
// SAFETY: unique C export. No host access overlaps the call.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_out_len(handle: u32) -> u32 {
    // SAFETY: the caller grants exclusive, non-reentrant access for this call.
    let Some((_, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return 0 };
    u32::try_from(h.output.len()).unwrap_or(0)
}

/// Return -4 for malformed index data or -5 on allocation failure, preserving the live index.
///
/// # Safety
/// Serialize module access. Finish all host writes before the call and use
/// only live input bytes from this handle. Output borrows must have ended.
// SAFETY: unique C export. No host access overlaps the call.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_load_search(handle: u32, ptr_u32: u32, len: u32) -> i32 {
    // SAFETY: the caller grants exclusive, non-reentrant access for this call.
    let Some((_, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return -1 };
    let Some(bytes) = slice_from_host(h.inputs.as_slice(), ptr_u32, len) else { return -2 };
    let Ok(text) = core::str::from_utf8(bytes) else { return -3 };
    match h.client.load_search_json(text) {
        Ok(()) => 0,
        Err(SearchError::InvalidIndex) => -4,
        Err(SearchError::Capacity(_)) => -5,
    }
}

/// # Safety
/// Serialize module access. Finish all host writes before the call and use
/// only live input bytes from this handle. Output borrows must have ended.
// SAFETY: unique C export. No host access overlaps the call.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_query_search(handle: u32, ptr_u32: u32, len: u32) -> i32 {
    // SAFETY: the caller grants exclusive, non-reentrant access for this call.
    let Some((_, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return -1 };
    let Some(bytes) = slice_from_host(h.inputs.as_slice(), ptr_u32, len) else { return -2 };
    let Ok(query) = core::str::from_utf8(bytes) else { return -3 };
    h.output.clear();
    if h.client.query_search_html(query, &mut h.output).is_err() {
        h.output.clear();
        return -5;
    }
    0
}

/// # Safety
/// Serialize module access. Finish all host writes before the call and use
/// only live input bytes from this handle. Output borrows must have ended.
// SAFETY: unique C export. No host access overlaps the call.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_dispatch(handle: u32, event_code: u32, ptr_u32: u32, len: u32) -> i32 {
    // SAFETY: the caller grants exclusive, non-reentrant access for this call.
    let Some((_, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return -1 };
    let Some(bytes) = slice_from_host(h.inputs.as_slice(), ptr_u32, len) else { return -2 };
    let Ok(arg) = core::str::from_utf8(bytes) else { return -3 };
    let Some(kind) = EventKind::from_code(event_code) else { return -4 };
    h.output.clear();
    match h.client.dispatch(kind, arg, &mut h.output) {
        Ok(()) => 0,
        Err(error) => h.patch_error(error),
    }
}

/// # Safety
/// Serialize module access and end all output borrows before this call.
// SAFETY: unique C export. No host access overlaps the call.
#[unsafe(no_mangle)]
pub unsafe(ffi) extern "C" fn site_wasm_tick(handle: u32, now_ms: u32) -> i32 {
    // SAFETY: the caller grants exclusive, non-reentrant access for this call.
    let Some((_, h)) = (unsafe(contract) { handle_from_u32(handle) }) else { return -1 };
    h.output.clear();
    match h.client.tick(now_ms, &mut h.output) {
        Ok(true) => 1,
        Ok(false) => 0,
        Err(error) => h.patch_error(error),
    }
}
