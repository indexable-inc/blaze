//! Zero-import, `#![no_std]`, `#![blaze::sans_io]` `wasm32-unknown-unknown` C-ABI wrapper over
//! [`blaze_ecs::ui::ExplorerApp`].
//!
//! All relational ECS state (`ChildOf` / `IsA` pairs, `GraphNode`, `SpatialBody`), compact
//! Phosphor-icon HTML rendering, Cmd+F matching, Rust-to-WGSL shader emission (`gpu::emit::emit_wgsl`),
//! and WebGPU node/edge instance buffer packing run inside WASM linear memory with zero `std`,
//! zero `alloc` crate, one module-local registry pointer, and zero JS dependencies.
//!
//! The host owns only the returned input ranges until free/drop. A reused
//! address does not revive the old allocation. Output views are read-only
//! until the next mutation and must be reacquired after linear memory grows.
//! Never write linear memory while a guest call is executing.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]
#![blaze::trust(
    unsafe,
    reason = "wasm32 C-ABI boundary and freestanding linear-memory allocator over wasm32::memory_grow"
)]

pub mod shaders;

use core::alloc::{AllocError, Allocator, Layout};
use core::ptr::{self, NonNull};
use core::sync::atomic::{AtomicPtr, Ordering};

use blaze_ecs::ui::ExplorerApp;
#[cfg(target_arch = "wasm32")]
use blaze_own::Erased;
use blaze_own::{Alloc, Box as OwnBox, String as OwnString, Vec as OwnVec};

#[cfg(all(target_arch = "wasm32", not(test)))]
#[panic_handler]
fn wasm_panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

// =============================================================================
// Freestanding `#![no_std]` Module Segregated Free-List Allocator
// =============================================================================

const HEADER_BYTES: usize = 16;
// The shipped JSON reader accepts 256 MiB. A payload at that boundary
// plus its allocation header needs the next class (512 MiB). Classes
// reserve only a free-list head until a block is actually requested.
const NUM_CLASSES: usize = 26;
const MIN_CLASS_SHIFT: u32 = 4; // 16 bytes
#[cfg(target_arch = "wasm32")]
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

/// Copyable reference to the module's freestanding WASM linear-memory arena.
#[derive(Clone, Copy)]
pub struct WasmAlloc(*mut ArenaState);

#[cfg(target_arch = "wasm32")]
#[repr(C)]
struct ArenaRoot {
    state: ArenaState,
    erased: Erased<WasmAlloc>,
    registry: Registry,
}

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
        let prev = core::arch::wasm32::memory_grow::<0>(pages);
        if prev == usize::MAX {
            return false;
        }
        let Some(base) = prev.checked_mul(WASM_PAGE_BYTES) else { return false };
        if base == 0 {
            return false;
        }
        // The exclusive end of a full 4 GiB memory is not representable. Leave
        // the final byte unused instead of wrapping back to address zero.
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

fn new_arena() -> Option<*mut Registry> {
    #[cfg(target_arch = "wasm32")]
    {
        let pages = 8usize;
        let prev = core::arch::wasm32::memory_grow::<0>(pages);
        let base = prev.checked_mul(WASM_PAGE_BYTES)?;
        if base == 0 || base % core::mem::align_of::<ArenaRoot>() != 0 {
            return None;
        }
        let end = base.saturating_add(pages.saturating_mul(WASM_PAGE_BYTES));
        let root_end = base.checked_add(core::mem::size_of::<ArenaRoot>())?;
        let first_free = align_up(root_end, HEADER_BYTES)?;
        if first_free > end {
            return None;
        }
        let root: *mut ArenaRoot = ptr::with_exposed_provenance_mut(base);
        // SAFETY: the aligned root fits in freshly grown memory. WASM growth preserves
        // linear addresses, and the bump allocator skips the root permanently. Only the
        // whole initialized Erased field is shared for the instance lifetime. Its pointer
        // targets the disjoint state field, mutated only by the single-threaded allocator.
        unsafe {
            let state = &raw mut (*root).state;
            let erased = &raw mut (*root).erased;
            state.write(ArenaState {
                free_lists: [ptr::null_mut(); NUM_CLASSES],
                bump_ptr: first_free,
                bump_end: end,
            });
            let alloc = WasmAlloc(state);
            erased.write(Erased::new(alloc));
            let provider: &'static Erased<WasmAlloc> = &*erased;
            let registry = &raw mut (*root).registry;
            registry.write(Registry {
                alloc,
                capability: provider.handle(),
                slots: OwnVec::new_in(alloc),
                vacant: None,
            });
            Some(registry)
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        None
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
        // Blocks begin on a HEADER_BYTES boundary. The first aligned address
        // after the header is therefore at most `align` bytes from the base.
        let total = size.checked_add(align).ok_or(AllocError)?;
        let (cls, block_size) = size_to_class(total).ok_or(AllocError)?;

        // SAFETY: Access serializes all calls into the module arena.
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

        let base_addr = raw_block.addr();
        let user_addr = align_up(base_addr.checked_add(HEADER_BYTES).ok_or(AllocError)?, align)
            .ok_or(AllocError)?;
        if user_addr.checked_add(size).ok_or(AllocError)?
            > base_addr.checked_add(block_size).ok_or(AllocError)?
        {
            return Err(AllocError);
        }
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

    unsafe fn deallocate(&self, ptr: NonNull<u8>, _layout: Layout) {
        if self.0.is_null() {
            return;
        }
        let user_addr = ptr.as_ptr().addr();
        if user_addr < HEADER_BYTES {
            return;
        }
        let header_ptr = ptr.as_ptr().with_addr(user_addr - HEADER_BYTES).cast::<usize>();
        // SAFETY: written by `allocate` right before `ptr`.
        let (base_addr, cls) = unsafe { (header_ptr.read(), header_ptr.add(1).read()) };
        // SAFETY: single-threaded wasm32 guest; raw block is >= 16 bytes aligned for FreeNode.
        let st = unsafe { &mut *self.0 };
        let Some(head_slot) = st.free_lists.get_mut(cls) else { return };
        let node = ptr.as_ptr().with_addr(base_addr).cast::<FreeNode>();
        // SAFETY: the caller relinquished this aligned block, large enough for a FreeNode.
        unsafe {
            (*node).next = *head_slot;
        }
        *head_slot = node;
    }
}

// =============================================================================
// C-ABI Exports (Zero Imports, Zero wasm-bindgen)
// =============================================================================

// No exported argument is ever dereferenced. Opaque pointer bits encode a
// generation (high 16) and slot (low 16). Retire slots before generation wrap.
// Reusing the module arena lets repeated create/drop cycles reuse freed pages.
struct Slot {
    generation: u16,
    next: Option<usize>,
    // Owns exactly one raw OwnBox while occupied. Only remove reboxes it.
    live: Option<*mut Handle>,
}

struct Registry {
    alloc: WasmAlloc,
    capability: Alloc<'static>,
    slots: OwnVec<Slot, WasmAlloc>,
    vacant: Option<usize>,
}

impl Registry {
    fn insert(&mut self, handle: OwnBox<Handle, WasmAlloc>) -> *mut Handle {
        let index = self.vacant.unwrap_or(self.slots.len());
        if index > usize::from(u16::MAX) {
            OwnBox::into_inner(handle).free();
            return ptr::null_mut();
        }
        if self.vacant.is_none() {
            let empty = Slot { generation: 1, next: None, live: None };
            if self.slots.try_push(empty).is_err() {
                OwnBox::into_inner(handle).free();
                return ptr::null_mut();
            }
        }
        let Some(slot) = self.slots.as_mut_slice().get_mut(index) else {
            OwnBox::into_inner(handle).free();
            return ptr::null_mut();
        };
        self.vacant = slot.next.take();
        slot.live = Some(OwnBox::into_raw_with_allocator(handle).0);
        ptr::without_provenance_mut((usize::from(slot.generation) << 16) | index)
    }

    fn slot(&mut self, token: *const Handle) -> Option<&mut Slot> {
        let slot = self.slots.as_mut_slice().get_mut(token.addr() & 0xffff)?;
        if usize::from(slot.generation) != token.addr() >> 16 {
            return None;
        }
        Some(slot)
    }

    fn remove(&mut self, token: *const Handle) {
        let vacant = self.vacant;
        let Some(slot) = self.slot(token) else { return };
        let Some(handle) = slot.live.take() else { return };
        if let Some(next) = slot.generation.checked_add(1) {
            slot.generation = next;
            slot.next = vacant;
            self.vacant = Some(token.addr() & 0xffff);
        }
        // SAFETY: take removed the sole pointer produced by into_raw_with_allocator.
        // The module allocator is the same one used for every live handle.
        let boxed = unsafe { OwnBox::from_raw_in(handle, self.alloc) };
        OwnBox::into_inner(boxed).free();
    }
}

// A single module-local root. Reject concurrent/reentrant calls rather than
// constructing overlapping references to allocator state or to a live app.
static ROOT: AtomicPtr<Registry> = AtomicPtr::new(ptr::null_mut());

struct Access(NonNull<Registry>);

impl Access {
    fn acquire(create: bool) -> Option<Self> {
        let busy = ptr::without_provenance_mut(1);
        let mut root = ROOT.swap(busy, Ordering::Acquire);
        if root == busy {
            return None;
        }
        if root.is_null() && create {
            if let Some(fresh) = new_arena() {
                root = fresh;
            }
        }
        let Some(root) = NonNull::new(root) else {
            ROOT.store(ptr::null_mut(), Ordering::Release);
            return None;
        };
        Some(Self(root))
    }

    fn registry(&mut self) -> &mut Registry {
        // SAFETY: the only published non-null, non-busy pointer is to the
        // permanent aligned Registry in ArenaRoot. Access holds it exclusively.
        unsafe { self.0.as_mut() }
    }

    fn handle(&mut self, token: *const Handle) -> Option<&mut Handle> {
        let handle = self.registry().slot(token)?.live?;
        // SAFETY: the occupied slot owns this allocation. The borrow of Access
        // prevents removal or a second lookup for the lifetime of the result.
        Some(unsafe { &mut *handle })
    }
}

impl Drop for Access {
    fn drop(&mut self) {
        ROOT.store(self.0.as_ptr(), Ordering::Release);
    }
}

type Input = OwnVec<u8, WasmAlloc>;

/// Opaque WASM Explorer handle owning its client-side relational [`blaze_ecs::World`].
pub struct Handle {
    alloc: WasmAlloc,
    capability: Alloc<'static>,
    app: ExplorerApp<'static>,
    wgsl_buf: OwnString<WasmAlloc>,
    out_ptr: *const u8,
    inputs: OwnVec<Input, WasmAlloc>,
}

impl Handle {
    #[blaze::consumes]
    fn free(self) {
        with alloc = self.capability {
            self.app.free();
        }
    }
}

// Slice only a registered allocation. Input buffers are zero-initialized, so
// even a short host write cannot expose uninitialized or recycled app bytes.
fn input_bytes(inputs: &[Input], ptr: *const u8, len: usize) -> Option<&[u8]> {
    let buffer = inputs.iter().find(|b| b.as_slice().as_ptr() == ptr)?;
    let bytes = buffer.as_slice().get(..len)?;
    if core::str::from_utf8(bytes).is_err() { return None; }
    Some(bytes)
}

/// Create an Explorer. The returned value is an opaque token, never an address.
#[unsafe(no_mangle)]
pub extern "C" fn explorer_new() -> *mut Handle {
    let Some(mut access) = Access::acquire(true) else { return ptr::null_mut() };
    let registry = access.registry();
    let alloc = registry.alloc;
    let capability = registry.capability;
    let Ok(app) = (with alloc = capability { ExplorerApp::new() }) else {
        return ptr::null_mut();
    };
    let boxed = OwnBox::try_new_in(
        Handle {
            alloc,
            capability,
            app,
            wgsl_buf: OwnString::new_in(alloc),
            out_ptr: ptr::null(),
            inputs: OwnVec::new_in(alloc),
        },
        alloc,
    );
    match boxed {
        Ok(b) => registry.insert(b),
        Err(refused) => {
            refused.value.free();
            ptr::null_mut()
        }
    }
}

/// Allocate `len` bytes inside `h`'s WASM arena for host-to-guest inputs.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_alloc(h: *mut Handle, len: usize) -> *mut u8 {
    let Some(mut access) = Access::acquire(false) else { return ptr::null_mut() };
    let Some(handle) = access.handle(h) else { return ptr::null_mut() };
    let Ok(mut input) = Input::try_with_capacity_in(len.max(1), handle.alloc) else {
        return ptr::null_mut();
    };
    input.resize(len, 0);
    let ptr = input.as_mut_ptr();
    if handle.inputs.try_push(input).is_err() {
        return ptr::null_mut();
    }
    ptr
}

/// Free a buffer previously returned by [`explorer_alloc`].
///
/// # Safety
/// The host must stop accessing the buffer before freeing it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_free(h: *mut Handle, ptr: *mut u8, len: usize) {
    let Some(mut access) = Access::acquire(false) else { return };
    let Some(handle) = access.handle(h) else { return };
    let index = handle.inputs.as_slice().iter().position(|b| {
        b.as_slice().as_ptr() == ptr.cast_const() && b.len() == len
    });
    if let Some(index) = index {
        drop(handle.inputs.remove_swap(index));
    }
}

/// Destroy an Explorer handle created by [`explorer_new`].
///
/// # Safety
/// The host must stop accessing all buffers owned by this handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_drop(h: *mut Handle) {
    let Some(mut access) = Access::acquire(false) else { return };
    access.registry().remove(h);
}

/// Load a `/api/world` JSON snapshot into the client-side relational ECS. Returns `1` on success.
///
/// # Safety
/// `h` from `explorer_new`. For nonempty input, `ptr..ptr+len` must be a live, readable
/// `explorer_alloc` buffer disjoint from the handle and app state.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_load_world(h: *mut Handle, ptr: *const u8, len: usize) -> i32 {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    let Some(bytes) = input_bytes(handle.inputs.as_slice(), ptr, len) else { return 0 };
    with alloc = handle.capability {
        i32::from(handle.app.load_world_json(bytes))
    }
}

/// Apply a JSON UI action to the client-side relational ECS. Returns `1` if handled.
///
/// # Safety
/// `h` from `explorer_new`. For nonempty input, `ptr..ptr+len` must be a live, readable
/// `explorer_alloc` buffer disjoint from the handle and app state.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_action(h: *mut Handle, ptr: *const u8, len: usize) -> i32 {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    let Some(bytes) = input_bytes(handle.inputs.as_slice(), ptr, len) else { return 0 };
    with alloc = handle.capability {
        i32::from(handle.app.apply_action_json(bytes))
    }
}

/// Render sidebar HTML into the handle's output buffer, returning its byte length.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_render_sidebar(h: *mut Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    let ptr_len = with alloc = handle.capability {
        let s = handle.app.render_sidebar();
        (s.as_ptr(), s.len())
    };
    handle.out_ptr = ptr_len.0;
    ptr_len.1
}

/// Render main view HTML into the handle's output buffer, returning its byte length.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_render_main(h: *mut Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    let ptr_len = with alloc = handle.capability {
        let s = handle.app.render_main();
        (s.as_ptr(), s.len())
    };
    handle.out_ptr = ptr_len.0;
    ptr_len.1
}

/// Render status JSON (tabs, counts, Cmd+F bar) into the output buffer, returning its byte length.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_render_status(h: *mut Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    let ptr_len = with alloc = handle.capability {
        let s = handle.app.render_status_json();
        (s.as_ptr(), s.len())
    };
    handle.out_ptr = ptr_len.0;
    ptr_len.1
}

/// Compute WebGPU fit bounds JSON `[cx, cy, w, h]` into the output buffer.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_fit_graph(h: *mut Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    let ptr_len = with alloc = handle.capability {
        let s = handle.app.fit_graph_json();
        (s.as_ptr(), s.len())
    };
    handle.out_ptr = ptr_len.0;
    ptr_len.1
}

// OwnString's fmt::Write implementation uses infallible growth. Translate
// allocation failures into fmt::Error before publishing a partial shader.
struct ShaderWriter<'a>(&'a mut OwnString<WasmAlloc>);

impl core::fmt::Write for ShaderWriter<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.0.try_push_str(s).map_err(|_| core::fmt::Error)
    }
}

/// Emit WebGPU edge quad WGSL directly from Rust via `gpu::emit::emit_wgsl`.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_wgsl_edge(h: *mut Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    handle.wgsl_buf.clear();
    if shaders::emit_edge_wgsl(&mut ShaderWriter(&mut handle.wgsl_buf)).is_err() {
        handle.out_ptr = ptr::null();
        return 0;
    }
    handle.out_ptr = handle.wgsl_buf.as_ptr();
    handle.wgsl_buf.len()
}

/// Emit WebGPU SDF node WGSL directly from Rust via `gpu::emit::emit_wgsl`.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_wgsl_node(h: *mut Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    handle.wgsl_buf.clear();
    if shaders::emit_node_wgsl(&mut ShaderWriter(&mut handle.wgsl_buf)).is_err() {
        handle.out_ptr = ptr::null();
        return 0;
    }
    handle.out_ptr = handle.wgsl_buf.as_ptr();
    handle.wgsl_buf.len()
}

/// Pointer to the latest rendered UTF-8 output buffer.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_out_ptr(h: *const Handle) -> *const u8 {
    let Some(mut access) = Access::acquire(false) else { return ptr::null() };
    let Some(handle) = access.handle(h) else { return ptr::null() };
    handle.out_ptr
}

/// Advance client-side relational ECS physics & pack WebGPU node/edge instance buffers.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_step(h: *mut Handle, dt: f32) {
    let Some(mut access) = Access::acquire(false) else { return };
    let Some(handle) = access.handle(h) else { return };
    if !dt.is_finite() || dt < 0.0 { return; }
    with alloc = handle.capability {
        handle.app.step_graph(dt);
    }
}

/// Pointer to packed `f32` WebGPU node instances (`8` floats per node).
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_nodes_ptr(h: *const Handle) -> *const f32 {
    let Some(mut access) = Access::acquire(false) else { return ptr::null() };
    let Some(handle) = access.handle(h) else { return ptr::null() };
    handle.app.gpu.nodes.as_ptr()
}

/// Number of `f32` elements in the packed WebGPU node buffer (`8 * node_count`).
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_nodes_len(h: *const Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    handle.app.gpu.nodes.len()
}

/// Pointer to packed `f32` WebGPU edge instances (`8` floats per edge).
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_edges_ptr(h: *const Handle) -> *const f32 {
    let Some(mut access) = Access::acquire(false) else { return ptr::null() };
    let Some(handle) = access.handle(h) else { return ptr::null() };
    handle.app.gpu.edges.as_ptr()
}

/// Number of `f32` elements in the packed WebGPU edge buffer (`8 * edge_count`).
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_edges_len(h: *const Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    handle.app.gpu.edges.len()
}

/// Pointer to packed UTF-8 JSON label coordinates for crisp 2D canvas text over WebGPU.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_labels_ptr(h: *const Handle) -> *const u8 {
    let Some(mut access) = Access::acquire(false) else { return ptr::null() };
    let Some(handle) = access.handle(h) else { return ptr::null() };
    handle.app.gpu.labels.as_ptr()
}

/// Byte length of the JSON label coordinates buffer.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_labels_len(h: *const Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some(handle) = access.handle(h) else { return 0 };
    handle.app.gpu.labels.len()
}

// Includes the UI's spatial projection plus the velocity arrow endpoint.
const MAX_COORD: f32 = 1.0e13;

fn valid_position(x: f32, y: f32) -> bool {
    x.abs() <= MAX_COORD && y.abs() <= MAX_COORD
}

fn pick_slot(h: *const Handle, wx: f32, wy: f32, pad: f32) -> Option<u32> {
    if !valid_position(wx, wy) || !(0.0..=MAX_COORD).contains(&pad) {
        return None;
    }
    let mut access = Access::acquire(false)?;
    access.handle(h)?.app.pick_graph_slot(wx, wy, pad)
}

/// Hit-test WebGPU graph nodes. Returns `-1` on a miss or a slot outside i32.
/// Use [`explorer_graph_pick_slot`] for the complete slot domain.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_pick(h: *const Handle, wx: f32, wy: f32, pad: f32) -> i32 {
    match pick_slot(h, wx, wy, pad) {
        Some(slot) => i32::try_from(slot).unwrap_or(-1),
        None => -1,
    }
}

/// Hit-test in world coordinates. A JS Number represents every u32 slot and
/// the `-1` miss sentinel exactly, including slots with the high bit set.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_pick_slot(h: *const Handle, wx: f32, wy: f32, pad: f32) -> f64 {
    pick_slot(h, wx, wy, pad).map_or(-1.0, f64::from)
}

/// Pin/drag a WebGPU graph node in the client-side relational ECS.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_drag(
    h: *mut Handle,
    slot: u32,
    wx: f32,
    wy: f32,
    active: i32,
) {
    let Some(mut access) = Access::acquire(false) else { return };
    let Some(handle) = access.handle(h) else { return };
    if active == 0 || valid_position(wx, wy) {
        handle.app.drag_graph(slot, wx, wy, active != 0);
    }
}

/// Update hovered node slot (`< 0` clears hover) for neighbor highlighting in WebGPU.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_hover(h: *mut Handle, slot: i32) {
    let Some(mut access) = Access::acquire(false) else { return };
    let Some(handle) = access.handle(h) else { return };
    handle.app.hover_graph(slot);
}

fn exact_slot(value: f64) -> Option<u32> {
    if !(0.0..=f64::from(u32::MAX)).contains(&value) {
        return None;
    }
    // In [2^52, 2^53) binary64 values are one integer apart. Recover
    // that offset, then reject any fractional input rounded by the add.
    let base = f64::from_bits(0x4330_0000_0000_0000);
    let offset = (base + value).to_bits() - base.to_bits();
    let Ok(slot) = u32::try_from(offset) else { return None };
    (f64::from(slot) == value).then_some(slot)
}

/// Apply the full-width result of [`explorer_graph_pick_slot`]. Only `-1`
/// clears hover. Invalid numbers leave the current hover unchanged.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_graph_hover_slot(h: *mut Handle, slot: f64) {
    let target = if slot == -1.0 {
        None
    } else {
        let Some(slot) = exact_slot(slot) else { return };
        Some(slot)
    };
    let Some(mut access) = Access::acquire(false) else { return };
    let Some(handle) = access.handle(h) else { return };
    handle.app.hover_graph_slot(target);
}

#[cfg(test)]
mod tests {
    use super::{HEADER_BYTES, align_up, exact_slot, size_to_class};

    #[test]
    fn hover_accepts_only_exact_slot_numbers() {
        for slot in [0, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
            assert_eq!(exact_slot(f64::from(slot)), Some(slot));
        }
        for bad in [-1.0, 0.5, 4_294_967_296.0, f64::INFINITY, f64::NAN] {
            assert_eq!(exact_slot(bad), None);
        }
    }

    #[test]
    fn arena_covers_snapshot_with_header_and_rejects_overflow() {
        let payload = 256usize << 20;
        let (_, block) = size_to_class(payload + HEADER_BYTES).expect("snapshot class");
        assert!(block >= payload + HEADER_BYTES);
        assert_eq!(size_to_class(usize::MAX), None);
        assert_eq!(align_up(usize::MAX, HEADER_BYTES), None);
    }

    #[cfg(target_arch = "wasm32")]
    #[test]
    fn input_views_require_owned_utf8_prefixes_and_exclusive_access() {
        use super::{Access, explorer_alloc, explorer_drop, explorer_free, explorer_new, input_bytes};

        let token = explorer_new();
        assert!(!token.is_null());
        // SAFETY: the token stays live until the final drop, and the only write
        // is to its three-byte input allocation before borrowing the registry.
        let ptr = unsafe { explorer_alloc(token, 3) };
        assert!(!ptr.is_null());
        // SAFETY: all three bytes belong to the just-allocated host input.
        unsafe { ptr.copy_from_nonoverlapping("é!".as_ptr(), 3) };
        {
            let mut access = Access::acquire(false).expect("registry");
            assert!(Access::acquire(false).is_none());
            let inputs = access.handle(token).expect("handle").inputs.as_slice();
            assert_eq!(input_bytes(inputs, ptr, 3), Some("é!".as_bytes()));
            assert_eq!(input_bytes(inputs, ptr, 2), Some("é".as_bytes()));
            assert_eq!(input_bytes(inputs, ptr, 1), None);
            assert_eq!(input_bytes(inputs, ptr, 4), None);
            assert_eq!(input_bytes(inputs, ptr, usize::MAX), None);
            assert_eq!(input_bytes(inputs, ptr.wrapping_add(1), 0), None);
            assert_eq!(input_bytes(&[], ptr, 0), None);
        }
        // SAFETY: all views have ended. Release the exact allocation and its owner once.
        unsafe {
            explorer_free(token, ptr, 3);
            explorer_drop(token);
        }
        let mut access = Access::acquire(false).expect("registry");
        assert!(access.handle(token).is_none());
    }
}
