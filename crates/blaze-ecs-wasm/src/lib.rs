//! Zero-import, `#![no_std]`, `#![blaze::sans_io]` `wasm32-unknown-unknown` C-ABI wrapper over
//! [`blaze_ecs_explorer::ui::ExplorerApp`].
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

use blaze_ecs_explorer::ui::ExplorerApp;
#[cfg(target_arch = "wasm32")]
use blaze_own::Erased;
use blaze_own::cap::{Box, String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};

#[cfg(all(target_arch = "wasm32", not(test)))]
#[panic_handler]
fn wasm_panic(_info: &core::panic::PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

// =============================================================================
// Freestanding `#![no_std]` Module Segregated Free-List Allocator
// =============================================================================

// Classes reserve only a free-list head until a block is requested.
const NUM_CLASSES: usize = 26;
const MIN_CLASS_SHIFT: u32 = 4; // 16 bytes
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
    if !align.is_power_of_two() {
        return None;
    }
    let mask = align.checked_sub(1)?;
    addr.checked_add(mask).map(|v| v & !mask)
}

#[cfg(target_arch = "wasm32")]
fn grow_arena(st: &mut ArenaState, size: usize, align: usize) -> Option<usize> {
    // Extend the current tail only if no host growth intervened. Check
    // the actual aligned end before irreversibly consuming any pages.
    let old_pages = core::arch::wasm32::memory_size::<0>();
    let base = old_pages.checked_mul(WASM_PAGE_BYTES)?;
    if base == 0 || base < st.bump_end { return None; }
    let cursor = if base == st.bump_end { st.bump_ptr } else { base };
    let start = align_up(cursor, align)?;
    let end = start.checked_add(size)?;
    let growth = end.checked_sub(base)?;
    let pages = growth / WASM_PAGE_BYTES + usize::from(growth % WASM_PAGE_BYTES != 0);
    let bytes = pages.checked_mul(WASM_PAGE_BYTES)?;
    if core::arch::wasm32::memory_grow::<0>(pages) != old_pages {
        return None;
    }
    // Leave the last byte unused if the exclusive end is 4 GiB.
    st.bump_end = base.saturating_add(bytes);
    st.bump_ptr = end;
    Some(start)
}

#[cfg(not(target_arch = "wasm32"))]
fn grow_arena(_st: &mut ArenaState, _size: usize, _align: usize) -> Option<usize> {
    None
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
        if root_end > end {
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
                bump_ptr: root_end,
                bump_end: end,
            });
            let alloc = WasmAlloc(state);
            erased.write(Erased::new(alloc));
            let provider: &'static Erased<WasmAlloc> = &*erased;
            let registry = &raw mut (*root).registry;
            registry.write(Registry {
                capability: provider.handle(),
                slots: Vec::new(),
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

// SAFETY: the private constructor gives all copies the same permanent arena.
// Access serializes calls. Blocks come from disjoint bump ranges or exclusively
// popped nodes. Returning the exact size makes the fitting layout unique, so
// deallocation can recover the class without reading before the user's pointer.
unsafe impl Allocator for WasmAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            // A dangling u8 alone would only guarantee byte alignment.
            let dangling = NonNull::new(ptr::without_provenance_mut(layout.align()))
                .ok_or(AllocError)?;
            return Ok(NonNull::slice_from_raw_parts(dangling, 0));
        }
        if self.0.is_null() {
            return Err(AllocError);
        }
        let (cls, block_size) = size_to_class(layout.size()).ok_or(AllocError)?;
        // Natural class alignment costs at most a page of padding for large
        // buffers. A stronger request must also match the recycled address.
        let align = layout.align().max(block_size.min(WASM_PAGE_BYTES));

        // SAFETY: Access serializes all calls into the module arena.
        let st = unsafe { &mut *self.0 };
        // The incoming link is either the class head or the previous node's next.
        let mut link = st.free_lists.get_mut(cls).ok_or(AllocError)?;
        while !link.is_null() && (*link).addr() % align != 0 {
            // SAFETY: each linked node is initialized, exclusive to this free
            // list, and disjoint from the link that points to it.
            link = unsafe { &mut (**link).next };
        }
        let node = *link;
        let raw_block: *mut u8 = if !node.is_null() {
            // SAFETY: deallocate initialized this aligned node at the start
            // of a whole, currently unowned class block. Unlink and clear
            // the private link before returning the bytes to the client.
            *link = unsafe { node.replace(FreeNode { next: ptr::null_mut() }).next };
            node.cast::<u8>()
        } else {
            let aligned_start = align_up(st.bump_ptr, align).ok_or(AllocError)?;
            let next_end = aligned_start.checked_add(block_size).ok_or(AllocError)?;
            if next_end > st.bump_end {
                let start = grow_arena(st, block_size, align).ok_or(AllocError)?;
                ptr::with_exposed_provenance_mut(start)
            } else {
                st.bump_ptr = next_end;
                ptr::with_exposed_provenance_mut(aligned_start)
            }
        };

        let nn = NonNull::new(raw_block).ok_or(AllocError)?;
        Ok(NonNull::slice_from_raw_parts(nn, layout.size()))
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        if layout.size() == 0 {
            return;
        }
        let Some((cls, _)) = size_to_class(layout.size()) else { return };
        // SAFETY: a live allocation implies a permanent arena under exclusive Access.
        let st = unsafe { &mut *self.0 };
        let Some(head_slot) = st.free_lists.get_mut(cls) else { return };
        // Recover the full external WASM block, even if the client returned
        // a pointer reborrowed from a slice shorter than a FreeNode.
        let node = ptr::with_exposed_provenance_mut::<FreeNode>(ptr.as_ptr().expose_provenance());
        // SAFETY: memory_grow supplies external linear memory. The caller
        // relinquished this entire class block, at least 16 bytes in both
        // size and alignment, and no live allocation overlaps it.
        unsafe { node.write(FreeNode { next: *head_slot }) };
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
    live: Option<Box<Handle>>,
}

impl DropWith<Alloc<'static>> for Slot {
    #[blaze::consumes]
    fn drop_with(self, capability: Alloc<'static>) {
        if let Some(handle) = self.live {
            Handle::release(handle, capability);
        }
    }
}

struct Registry {
    capability: Alloc<'static>,
    slots: Vec<Slot>,
    vacant: Option<usize>,
}

impl DropWith<Alloc<'static>> for Registry {
    #[blaze::consumes]
    fn drop_with(self, capability: Alloc<'static>) {
        self.slots.drop_with_alloc_elems(capability);
    }
}

impl Registry {
    fn insert(&mut self, #[blaze::consumes] handle: Box<Handle>) -> *mut Handle {
        let capability = self.capability;
        let pending = LinearGuard::new(handle, |h| Handle::release(h, capability));
        let index = self.vacant.unwrap_or(self.slots.len());
        if index > usize::from(u16::MAX) {
            return ptr::null_mut();
        }
        if self.vacant.is_none() {
            let empty = Slot { generation: 1, next: None, live: None };
            if let Err(refused) = (with alloc = capability { self.slots.try_push(empty) }) {
                refused.value.drop_with(capability);
                return ptr::null_mut();
            }
        }
        let Some(slot) = self.slots.as_mut_slice().get_mut(index) else {
            return ptr::null_mut();
        };
        if slot.live.is_some() {
            return ptr::null_mut();
        }
        self.vacant = slot.next.take();
        let live = Some(LinearGuard::dismiss(pending));
        if let Some(old) = replace_linear(&mut slot.live, live) {
            Handle::release(old, capability);
        }
        ptr::without_provenance_mut((usize::from(slot.generation) << 16) | index)
    }

    fn slot(&mut self, token: *const Handle) -> Option<&mut Slot> {
        // This is an integer token. Odd slot numbers are valid, and no
        // address, alignment or provenance is ever taken from the host.
        if token.is_null() { return None; }
        let bits = token.addr();
        let slot = self.slots.as_mut_slice().get_mut(bits & 0xffff)?;
        if usize::from(slot.generation) != bits >> 16 {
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
        Handle::release(handle, self.capability);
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
        self.registry().slot(token)?.live.as_deref_mut()
    }

    fn handle_in(&mut self, token: *const Handle) -> Option<(&mut Handle, Alloc<'static>)> {
        let capability = self.registry().capability;
        Some((self.handle(token)?, capability))
    }
}

impl Drop for Access {
    fn drop(&mut self) {
        ROOT.store(self.0.as_ptr(), Ordering::Release);
    }
}

type Input = Vec<u8>;

// Reserve room for the supported 256 MiB world snapshot. Limit the
// registration table separately because even empty inputs own a block.
const MAX_INPUT_BYTES: usize = 256 << 20;
const MAX_LIVE_INPUTS: usize = 1 << 16;

/// Opaque WASM Explorer handle owning the client-side ECS world.
pub struct Handle {
    app: ExplorerApp<'static>,
    wgsl_buf: String,
    out_ptr: *const u8,
    inputs: Vec<Input>,
}

impl Handle {
    // Box::drop_with frees its block but does not run contextual teardown on the payload.
    fn release(#[blaze::consumes] handle: Box<Self>, capability: Alloc<'static>) {
        with alloc = capability {
            handle.into_inner().drop_with(capability);
        }
    }
}

impl DropWith<Alloc<'static>> for Handle {
    #[blaze::consumes]
    fn drop_with(self, capability: Alloc<'static>) {
        self.inputs.drop_with_alloc_elems(capability);
        self.wgsl_buf.drop_with(capability);
        self.app.drop_with(capability);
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
    let capability = registry.capability;
    with alloc = capability {
        ExplorerApp::new().map_or_else(
            |_| ptr::null_mut(),
            |app| {
                let handle = Handle {
                    app,
                    wgsl_buf: String::new(),
                    out_ptr: ptr::null(),
                    inputs: Vec::new(),
                };
                Box::try_new(handle).map_or_else(
                    |refused| {
                        refused.value.drop_with(capability);
                        ptr::null_mut()
                    },
                    |boxed| registry.insert(boxed),
                )
            },
        )
    }
}

/// Allocate `len` bytes inside `h`'s WASM arena for host-to-guest inputs.
/// Returns null above 256 MiB per input, at 65,536 live inputs per handle,
/// or if the arena cannot service the request.
///
/// # Safety
/// Use a live token from `explorer_new`. Write only the returned `len` bytes
/// between guest calls. The range expires on free or handle destruction.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_alloc(h: *mut Handle, len: usize) -> *mut u8 {
    let Some(mut access) = Access::acquire(false) else { return ptr::null_mut() };
    let Some((handle, capability)) = access.handle_in(h) else { return ptr::null_mut() };
    if len > MAX_INPUT_BYTES || handle.inputs.len() >= MAX_LIVE_INPUTS {
        return ptr::null_mut();
    }
    with alloc = capability {
        let Ok(input) = Input::try_with_capacity(len.max(1)) else {
            return ptr::null_mut();
        };
        // Empty inputs also need a distinct allocation for host lookup.
        let mut input = LinearGuard::new(input, |v| v.drop_with(capability));
        if input.try_resize(len, 0).is_err() {
            return ptr::null_mut();
        }
        let ptr = input.as_mut_ptr();
        if let Err(refused) = handle.inputs.try_push(LinearGuard::dismiss(input)) {
            refused.value.drop_with(capability);
            return ptr::null_mut();
        }
        ptr
    }
}

/// Free a buffer previously returned by [`explorer_alloc`].
///
/// # Safety
/// Use the original live token, pointer and length together. The host
/// must stop accessing the buffer before freeing it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_free(h: *mut Handle, ptr: *mut u8, len: usize) {
    let Some(mut access) = Access::acquire(false) else { return };
    let Some((handle, capability)) = access.handle_in(h) else { return };
    let index = handle.inputs.as_slice().iter().position(|b| {
        b.as_slice().as_ptr() == ptr.cast_const() && b.len() == len
    });
    if let Some(index) = index {
        handle.inputs.remove_swap(index).drop_with(capability);
    }
}

/// Destroy an Explorer handle created by [`explorer_new`].
///
/// # Safety
/// Use the live token once. The host must stop accessing all buffers owned
/// by this handle before destruction.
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
    let Some((handle, capability)) = access.handle_in(h) else { return 0 };
    let Some(bytes) = input_bytes(handle.inputs.as_slice(), ptr, len) else { return 0 };
    with alloc = capability {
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
    let Some((handle, capability)) = access.handle_in(h) else { return 0 };
    let Some(bytes) = input_bytes(handle.inputs.as_slice(), ptr, len) else { return 0 };
    with alloc = capability {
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
    let Some((handle, capability)) = access.handle_in(h) else { return 0 };
    let ptr_len = with alloc = capability {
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
    let Some((handle, capability)) = access.handle_in(h) else { return 0 };
    let ptr_len = with alloc = capability {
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
    let Some((handle, capability)) = access.handle_in(h) else { return 0 };
    let ptr_len = with alloc = capability {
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
    let Some((handle, capability)) = access.handle_in(h) else { return 0 };
    let ptr_len = with alloc = capability {
        let s = handle.app.fit_graph_json();
        (s.as_ptr(), s.len())
    };
    handle.out_ptr = ptr_len.0;
    ptr_len.1
}

// Borrow the module capability only while formatting the shader.
struct ShaderWriter<'a>(&'a mut String, &'a Alloc<'static>);

impl core::fmt::Write for ShaderWriter<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let capability = *self.1;
        let result = with alloc = capability { self.0.try_push_str(s) };
        match result {
            Ok(()) => Ok(()),
            Err(AllocFailure::CapacityOverflow { .. }) => {
                self.0.clear();
                Err(core::fmt::Error)
            }
            Err(AllocFailure::Refused { .. }) => {
                // Return the partial buffer to the arena under memory pressure.
                replace_linear(self.0, String::new()).drop_with(capability);
                Err(core::fmt::Error)
            }
        }
    }
}

/// Emit WebGPU edge quad WGSL directly from Rust via `gpu::emit::emit_wgsl`.
///
/// # Safety
/// `h` from `explorer_new`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn explorer_wgsl_edge(h: *mut Handle) -> usize {
    let Some(mut access) = Access::acquire(false) else { return 0 };
    let Some((handle, capability)) = access.handle_in(h) else { return 0 };
    handle.wgsl_buf.clear();
    if shaders::emit_edge_wgsl(&mut ShaderWriter(&mut handle.wgsl_buf, &capability)).is_err() {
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
    let Some((handle, capability)) = access.handle_in(h) else { return 0 };
    handle.wgsl_buf.clear();
    if shaders::emit_node_wgsl(&mut ShaderWriter(&mut handle.wgsl_buf, &capability)).is_err() {
        handle.out_ptr = ptr::null();
        return 0;
    }
    handle.out_ptr = handle.wgsl_buf.as_ptr();
    handle.wgsl_buf.len()
}

/// Pointer to the latest rendered UTF-8 output buffer.
///
/// # Safety
/// Use a live token. Read only the returned render length, before any
/// mutation or drop. Reacquire host views after memory growth.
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
    let Some((handle, capability)) = access.handle_in(h) else { return };
    if !dt.is_finite() || dt < 0.0 { return; }
    with alloc = capability {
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
    use super::{align_up, exact_slot, size_to_class};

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
    fn over_aligned_reuse_preserves_skipped_blocks() -> Result<(), core::alloc::LayoutError> {
        use super::{Allocator, ArenaState, FreeNode, Layout, NUM_CLASSES, WasmAlloc, ptr};

        #[repr(align(32))]
        struct Pair([u8; 32]);
        let mut blocks = Pair([0; 32]);
        let aligned = blocks.0.as_mut_ptr().cast::<FreeNode>();
        let head = aligned.cast::<u8>().wrapping_add(16).cast::<FreeNode>();
        // SAFETY: both 16-byte blocks fit and are aligned for FreeNode.
        unsafe {
            aligned.write(FreeNode { next: ptr::null_mut() });
            head.write(FreeNode { next: aligned });
        }
        let mut state = ArenaState {
            free_lists: [ptr::null_mut(); NUM_CLASSES],
            bump_ptr: 0,
            bump_end: 0,
        };
        state.free_lists[0] = head;
        let alloc = WasmAlloc(&raw mut state);
        for (align, expected) in [(32, aligned), (16, head)] {
            let block = alloc.allocate(Layout::from_size_align(16, align)?);
            assert!(matches!(block, Ok(p) if p.cast::<FreeNode>().as_ptr() == expected));
        }
        assert!(state.free_lists[0].is_null());
        Ok(())
    }

    #[test]
    fn arena_covers_snapshot_and_rejects_overflow() {
        let payload = 256usize << 20;
        let (_, block) = size_to_class(payload).expect("snapshot class");
        assert_eq!(block, payload);
        assert_eq!(size_to_class(usize::MAX), None);
        assert_eq!(align_up(usize::MAX, 16), None);
    }

    #[cfg(target_arch = "wasm32")]
    #[test]
    fn input_views_require_owned_utf8_prefixes_and_exclusive_access() {
        use super::{
            Access, LinearGuard, explorer_alloc, explorer_drop, explorer_free, explorer_new,
            explorer_wgsl_edge, explorer_wgsl_node, input_bytes,
        };

        let token = explorer_new();
        assert!(!token.is_null());
        let owner = LinearGuard::new(token, |h| {
            // SAFETY: this guard is the sole owner and outlives every input view and Access.
            unsafe { explorer_drop(h) };
        });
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
        // SAFETY: all views have ended. Free the first buffer and leave the second
        // buffer and shader storage for contextual teardown through the slot.
        unsafe {
            explorer_free(token, ptr, 3);
            assert!(!explorer_alloc(token, 1).is_null());
            assert!(explorer_wgsl_edge(token) > 0);
            assert!(explorer_wgsl_node(token) > 0);
        }
        drop(owner);
        let mut access = Access::acquire(false).expect("registry");
        assert!(access.handle(token).is_none());
    }
}
