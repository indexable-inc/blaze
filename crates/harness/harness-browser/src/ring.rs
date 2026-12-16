//! Frames for the app: per watched view a ring of three IOSurfaces of the host's own (BGRA8), filled by Metal blits
//! from the IOSurface CEF hands `OnAcceleratedPaint`, plus a select box's popup kept in a texture of its own and blitted
//! over the view at its rect, so the app sees one picture.
//!
//! Which slot the host may write is the sans-IO core in slots.rs: never one the app latched or may still adopt. This
//! file is its Metal driver: it holds no decision of its own but the blit clamp.
//!
//! Lifetimes (the unsafe assumptions):
//! - CEF's IOSurface (`AcceleratedPaintInfo::shared_texture_io_surface`) belongs to CEF's pool and is valid only during
//!   the callback; the texture wrapping it is dropped before the callback returns, and every blit reading it has
//!   completed (`waitUntilCompleted`) by then. Nothing keeps a reference past the call.
//! - A ring slot's IOSurface is ours (+1 from `IOSurfaceCreate`, held by its `Surface`) and its texture holds its own
//!   reference to the surface, so both live as long as the `Slot`. The app holds its own references through the ports
//!   it was sent, so dropping a ring while the app still draws it is safe.
//! - Everything here runs on the UI (main) thread, where the device and queue were made.
//!
//! The `extern` statics below are framework symbols (CF/IOSurface constants), not state of ours.
use core::ffi::c_void;

use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_mach::iosurface::Surface;
use objc2::rc::Retained;
use objc2::runtime::ProtocolObject;
use objc2_foundation::NSError;
use objc2_io_surface::IOSurfaceRef;
use objc2_metal::{
    MTLBlitCommandEncoder, MTLCommandBuffer, MTLCommandBufferStatus, MTLCommandEncoder, MTLCommandQueue, MTLCreateSystemDefaultDevice, MTLDevice, MTLOrigin,
    MTLPixelFormat, MTLSize, MTLStorageMode, MTLTexture, MTLTextureDescriptor, MTLTextureUsage,
};

pub type Tex = Retained<ProtocolObject<dyn MTLTexture>>;

pub use crate::slots::SLOTS;
use crate::slots::Slots;

// ---------------------------------------------------------------- IOSurfaceCreate, by hand (four keys)

// SAFETY: the IOSurface C ABI uses CFStringRef keys, opaque references and size_t dimensions.
#[link(name = "IOSurface", kind = "framework")]
unsafe extern "C" {
    #[link_name = "kIOSurfaceWidth"]
    static IO_SURFACE_WIDTH: *const c_void;
    #[link_name = "kIOSurfaceHeight"]
    static IO_SURFACE_HEIGHT: *const c_void;
    #[link_name = "kIOSurfaceBytesPerElement"]
    static IO_SURFACE_BYTES_PER_ELEMENT: *const c_void;
    #[link_name = "kIOSurfacePixelFormat"]
    static IO_SURFACE_PIXEL_FORMAT: *const c_void;
    fn IOSurfaceCreate(properties: *const c_void) -> *mut c_void;
    fn IOSurfaceGetWidth(surface: *mut c_void) -> usize;
    fn IOSurfaceGetHeight(surface: *mut c_void) -> usize;
    fn IOSurfaceGetBytesPerRow(surface: *mut c_void) -> usize;
    fn IOSurfaceGetAllocSize(surface: *mut c_void) -> usize;
}

// SAFETY: CFIndex is pointer-sized. Only the addresses of the opaque callback tables are passed.
#[link(name = "CoreFoundation", kind = "framework")]
unsafe extern "C" {
    #[link_name = "kCFTypeDictionaryKeyCallBacks"]
    static CF_TYPE_DICTIONARY_KEY_CALLBACKS: c_void;
    #[link_name = "kCFTypeDictionaryValueCallBacks"]
    static CF_TYPE_DICTIONARY_VALUE_CALLBACKS: c_void;
    fn CFDictionaryCreateMutable(alloc: *const c_void, capacity: isize, keys: *const c_void, values: *const c_void) -> *mut c_void;
    fn CFDictionarySetValue(dict: *mut c_void, key: *const c_void, value: *const c_void);
    fn CFNumberCreate(alloc: *const c_void, the_type: isize, value: *const c_void) -> *const c_void;
    fn CFRelease(cf: *const c_void);
}

const K_CF_NUMBER_SINT32: isize = 3;
/// 'BGRA' (kCVPixelFormatType_32BGRA).
const BGRA: i32 = 0x4247_5241;

/// One non-null Create reference, independent of references held by the dictionary.
struct CreatedCf(*const c_void);

impl Drop for CreatedCf {
    fn drop(&mut self) {
        // SAFETY: each guard owns exactly one checked CF Create result.
        unsafe { CFRelease(self.0) };
    }
}

/// Both dimensions must fit the SInt32 properties, and the packed texture must fit in memory.
fn bgra_size<T: TryFrom<u32>>(w: u32, h: u32) -> Result<(T, T), GpuError> {
    if w == 0 || h == 0 {
        return Err(GpuError::Empty { w, h });
    }
    let (Ok(width), Ok(height)) = (T::try_from(w), T::try_from(h)) else {
        return Err(GpuError::BadSurface { w, h, at: 0 });
    };
    let pixels = u64::from(w) * u64::from(h);
    if i32::try_from(w).is_err() || i32::try_from(h).is_err() || !isize::try_from(pixels).is_ok_and(|n| n <= isize::MAX / 4) {
        return Err(GpuError::BadSurface { w, h, at: 0 });
    }
    Ok((width, height))
}

/// What the GPU or the surface calls refused, naming the size.
pub enum GpuError {
    NoDictionary,
    NoNumber { value: i32 },
    NoSurface { w: u32, h: u32 },
    NoDevice,
    NoQueue,
    /// A surface pointer or size that cannot back a texture.
    BadSurface { w: u32, h: u32, at: usize },
    WrapRefused { w: u32, h: u32 },
    Empty { w: u32, h: u32 },
    PrivateRefused { w: u32, h: u32 },
    NoCommandBuffer,
    NoEncoder,
    Blit { status: MTLCommandBufferStatus, error: Option<Retained<NSError>> },
}

impl Show for GpuError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::NoDictionary => out.str("CFDictionaryCreateMutable returned NULL"),
            Self::NoNumber { value } => out.str("CFNumberCreate returned NULL for IOSurface property value ").int(*value),
            Self::NoSurface { w, h } => out.str("IOSurfaceCreate(").int(*w).str("x").int(*h).str(" BGRA8) returned NULL"),
            Self::NoDevice => out.str("MTLCreateSystemDefaultDevice returned nil (no Metal device)"),
            Self::NoQueue => out.str("the Metal device gave no command queue"),
            Self::BadSurface { w, h, at } => out.str("an IOSurface ").int(*w).str("x").int(*h).str(" at 0x").hex(*at).str(" cannot back a texture"),
            Self::WrapRefused { w, h } => out.str("newTextureWithDescriptor:iosurface:plane: refused an IOSurface ").int(*w).str("x").int(*h),
            Self::Empty { w, h } => out.str("a ").int(*w).str("x").int(*h).str(" texture is empty"),
            Self::PrivateRefused { w, h } => out.str("newTextureWithDescriptor refused a private ").int(*w).str("x").int(*h).str(" texture"),
            Self::NoCommandBuffer => out.str("the Metal queue gave no command buffer"),
            Self::NoEncoder => out.str("the command buffer gave no blit encoder"),
            Self::Blit { status, error } => {
                out.str("a ring blit ended in Metal status ").int(status.0);
                match error {
                    Some(e) => out.str(": ").put_display(&*e.localizedDescription()),
                    None => out.str(" with no error"),
                }
            }
        };
    }
}

/// A new BGRA8 IOSurface `w` by `h`.
fn create_surface(w: u32, h: u32) -> Result<Surface, GpuError> {
    let (width, height) = bgra_size::<i32>(w, h)?;
    // SAFETY: framework keys and callbacks are static. CFNumber copies a live i32, the
    // dictionary retains each number, and Surface takes the checked IOSurfaceCreate +1.
    unsafe {
        let dict = CFDictionaryCreateMutable(core::ptr::null(), 4, &raw const CF_TYPE_DICTIONARY_KEY_CALLBACKS, &raw const CF_TYPE_DICTIONARY_VALUE_CALLBACKS);
        if dict.is_null() {
            return Err(GpuError::NoDictionary);
        }
        let _dictionary = CreatedCf(dict);
        for (key, v) in [(IO_SURFACE_WIDTH, width), (IO_SURFACE_HEIGHT, height), (IO_SURFACE_BYTES_PER_ELEMENT, 4), (IO_SURFACE_PIXEL_FORMAT, BGRA)] {
            let n = CFNumberCreate(core::ptr::null(), K_CF_NUMBER_SINT32, (&raw const v).cast());
            if n.is_null() {
                return Err(GpuError::NoNumber { value: v });
            }
            let number = CreatedCf(n);
            CFDictionarySetValue(dict, key, number.0);
        }
        Surface::from_owned(IOSurfaceCreate(dict)).ok_or(GpuError::NoSurface { w, h })
    }
}

// ---------------------------------------------------------------- the device

/// The host's own Metal device and its one queue.
pub struct Gpu {
    device: Retained<ProtocolObject<dyn MTLDevice>>,
    queue: Retained<ProtocolObject<dyn MTLCommandQueue>>,
}

/// One copy of a blit: `size` pixels from `src` at `from` to `dst` at `to`.
pub struct Copy<'a> {
    pub src: &'a ProtocolObject<dyn MTLTexture>,
    pub from: (u32, u32),
    pub size: (u32, u32),
    pub dst: &'a ProtocolObject<dyn MTLTexture>,
    pub to: (u32, u32),
}

impl Gpu {
    /// # Errors
    /// No Metal device, or it gives no queue.
    pub fn new() -> Result<Self, GpuError> {
        let device = MTLCreateSystemDefaultDevice().ok_or(GpuError::NoDevice)?;
        let queue = device.newCommandQueue().ok_or(GpuError::NoQueue)?;
        Ok(Self { device, queue })
    }

    fn descriptor(w: usize, h: usize, storage: MTLStorageMode) -> Retained<MTLTextureDescriptor> {
        // SAFETY: a plain 2D descriptor; w and h are checked non-zero by the callers.
        let d = unsafe { MTLTextureDescriptor::texture2DDescriptorWithPixelFormat_width_height_mipmapped(MTLPixelFormat::BGRA8Unorm, w, h, false) };
        d.setUsage(MTLTextureUsage::ShaderRead);
        d.setStorageMode(storage);
        d
    }

    /// A texture on IOSurface `surface` (an IOSurfaceRef, BGRA8, `w` by `h`).
    ///
    /// # Safety
    /// A non-null `surface` must be a live, packed BGRA8 IOSurfaceRef for as long as the
    /// texture is used, including GPU execution (see the module doc).
    pub unsafe fn wrap(&self, surface: *mut c_void, w: u32, h: u32) -> Result<Tex, GpuError> {
        if surface.is_null() || w == 0 || h == 0 {
            return Err(GpuError::BadSurface { w, h, at: surface.addr() });
        }
        let (expected_width, expected_height) = bgra_size::<usize>(w, h)?;
        // SAFETY: the caller keeps this IOSurface live throughout the metadata queries.
        let (width, height, stride, capacity) = unsafe {
            (IOSurfaceGetWidth(surface), IOSurfaceGetHeight(surface), IOSurfaceGetBytesPerRow(surface), IOSurfaceGetAllocSize(surface))
        };
        if width != expected_width || height != expected_height || stride < expected_width * 4 || stride > capacity / expected_height {
            return Err(GpuError::BadSurface { w, h, at: surface.addr() });
        }
        // SAFETY: the caller's live IOSurfaceRef, viewed as objc2's opaque IOSurfaceRef type.
        let s: &IOSurfaceRef = unsafe { &*surface.cast::<IOSurfaceRef>() };
        // IOSurface-backed textures are managed storage on macOS (as cef-rs's own importer makes them).
        self.device
            .newTextureWithDescriptor_iosurface_plane(&Self::descriptor(width, height, MTLStorageMode::Managed), s, 0)
            .ok_or(GpuError::WrapRefused { w, h })
    }

    /// A private texture `w` by `h` (a popup's pixels).
    pub fn private(&self, w: u32, h: u32) -> Result<Tex, GpuError> {
        let (width, height) = bgra_size(w, h)?;
        self.device.newTextureWithDescriptor(&Self::descriptor(width, height, MTLStorageMode::Private)).ok_or(GpuError::PrivateRefused { w, h })
    }

    /// Run `copies` in one command buffer and wait for it: well under a millisecond, and required, since a CEF surface
    /// among the sources is only valid during the paint callback.
    pub fn blit(&self, copies: &[Copy<'_>]) -> Result<(), GpuError> {
        let cb = self.queue.commandBuffer().ok_or(GpuError::NoCommandBuffer)?;
        let enc = cb.blitCommandEncoder().ok_or(GpuError::NoEncoder)?;
        for c in copies {
            let (sw, sh) = (c.src.width() as u32, c.src.height() as u32);
            let (dw, dh) = (c.dst.width() as u32, c.dst.height() as u32);
            // Clamp to both textures: a popup partly outside the view, a surface a pixel short of the ring.
            let w = c.size.0.min(sw.saturating_sub(c.from.0)).min(dw.saturating_sub(c.to.0));
            let h = c.size.1.min(sh.saturating_sub(c.from.1)).min(dh.saturating_sub(c.to.1));
            if w == 0 || h == 0 {
                continue;
            }
            // SAFETY: both textures live through the wait below; the region is inside both (clamped above).
            unsafe {
                enc.copyFromTexture_sourceSlice_sourceLevel_sourceOrigin_sourceSize_toTexture_destinationSlice_destinationLevel_destinationOrigin(
                    c.src,
                    0,
                    0,
                    MTLOrigin { x: c.from.0 as usize, y: c.from.1 as usize, z: 0 },
                    MTLSize { width: w as usize, height: h as usize, depth: 1 },
                    c.dst,
                    0,
                    0,
                    MTLOrigin { x: c.to.0 as usize, y: c.to.1 as usize, z: 0 },
                );
            }
        }
        enc.endEncoding();
        cb.commit();
        // Waits for: the GPU to finish this blit (the paint callback's surface must not be read after it returns).
        cb.waitUntilCompleted();
        let status = cb.status();
        if status != MTLCommandBufferStatus::Completed {
            return Err(GpuError::Blit { status, error: cb.error() });
        }
        Ok(())
    }
}

/// An IOSurface's size in pixels, or zeroes for a null or unrepresentable surface.
///
/// # Safety
/// A non-null `surface` must be a live IOSurfaceRef.
pub unsafe fn surface_size(surface: *mut c_void) -> (u32, u32) {
    if surface.is_null() {
        return (0, 0);
    }
    // SAFETY: the caller keeps this non-null IOSurface live for both queries.
    let (w, h) = unsafe { (IOSurfaceGetWidth(surface), IOSurfaceGetHeight(surface)) };
    let (Ok(w), Ok(h)) = (u32::try_from(w), u32::try_from(h)) else { return (0, 0) };
    (w, h)
}

// ---------------------------------------------------------------- one view's frames

pub struct Slot {
    pub surface: Surface,
    pub tex: Tex,
}

/// A view's ring: three slots of one size, one generation, and which of them the host may write.
pub struct Ring {
    pub w: u32,
    pub h: u32,
    pub slots: [Slot; SLOTS],
    pub state: Slots,
}

const _: () = assert!(SLOTS == 3, "Ring::new makes three slots");

impl Ring {
    /// A new ring `w` by `h`: no allocation of ours, the slots inline.
    ///
    /// # Errors
    /// A surface or texture that cannot be made, naming the size.
    pub fn new(gpu: &Gpu, generation: u32, w: u32, h: u32) -> Result<Self, GpuError> {
        let slot = || -> Result<Slot, GpuError> {
            let surface = create_surface(w, h)?;
            // SAFETY: our own surface, held by the Slot beside the texture (the texture retains it too).
            let tex = unsafe { gpu.wrap(surface.as_ptr(), w, h)? };
            Ok(Slot { surface, tex })
        };
        let slots = [slot()?, slot()?, slot()?];
        Ok(Self { w, h, slots, state: Slots::new(generation) })
    }
}

/// A select box's popup: where it is (view pixels) and its newest pixels.
#[derive(Default)]
pub struct Popup {
    pub shown: bool,
    /// x, y, w, h in view pixels.
    pub rect: (i32, i32, u32, u32),
    pub tex: Option<Tex>,
}

/// One view's frame state.
#[derive(Default)]
pub struct Frames {
    pub ring: Option<Ring>,
    /// The generation the next ring takes.
    pub next_generation: u32,
    pub popup: Popup,
    pub seq: u64,
    /// A refused paint was already reported (once per view, not per frame).
    pub reported: bool,
}

impl Frames {
    /// The popup's copy onto a `w` by `h` destination, when shown and painted.
    pub fn popup_copy<'a>(&'a self, dst: &'a ProtocolObject<dyn MTLTexture>) -> Option<Copy<'a>> {
        let p = &self.popup;
        let tex = p.tex.as_deref()?;
        if !p.shown {
            return None;
        }
        let (x, y, w, h) = p.rect;
        // A popup starting left of or above the view: skip its part outside.
        let (fx, tx) = if x < 0 { (x.unsigned_abs(), 0) } else { (0, x as u32) };
        let (fy, ty) = if y < 0 { (y.unsigned_abs(), 0) } else { (0, y as u32) };
        Some(Copy { src: tex, from: (fx, fy), size: (w.saturating_sub(fx), h.saturating_sub(fy)), dst, to: (tx, ty) })
    }
}
