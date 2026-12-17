//! Frames for the app: per watched view a ring of three IOSurfaces of the host's own (BGRA8), filled by Metal blits
//! from the IOSurface CEF hands `OnAcceleratedPaint`, plus a select box's popup kept in a texture of its own and blitted
//! over the view at its rect, so the app sees one picture.
//!
//! Which slot the host may write is the sans-IO core in slots.rs: never one the app latched or may still adopt. This
//! file is its Metal driver: it holds no decision of its own but the blit clamp.
//!
//! Lifetimes (the unsafe assumptions):
//! - CEF's IOSurface (`AcceleratedPaintInfo::shared_texture_io_surface`) belongs to CEF's pool and is valid only during
//!   the callback. The borrowed surface's temporary retain and texture are dropped before return, and every blit reading it has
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

// SAFETY: the IOSurface C ABI uses CFStringRef keys, CFDictionaryRef input and an opaque Create result.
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

/// Metal's maximum 2D texture dimension in pixels on macOS.
pub const MAX_TEXTURE_DIM: u32 = 16_384;

/// Both dimensions must fit Metal's texture limits and SInt32 properties, and the packed texture must fit in memory.
fn bgra_size<T: TryFrom<u32>>(w: u32, h: u32) -> Result<(T, T), GpuError> {
    if w == 0 || h == 0 {
        return Err(GpuError::Empty { w, h });
    }
    if w > MAX_TEXTURE_DIM || h > MAX_TEXTURE_DIM {
        return Err(GpuError::BadSurface { w, h, at: 0 });
    }
    let (Ok(width), Ok(height)) = (T::try_from(w), T::try_from(h)) else {
        return Err(GpuError::BadSurface { w, h, at: 0 });
    };
    let Some(pixels) = u64::from(w).checked_mul(u64::from(h)) else {
        return Err(GpuError::BadSurface { w, h, at: 0 });
    };
    if usize::try_from(pixels).map_or(true, |n| n > harness_mach::iosurface::MAX_FRAME_PIXELS)
        || i32::try_from(w).is_err() || i32::try_from(h).is_err() || !isize::try_from(pixels).is_ok_and(|n| n <= isize::MAX / 4)
    {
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

    /// Import only packed BGRA8 surfaces. CEF's texture must stay within the paint callback.
    pub fn wrap(&self, surface: &Surface) -> Result<Tex, GpuError> {
        let (w, h) = surface.size();
        let (width, height) = bgra_size(w, h)?;
        if surface.packed_bgra_id().is_none() {
            return Err(GpuError::BadSurface { w, h, at: surface.as_ptr().addr() });
        }
        // SAFETY: Surface owns a non-null IOSurfaceRef through this call. Metal retains the backing surface.
        let s: &IOSurfaceRef = unsafe { &*surface.as_ptr().cast::<IOSurfaceRef>() };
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
            let idx = |n: u32| usize::try_from(n).unwrap_or(usize::MAX);
            // Clamp to both textures: a popup partly outside the view, a surface a pixel short of the ring.
            let from = MTLOrigin { x: idx(c.from.0), y: idx(c.from.1), z: 0 };
            let to = MTLOrigin { x: idx(c.to.0), y: idx(c.to.1), z: 0 };
            let w = idx(c.size.0).min(c.src.width().saturating_sub(from.x)).min(c.dst.width().saturating_sub(to.x));
            let h = idx(c.size.1).min(c.src.height().saturating_sub(from.y)).min(c.dst.height().saturating_sub(to.y));
            if w == 0 || h == 0 {
                continue;
            }
            // SAFETY: clamped level-zero regions of live 2D BGRA textures. The UI thread serializes
            // blits, Slots excludes the newest and in-flight frames as targets, and we wait before return.
            unsafe {
                enc.copyFromTexture_sourceSlice_sourceLevel_sourceOrigin_sourceSize_toTexture_destinationSlice_destinationLevel_destinationOrigin(
                    c.src,
                    0,
                    0,
                    from,
                    MTLSize { width: w, height: h, depth: 1 },
                    c.dst,
                    0,
                    0,
                    to,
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

impl Ring {
    /// A new ring `w` by `h`: no allocation of ours, the slots inline.
    ///
    /// # Errors
    /// A surface or texture that cannot be made, naming the size.
    pub fn new(gpu: &Gpu, generation: u32, w: u32, h: u32) -> Result<Self, GpuError> {
        let slot = || -> Result<Slot, GpuError> {
            let surface = create_surface(w, h)?;
            if surface.size() != (w, h) {
                return Err(GpuError::BadSurface { w, h, at: surface.as_ptr().addr() });
            }
            let tex = gpu.wrap(&surface)?;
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
        let (fx, tx) = if x < 0 { (x.unsigned_abs(), 0) } else { (0, x.unsigned_abs()) };
        let (fy, ty) = if y < 0 { (y.unsigned_abs(), 0) } else { (0, y.unsigned_abs()) };
        Some(Copy { src: tex, from: (fx, fy), size: (w.saturating_sub(fx), h.saturating_sub(fy)), dst, to: (tx, ty) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bgra_size_bounds_dimensions_and_area() {
        assert!(matches!(bgra_size::<usize>(0, 10), Err(GpuError::Empty { w: 0, h: 10 })));
        assert!(matches!(bgra_size::<usize>(10, 0), Err(GpuError::Empty { w: 10, h: 0 })));
        // Exceeds Metal 2D texture dimension cap even when pixel area is small.
        assert!(matches!(bgra_size::<usize>(MAX_TEXTURE_DIM + 1, 1), Err(GpuError::BadSurface { .. })));
        assert!(matches!(bgra_size::<usize>(1_000_000, 1), Err(GpuError::BadSurface { .. })));
        assert!(matches!(bgra_size::<usize>(1, MAX_TEXTURE_DIM + 1), Err(GpuError::BadSurface { .. })));
        // Exceeds MAX_FRAME_PIXELS (8192 * 4320) or overflows u32*u32.
        assert!(matches!(bgra_size::<usize>(8193, 4320), Err(GpuError::BadSurface { .. })));
        assert!(matches!(bgra_size::<usize>(u32::MAX, u32::MAX), Err(GpuError::BadSurface { .. })));
        // Valid boundaries.
        assert!(matches!(bgra_size::<usize>(8192, 4320), Ok((8192, 4320))));
        assert!(matches!(bgra_size::<i32>(MAX_TEXTURE_DIM, 1), Ok((16_384, 1))));
    }
}
