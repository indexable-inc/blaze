//! IOSurfaces across processes: a surface becomes a send right (`IOSurfaceCreateMachPort`) that rides a [`crate::Msg`],
//! and the receiver turns the right back into the same surface (`IOSurfaceLookupFromMachPort`), memory shared, no copy.
//! The surface stays alive while either side holds it; the host makes each ring's surfaces once and the app holds them
//! until the next ring.
//!
//! Driver over IOSurface and CoreFoundation.
use core::ffi::c_void;
use core::ptr::NonNull;

use blaze_own::LinearGuard;

use crate::SendRight;

/// Maximum area of a shared or offscreen frame (8K DCI, 135 MiB in BGRA8).
pub const MAX_FRAME_PIXELS: usize = 8192 * 4320;

// SAFETY: IOSurfaceRef.h uses opaque references, size_t geometry and 32-bit
// mach_port_t, OSType and IOSurfaceID values.
#[link(name = "IOSurface", kind = "framework")]
unsafe extern "C" {
    fn IOSurfaceCreateMachPort(surface: *mut c_void) -> u32;
    fn IOSurfaceLookupFromMachPort(port: u32) -> *mut c_void;
    fn IOSurfaceGetWidth(surface: *mut c_void) -> usize;
    fn IOSurfaceGetHeight(surface: *mut c_void) -> usize;
    fn IOSurfaceGetID(surface: *mut c_void) -> u32;
    fn IOSurfaceGetPixelFormat(surface: *mut c_void) -> u32;
    fn IOSurfaceGetPlaneCount(surface: *mut c_void) -> usize;
    fn IOSurfaceGetElementWidth(surface: *mut c_void) -> usize;
    fn IOSurfaceGetElementHeight(surface: *mut c_void) -> usize;
    fn IOSurfaceGetBytesPerElement(surface: *mut c_void) -> usize;
    fn IOSurfaceGetBytesPerRow(surface: *mut c_void) -> usize;
    fn IOSurfaceGetAllocSize(surface: *mut c_void) -> usize;
}

// SAFETY: CFTypeRef is an opaque const pointer. CFRetain returns the same reference.
#[link(name = "CoreFoundation", kind = "framework")]
unsafe extern "C" {
    fn CFRetain(cf: *const c_void) -> *const c_void;
    fn CFRelease(cf: *const c_void);
}

/// An IOSurfaceRef this process holds one reference to (released on drop).
pub struct Surface {
    raw: NonNull<c_void>,
    size: (u32, u32),
}

impl Surface {
    /// Hold a reference of our own. Returns None for null or oversized surfaces.
    ///
    /// # Safety
    /// SAFETY: if non-null, `raw` must remain a live IOSurfaceRef through the retain.
    #[must_use]
    pub unsafe fn retain(raw: *mut c_void) -> Option<Self> {
        let raw = NonNull::new(raw)?;
        // SAFETY: the caller keeps this IOSurfaceRef live until we acquire our own reference.
        unsafe { CFRetain(raw.as_ptr()) };
        // SAFETY: from_owned consumes the reference we just acquired.
        unsafe { Self::from_owned(raw.as_ptr()) }
    }

    /// Consume a Create or Copy result, releasing it if the frame exceeds the pixel budget.
    ///
    /// # Safety
    /// SAFETY: if non-null, `raw` is a live IOSurfaceRef whose +1 reference the caller gives up.
    #[must_use]
    pub unsafe fn from_owned(raw: *mut c_void) -> Option<Self> {
        let owned = LinearGuard::new(NonNull::new(raw)?, |surface| {
            // SAFETY: the caller transferred a +1 reference, released here on rejection.
            unsafe { CFRelease(surface.as_ptr()) };
        });
        // SAFETY: the retained surface has immutable dimensions throughout its lifetime.
        let (w, h) = unsafe { (IOSurfaceGetWidth(raw), IOSurfaceGetHeight(raw)) };
        if w.checked_mul(h)? > MAX_FRAME_PIXELS {
            return None;
        }
        match (u32::try_from(w), u32::try_from(h)) {
            (Ok(w), Ok(h)) => Some(Self { raw: LinearGuard::dismiss(owned), size: (w, h) }),
            (Err(_), _) | (Ok(_), Err(_)) => None,
        }
    }

    /// The surface as a send right to put in a message.
    pub fn to_port(&self) -> Result<SendRight, crate::Error> {
        // SAFETY: a live IOSurfaceRef; the returned port is a send right we own.
        let p = unsafe { IOSurfaceCreateMachPort(self.as_ptr()) };
        if p == crate::MACH_PORT_NULL || p == u32::MAX {
            return Err(crate::Error::SurfacePort);
        }
        // SAFETY: a send right IOSurfaceCreateMachPort gave us.
        Ok(unsafe { SendRight::from_raw(p) })
    }

    /// Look up a retained surface without consuming the caller's send right.
    pub fn from_port(port: &SendRight) -> Result<Self, crate::Error> {
        // SAFETY: the borrowed right stays live through lookup, which returns a retained reference or NULL.
        let s = unsafe { IOSurfaceLookupFromMachPort(port.raw()) };
        // SAFETY: the lookup transfers a +1 reference or returns null.
        unsafe { Self::from_owned(s) }.ok_or(crate::Error::SurfaceLookup { port: port.raw() })
    }

    /// Its size in pixels.
    #[must_use]
    pub fn size(&self) -> (u32, u32) {
        self.size
    }

    /// Identity across independent port lookups, for a nonempty packed BGRA8
    /// surface. Metal still decides whether the backing can be imported.
    #[must_use]
    pub fn packed_bgra_id(&self) -> Option<u32> {
        let (w, h) = self.size;
        if w == 0 || h == 0 {
            return None;
        }
        let (Ok(width), Ok(height)) = (usize::try_from(w), usize::try_from(h)) else {
            return None;
        };
        let row = width.checked_mul(4)?;
        let raw = self.as_ptr();
        // SAFETY: self owns a live IOSurfaceRef. These queries read immutable
        // metadata only, without mapping or borrowing shared pixels.
        let (id, stride, capacity) = unsafe {
            if IOSurfaceGetPixelFormat(raw) != u32::from_be_bytes(*b"BGRA")
                || IOSurfaceGetPlaneCount(raw) != 0
                || IOSurfaceGetElementWidth(raw) != 1
                || IOSurfaceGetElementHeight(raw) != 1
                || IOSurfaceGetBytesPerElement(raw) != 4
            {
                return None;
            }
            (IOSurfaceGetID(raw), IOSurfaceGetBytesPerRow(raw), IOSurfaceGetAllocSize(raw))
        };
        let span = stride.checked_mul(height)?;
        // Bound padded backing too, allowing up to twice the full packed frame.
        if id == 0 || stride < row || stride % 4 != 0 || span > capacity || capacity > MAX_FRAME_PIXELS * 8 {
            return None;
        }
        Some(id)
    }

    /// The IOSurfaceRef, for Metal's `newTextureWithDescriptor:iosurface:plane:`; valid while this lives.
    #[must_use]
    pub fn as_ptr(&self) -> *mut c_void {
        self.raw.as_ptr()
    }
}

impl Drop for Surface {
    fn drop(&mut self) {
        // SAFETY: each constructor acquires or adopts exactly one reference, consumed here.
        unsafe { CFRelease(self.as_ptr()) };
    }
}
