//! The embedded browser's views (packages/harness/harness-browser, "App ⇄ host: Mach"): per view, the ring of IOSurfaces
//! the host paints into, each wrapped once in an `MTLTexture` with no copy, and which slot a Surface keyed
//! [`key`]`(view)` samples now.
//!
//! The latch. The host sends `Frame { generation, slot }` for its newest picture and never writes into the slot the app
//! latched nor any slot awaiting a latch. Media keeps showing the slot it latched until every window frame that sampled it has
//! finished on the GPU (its `sampled` serial at or below `done`); only then does it adopt the newest frame and report the
//! latch (the sink the app sets, which sends `AppUp::Latched`), so the host can never write into a slot a pass in flight
//! still reads. A ring or frame of an older generation than the view's newest ring is dropped: its surfaces are gone.
//!
//! Threading: the main thread only, like the rest of Media (the app's Mach source drains on the main queue).
use core::cell::Cell;
use std::collections::BTreeMap;
use std::time::Instant;

use harness_mach::iosurface::Surface;
use objc2::encode::{Encoding, RefEncode};
use objc2::msg_send;
use objc2::rc::Retained;
use objc2::runtime::ProtocolObject;
use objc2_metal::{MTLPixelFormat, MTLStorageMode, MTLTexture, MTLTextureUsage};

use super::{BrowserSpec, FORGET_SECS};
use crate::gpu::{Dev, Tex};

/// The bit a browser view's Surface key carries over its view id: no flecs entity id sets it (genui's players use
/// 0x4000_0000_0000_0000), so a view's key never names an element.
pub const BROWSER_BIT: u64 = 0x2000_0000_0000_0000;

/// The Surface key that draws `view`'s frames.
#[must_use]
pub const fn key(view: u64) -> u64 {
    BROWSER_BIT | (view & !BROWSER_BIT)
}

/// The view a Surface key names, when it is a browser view's.
#[must_use]
pub const fn view_of(key: u64) -> Option<u64> {
    if key & BROWSER_BIT != 0 { Some(key & !BROWSER_BIT) } else { None }
}

/// What the app hears when a view's shown slot changes: `(view, generation, slot)`, to send as `AppUp::Latched`.
pub type LatchSink = Box<dyn FnMut(u64, u32, u8)>; // alloc: one per browser connection

/// An IOSurfaceRef as Metal's `newTextureWithDescriptor:iosurface:plane:` declares it (`^{__IOSurface=}`), so objc2's
/// encoding check passes without the objc2-io-surface crate.
#[repr(C)]
struct IOSurfaceOpaque {
    _p: [u8; 0],
}

// SAFETY: IOSurfaceRef is `struct __IOSurface *`, an opaque CF type; this is that struct's encoding.
unsafe impl RefEncode for IOSurfaceOpaque {
    const ENCODING_REF: Encoding = Encoding::Pointer(&Encoding::Struct("__IOSurface", &[]));
}

/// One ring slot: the texture over the host's surface, and the window frame that last drew it.
struct Slot {
    id: u32,
    tex: Tex,
    sampled: Cell<u64>,
    /// Holds the surface while the texture reads it (the texture retains it too; this is the app's own reference).
    _surface: Surface,
}

struct View {
    generation: u32,
    slots: Vec<Slot>,
    /// The slot Surfaces sample now (latched), if any frame has been adopted this generation.
    shown: Option<u8>,
    /// The host's newest slot not yet adopted.
    pending: Option<u8>,
    /// The newest seq adopted or pending, so a late frame never goes back in time.
    seq: Option<u64>,
    /// Last frame a Spec named it.
    seen: Instant,
}

pub(crate) struct Browsers {
    dev: Dev,
    views: BTreeMap<u64, View>,
    latch: Option<LatchSink>,
}

impl Browsers {
    pub(crate) fn new(dev: &Dev) -> Self {
        Self { dev: dev.clone(), views: BTreeMap::new(), latch: None }
    }

    pub(crate) fn set_latch(&mut self, sink: LatchSink) {
        self.latch = Some(sink);
    }

    pub(crate) fn reset(&mut self) {
        // As on ring replacement, command buffers retain textures sampled by passes in flight.
        self.views.clear();
        self.latch = None;
    }

    /// `view`'s frames now go to `surfaces` (slot order), `w` by `h` pixels, generation `generation`: wrap each once.
    /// Replaying a ring must not reset the GPU serials that protect its slots.
    pub(crate) fn ring(&mut self, view: u64, generation: u32, w: u32, h: u32, surfaces: Vec<Surface>) -> Result<(), String> {
        // Host generations use wrapping_add. Compare within the forward half of the sequence space.
        if self.views.get(&view).is_some_and(|v| !(1..=u32::MAX / 2).contains(&generation.wrapping_sub(v.generation))) {
            return Ok(());
        }
        if surfaces.is_empty() || surfaces.len() > usize::from(u8::MAX) {
            return Err(format!("browser view {view}: ring generation {generation} carried {} surfaces", surfaces.len()));
        }
        let mut slots: Vec<Slot> = Vec::with_capacity(surfaces.len()); // alloc: one ring's slots, kept until its next generation
        for (i, s) in surfaces.into_iter().enumerate() {
            if s.size() != (w, h) {
                let (sw, sh) = s.size();
                return Err(format!(
                    "browser view {view}: ring generation {generation} slot {i} is {sw}x{sh} pixels, the ring says {w}x{h}"
                ));
            }
            let slot = wrap(&self.dev, s)
                .ok_or_else(|| format!("browser view {view}: cannot map ring slot {i} as a {w}x{h} BGRA8 texture"))?;
            // Different Mach ports can refer to the same storage. Independent latch states
            // for one allocation would allow blits into a texture still sampled by the GPU.
            if slots.iter().any(|other| other.id == slot.id)
                || self.views.values().any(|old| old.slots.iter().any(|other| other.id == slot.id))
            {
                return Err(format!("browser view {view}: ring generation {generation} slot {i} reuses a live IOSurface"));
            }
            slots.push(slot);
        }
        // The previous generation's textures may still be bound by a pass in flight: its command buffer retains them.
        self.views.insert(view, View { generation, slots, shown: None, pending: None, seq: None, seen: Instant::now() });
        Ok(())
    }

    /// Slot `slot` of generation `generation` holds `view`'s newest picture. Dropped when stale (another generation,
    /// an older seq) or out of the ring.
    pub(crate) fn frame(&mut self, view: u64, generation: u32, slot: u8, seq: u64) -> Result<(), String> {
        let Some(v) = self.views.get_mut(&view) else { return Ok(()) };
        if generation != v.generation || v.seq.is_some_and(|last| seq <= last) {
            return Ok(());
        }
        if usize::from(slot) >= v.slots.len() {
            return Err(format!(
                "browser view {view}: frame {seq} names slot {slot} of generation {generation}, whose ring has {}",
                v.slots.len()
            ));
        }
        v.seq = Some(seq);
        v.pending = Some(slot);
        Ok(())
    }

    /// The host closed `view`: its ring goes.
    pub(crate) fn forget(&mut self, view: u64) {
        self.views.remove(&view);
    }

    /// Adopt each named view's pending frame once its shown slot is free on the GPU, reporting each latch; forget views no
    /// Spec named for [`FORGET_SECS`].
    pub(crate) fn prepare(&mut self, specs: &[&BrowserSpec], now: Instant, done: u64) {
        for s in specs {
            if let Some(v) = self.views.get_mut(&s.view) {
                v.seen = now;
            }
        }
        for (&view, v) in &mut self.views {
            let Some(slot) = v.pending else { continue };
            let free = v.shown.map_or(true, |s| v.slots.get(usize::from(s)).is_some_and(|slot| slot.sampled.get() <= done));
            if !free {
                continue;
            }
            v.shown = Some(slot);
            v.pending = None;
            if let Some(sink) = self.latch.as_mut() {
                sink(view, v.generation, slot);
            }
        }
        self.views.retain(|_, v| now.duration_since(v.seen).as_secs_f64() < FORGET_SECS);
    }

    /// The slot `key`'s view shows now, marked drawn by window frame `serial`.
    pub(crate) fn front(&self, key: u64, serial: u64) -> Option<&Tex> {
        let v = self.views.get(&view_of(key)?)?;
        let s = v.slots.get(usize::from(v.shown?))?;
        s.sampled.set(serial);
        Some(&s.tex)
    }

    /// A frame waits for its slot to come free: draw again next frame.
    pub(crate) fn moving(&self) -> bool {
        self.views.values().any(|v| v.pending.is_some())
    }

    /// Whether `view` has a picture to show.
    pub(crate) fn showing(&self, view: u64) -> bool {
        self.views.get(&view).is_some_and(|v| v.shown.is_some())
    }
}

/// A BGRA8 texture over `s` (sampled as a non-sRGB format so the values stay sRGB-encoded, as video frames and every other
/// colour the UI draws are).
fn wrap(dev: &Dev, s: Surface) -> Option<Slot> {
    let id = s.packed_bgra_id()?;
    let (w, h) = s.size();
    let surf = s.as_ptr().cast::<IOSurfaceOpaque>();
    let d = crate::gpu::texture_2d(MTLPixelFormat::BGRA8Unorm, usize::try_from(w).ok()?, usize::try_from(h).ok()?);
    d.setUsage(MTLTextureUsage::ShaderRead);
    d.setStorageMode(MTLStorageMode::Shared);
    let dev: &ProtocolObject<dyn objc2_metal::MTLDevice> = dev;
    // SAFETY: plane zero covers the checked packed BGRA8 image. The slot holds the surface,
    // Metal retains it, and the new-family selector returns +1 (or nil) to Retained.
    let t: Option<Retained<ProtocolObject<dyn MTLTexture>>> =
        unsafe { msg_send![dev, newTextureWithDescriptor: &*d, iosurface: surf, plane: 0usize] };
    Some(Slot { id, tex: t?, sampled: Cell::new(0), _surface: s })
}
