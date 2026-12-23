//! Metal renderer using `blaze-ui`'s Rust-authored MSL 2.4 shaders (`ui_sdf_*` and
//! `ui_glyph_*`), fragment-shader rounded-rect clip table, 5-layer pass order (cards, glyphs,
//! over-rects, popup overlays, popup glyphs), and offscreen PNG screenshot capture.

use core::ptr::null_mut;
use blaze_objc::{Bool, Id, NO, Owned, YES, cls, msg0, msg1, msg2, msg3, msg4, ns_string_from_str, pool, sel, utf8};
use blaze_ui::shaders::{ClipRectGpu, GlyphInst, RectInst, ViewportUniform};
use crate::font::{ATLAS, Slot};
use crate::image_atlas::{IMAGE_ATLAS_SIZE, ImageSlot};
use crate::svg_icons::{ICON_ATLAS_SIZE, IconSlot};

// Metal's NS_ENUMs and NS_OPTIONS use NSUInteger.
pub const PIXEL_FORMAT: usize = 80; // BGRA8Unorm
const ALPHA: usize = 1; // A8Unorm
const RGBA: usize = 70; // RGBA8Unorm
const SHARED: usize = 0;
const RENDER_TARGET: usize = 4;
const TRIANGLE: usize = 3;

#[repr(C)]
struct MTLOrigin { x: usize, y: usize, z: usize }
#[repr(C)]
struct MTLSize { width: usize, height: usize, depth: usize }
#[repr(C)]
struct MTLRegion { origin: MTLOrigin, size: MTLSize }
#[repr(C)]
struct MTLClearColor { red: f64, green: f64, blue: f64, alpha: f64 }

#[link(name = "Metal", kind = "framework")]
unsafe extern "C" {}

// One 8K UHD BGRA frame fits. PNG encoding also holds scanlines and DEFLATE data.
const MAX_FRAME_BYTES: usize = 128 * 1024 * 1024;

/// Layers submitted to [`Renderer::draw`] / [`Renderer::render_png`].
pub struct FrameDraw<'a> {
    pub vp: ViewportUniform,
    pub clear: [f32; 3],
    pub clips: &'a [ClipRectGpu],
    pub rects: &'a [RectInst],
    pub icons: &'a [GlyphInst],
    pub images: &'a [GlyphInst],
    pub glyphs: &'a [GlyphInst],
    pub over_rects: &'a [RectInst],
    pub overlay_rects: &'a [RectInst],
    pub overlay_icons: &'a [GlyphInst],
    pub overlay_images: &'a [GlyphInst],
    pub overlay_glyphs: &'a [GlyphInst],
}

pub struct Renderer {
    dev: Owned,
    resources: Option<Resources>,
}

struct Resources {
    queue: Owned,
    sdf: Owned,
    glyph: Owned,
    sprite: Owned,
    atlas: Owned,
    icon_atlas: Owned,
    image_atlas: Owned,
    sampler: Owned,
    linear_sampler: Owned,
}

// The descriptor owns its attachment array and its subscript zero.
unsafe fn attachment(desc: &Owned) -> Id {
    // SAFETY: both Metal descriptors below have colorAttachments with this ABI.
    unsafe {
        let colors: Id = msg0(desc.as_ptr(), sel(c"colorAttachments"));
        msg1(colors, sel(c"objectAtIndexedSubscript:"), 0usize)
    }
}

unsafe fn diagnostic(error: Id) -> String {
    // SAFETY: Metal returns a borrowed NSError or nil. Copy the description
    // before draining the pool that keeps its UTF-8 bytes alive.
    unsafe {
        let description: Id = msg0(error, sel(c"description"));
        String::from(utf8(description).unwrap_or("no Metal diagnostic"))
    }
}

fn pipeline(dev: &Owned, src: &str, vs: &str, fs: &str) -> Result<Owned, String> {
    let mut error: Id = null_mut();
    // SAFETY: dev implements MTLDevice, new methods return +1 objects, and
    // the enclosing resource pool keeps NSString and NSError objects alive.
    unsafe {
        let source = ns_string_from_str(src);
        if source.is_null() {
            return Err(String::from("Metal shader source allocation failed"));
        }
        let lib = Owned::from_raw(msg3(
            dev.as_ptr(), sel(c"newLibraryWithSource:options:error:"), source,
            null_mut::<core::ffi::c_void>(), &raw mut error,
        )).ok_or_else(|| format!("MSL for {vs}/{fs} does not compile: {}", diagnostic(error)))?;
        let function = |name: &str| {
            let n = ns_string_from_str(name);
            if n.is_null() {
                return Err(String::from("Metal shader name allocation failed"));
            }
            Owned::from_raw(msg1(lib.as_ptr(), sel(c"newFunctionWithName:"), n))
                .ok_or_else(|| format!("missing MSL shader function `{name}`"))
        };
        let vertex = function(vs)?;
        let fragment = function(fs)?;
        let desc = Owned::from_raw(msg0(cls(c"MTLRenderPipelineDescriptor"), sel(c"new")))
            .ok_or("Metal pipeline descriptor")?;
        let _: () = msg1(desc.as_ptr(), sel(c"setVertexFunction:"), vertex.as_ptr());
        let _: () = msg1(desc.as_ptr(), sel(c"setFragmentFunction:"), fragment.as_ptr());
        let att = attachment(&desc);
        let _: () = msg1(att, sel(c"setPixelFormat:"), PIXEL_FORMAT);
        // Straight RGB with coverage in alpha. Blend factors are SourceAlpha,
        // One and OneMinusSourceAlpha, respectively.
        let _: () = msg1(att, sel(c"setBlendingEnabled:"), YES);
        let _: () = msg1(att, sel(c"setSourceRGBBlendFactor:"), 4usize);
        let _: () = msg1(att, sel(c"setSourceAlphaBlendFactor:"), 1usize);
        let _: () = msg1(att, sel(c"setDestinationRGBBlendFactor:"), 5usize);
        let _: () = msg1(att, sel(c"setDestinationAlphaBlendFactor:"), 5usize);
        error = null_mut();
        Owned::from_raw(msg2(
            dev.as_ptr(), sel(c"newRenderPipelineStateWithDescriptor:error:"),
            desc.as_ptr(), &raw mut error,
        )).ok_or_else(|| format!("Metal pipeline {vs}/{fs} failed: {}", diagnostic(error)))
    }
}

fn texture(dev: &Owned, format: usize, width: usize, height: usize, target: bool) -> Option<Owned> {
    // SAFETY: valid 2D Metal dimensions, autoreleased descriptor used in the
    // caller's pool, and a +1 texture returned by the device.
    unsafe {
        let desc: Id = msg4(
            cls(c"MTLTextureDescriptor"),
            sel(c"texture2DDescriptorWithPixelFormat:width:height:mipmapped:"),
            format, width, height, NO,
        );
        if desc.is_null() {
            return None;
        }
        if target {
            let _: () = msg1(desc, sel(c"setUsage:"), RENDER_TARGET);
            let _: () = msg1(desc, sel(c"setResourceOptions:"), SHARED);
        }
        Owned::from_raw(msg1(dev.as_ptr(), sel(c"newTextureWithDescriptor:"), desc))
    }
}

fn sampler_state(dev: &Owned, filter: usize) -> Option<Owned> {
    // SAFETY: both new methods return +1 objects. The filter is nearest (0) or linear (1).
    unsafe {
        let desc = Owned::from_raw(msg0(cls(c"MTLSamplerDescriptor"), sel(c"new")))?;
        let _: () = msg1(desc.as_ptr(), sel(c"setMinFilter:"), filter);
        let _: () = msg1(desc.as_ptr(), sel(c"setMagFilter:"), filter);
        Owned::from_raw(msg1(dev.as_ptr(), sel(c"newSamplerStateWithDescriptor:"), desc.as_ptr()))
    }
}

impl Resources {
    fn new(dev: &Owned) -> Result<Self, String> {
        let mut sdf_src = String::new();
        let mut glyph_src = String::new();
        let mut sprite_src = String::new();
        blaze_ui::shaders::emit_ui_sdf_msl(&mut sdf_src)
            .map_err(|e| format!("emit ui_sdf MSL: {e:?}"))?;
        blaze_ui::shaders::emit_ui_glyph_msl(&mut glyph_src)
            .map_err(|e| format!("emit ui_glyph MSL: {e:?}"))?;
        blaze_ui::shaders::emit_ui_sprite_msl(&mut sprite_src)
            .map_err(|e| format!("emit ui_sprite MSL: {e:?}"))?;
        let sdf = pipeline(dev, &sdf_src, "ui_sdf_vs", "ui_sdf_fs")?;
        let glyph = pipeline(dev, &glyph_src, "ui_glyph_vs", "ui_glyph_fs")?;
        let sprite = pipeline(dev, &sprite_src, "ui_glyph_vs", "ui_glyph_fs")?;
        // SAFETY: newCommandQueue returns a +1 queue on success.
        let queue = unsafe { Owned::from_raw(msg0(dev.as_ptr(), sel(c"newCommandQueue"))) }
            .ok_or("Metal command queue")?;
        let atlas = texture(dev, ALPHA, ATLAS, ATLAS, false).ok_or("Metal glyph atlas texture")?;
        let icon_atlas = texture(dev, RGBA, ICON_ATLAS_SIZE, ICON_ATLAS_SIZE, false)
            .ok_or("Metal icon atlas texture")?;
        let image_atlas = texture(dev, RGBA, IMAGE_ATLAS_SIZE, IMAGE_ATLAS_SIZE, false)
            .ok_or("Metal image atlas texture")?;
        let sampler = sampler_state(dev, 0).ok_or("Metal sampler")?;
        let linear_sampler = sampler_state(dev, 1).ok_or("Metal linear sampler")?;
        Ok(Self {
            queue,
            sdf,
            glyph,
            sprite,
            atlas,
            icon_atlas,
            image_atlas,
            sampler,
            linear_sampler,
        })
    }
}

impl Renderer {
    /// # Safety
    /// `dev` must implement MTLDevice.
    pub unsafe fn new(dev: Owned) -> Renderer {
        // Keep the device usable even when Metal cannot initialize the full pass.
        let resources = match pool(|| Resources::new(&dev)) {
            Ok(resources) => Some(resources),
            Err(error) => {
                use std::io::Write as _;
                let _ = writeln!(std::io::stderr(), "blaze-shell: renderer unavailable: {error}");
                None
            }
        };
        Renderer { dev, resources }
    }

    pub fn device(&self) -> &Owned {
        &self.dev
    }

    pub fn upload(&self, slot: Slot, bytes: &[u8]) {
        let Some(resources) = &self.resources else { return };
        Self::upload_region(&resources.atlas, [slot.x, slot.y, slot.w, slot.h], bytes, 1);
    }

    pub fn upload_icon(&self, slot: IconSlot, rgba_bytes: &[u8]) {
        let Some(resources) = &self.resources else { return };
        Self::upload_region(&resources.icon_atlas, [slot.x, slot.y, slot.w, slot.h], rgba_bytes, 4);
    }

    pub fn upload_image(&self, slot: ImageSlot, rgba_bytes: &[u8]) {
        let Some(resources) = &self.resources else { return };
        Self::upload_region(&resources.image_atlas, [slot.x, slot.y, slot.w, slot.h], rgba_bytes, 4);
    }

    fn upload_region(
        atlas: &Owned,
        [x, y, width, height]: [usize; 4],
        bytes: &[u8],
        bytes_per_pixel: usize,
    ) {
        // SAFETY: atlas is a live MTLTexture. Its dimensions are NSUInteger.
        let (w, h): (usize, usize) = unsafe {
            (msg0(atlas.as_ptr(), sel(c"width")), msg0(atlas.as_ptr(), sel(c"height")))
        };
        if width == 0 || height == 0
            || width > w.saturating_sub(x)
            || height > h.saturating_sub(y)
        {
            return;
        }
        let Some(row_bytes) = width.checked_mul(bytes_per_pixel) else {
            return;
        };
        if row_bytes > bytes.len() / height {
            return;
        }
        let region = MTLRegion {
            origin: MTLOrigin { x, y, z: 0 },
            size: MTLSize { width, height, depth: 1 },
        };
        // SAFETY: the slot lies in its atlas and bytes holds its tightly packed alpha
        // or RGBA texels for the duration of this synchronous copy.
        unsafe {
            let _: () = msg4(
                atlas.as_ptr(), sel(c"replaceRegion:mipmapLevel:withBytes:bytesPerRow:"),
                region, 0usize, bytes.as_ptr(), row_bytes,
            );
        }
    }

    fn buffer<T: Copy>(&self, items: &[T]) -> Option<Owned> {
        let len = core::mem::size_of_val(items);
        if len == 0 || len > MAX_FRAME_BYTES {
            return None;
        }
        // SAFETY: encode_frame passes only padding-free GPU records or u32s.
        // Metal copies exactly the slice's byte length before returning.
        unsafe {
            Owned::from_raw(msg3(
                self.dev.as_ptr(), sel(c"newBufferWithBytes:length:options:"),
                items.as_ptr(), len, SHARED,
            ))
        }
    }

    fn encode_frame(
        &self,
        enc: Id,
        frame: &FrameDraw<'_>,
    ) -> Result<(), RenderError> {
        use core::mem::size_of_val;
        let resources = self.resources.as_ref().ok_or(RenderError::RenderEncoder)?;
        let mut remaining = MAX_FRAME_BYTES;
        for bytes in [
            size_of_val(frame.clips),
            size_of_val(frame.rects),
            size_of_val(frame.icons),
            size_of_val(frame.images),
            size_of_val(frame.glyphs),
            size_of_val(frame.over_rects),
            size_of_val(frame.overlay_rects),
            size_of_val(frame.overlay_icons),
            size_of_val(frame.overlay_images),
            size_of_val(frame.overlay_glyphs),
        ] {
            remaining = remaining.checked_sub(bytes).ok_or(RenderError::RenderEncoder)?;
        }
        let fallback_clip = [ClipRectGpu {
            rect: [-1.0e6, -1.0e6, 1.0e6, 1.0e6],
            params: [0.0; 4],
        }];
        let clips = if frame.clips.is_empty() { fallback_clip.as_slice() } else { frame.clips };
        let clip_count = u32::try_from(clips.len()).map_err(RenderError::Count)?;
        let (Some(vpb), Some(clipb), Some(frag_sizes)) = (
            self.buffer(&[frame.vp]),
            self.buffer(clips),
            self.buffer(&[clip_count, 0, 0, 0]),
        ) else {
            return Err(RenderError::RenderEncoder);
        };

        let draw_layer = |pso: &Owned,
                          insts: Option<Owned>,
                          n: usize,
                          tex: Option<(&Owned, &Owned)>| -> Result<(), RenderError> {
            if n == 0 {
                return Ok(());
            }
            let count = u32::try_from(n).map_err(RenderError::Count)?;
            let (Some(insts), Some(vert_sizes)) = (insts, self.buffer(&[count, 0, 0, 0])) else {
                return Err(RenderError::RenderEncoder);
            };
            // SAFETY: every Metal buffer is retained by the command encoder until the command
            // buffer finishes; buffer/texture/sampler slots match `blaze-ui`'s emitted MSL.
            unsafe {
                let _: () = msg1(enc, sel(c"setRenderPipelineState:"), pso.as_ptr());
                let vertex = sel(c"setVertexBuffer:offset:atIndex:");
                let fragment = sel(c"setFragmentBuffer:offset:atIndex:");
                let _: () = msg3(enc, vertex, vpb.as_ptr(), 0usize, 0usize);
                let _: () = msg3(enc, vertex, insts.as_ptr(), 0usize, 1usize);
                let _: () = msg3(enc, vertex, vert_sizes.as_ptr(), 0usize, 2usize);
                let _: () = msg3(enc, fragment, clipb.as_ptr(), 0usize, 0usize);
                let _: () = msg3(enc, fragment, frag_sizes.as_ptr(), 0usize, 1usize);
                if let Some((texture, samp)) = tex {
                    let _: () = msg2(enc, sel(c"setFragmentTexture:atIndex:"), texture.as_ptr(), 0usize);
                    let _: () = msg2(enc, sel(c"setFragmentSamplerState:atIndex:"), samp.as_ptr(), 0usize);
                }
                let _: () = msg4(
                    enc, sel(c"drawPrimitives:vertexStart:vertexCount:instanceCount:"),
                    TRIANGLE, 0usize, 6usize, n,
                );
            }
            Ok(())
        };

        let draw_rects = |rects: &[RectInst]| draw_layer(&resources.sdf, self.buffer(rects), rects.len(), None);
        let draw_content = |icons: &[GlyphInst], images: &[GlyphInst], glyphs: &[GlyphInst]| {
            draw_layer(&resources.sprite, self.buffer(icons), icons.len(), Some((&resources.icon_atlas, &resources.linear_sampler)))?;
            draw_layer(&resources.sprite, self.buffer(images), images.len(), Some((&resources.image_atlas, &resources.linear_sampler)))?;
            draw_layer(&resources.glyph, self.buffer(glyphs), glyphs.len(), Some((&resources.atlas, &resources.sampler)))
        };
        draw_rects(frame.rects)?;
        draw_content(frame.icons, frame.images, frame.glyphs)?;
        draw_rects(frame.over_rects)?;
        draw_rects(frame.overlay_rects)?;
        draw_content(frame.overlay_icons, frame.overlay_images, frame.overlay_glyphs)
    }

    // The caller's autorelease pool keeps the command buffer and encoder
    // alive through commit. Both onscreen and offscreen use one color pass.
    fn encode_pass(
        &self,
        queue: &Owned,
        texture: Id,
        clear: MTLClearColor,
        frame: &FrameDraw<'_>,
    ) -> Result<Id, RenderError> {
        // SAFETY: the texture is live through encoding. Metal retains the
        // resources until completion. Clear and Store are NSUInteger 2 and 1.
        unsafe {
            let desc = Owned::from_raw(msg0(cls(c"MTLRenderPassDescriptor"), sel(c"new")))
                .ok_or(RenderError::RenderEncoder)?;
            let att = attachment(&desc);
            let _: () = msg1(att, sel(c"setTexture:"), texture);
            let _: () = msg1(att, sel(c"setLoadAction:"), 2usize);
            let _: () = msg1(att, sel(c"setStoreAction:"), 1usize);
            let _: () = msg1(att, sel(c"setClearColor:"), clear);
            let cb: Id = msg0(queue.as_ptr(), sel(c"commandBuffer"));
            if cb.is_null() {
                return Err(RenderError::CommandBuffer);
            }
            let enc: Id = msg1(cb, sel(c"renderCommandEncoderWithDescriptor:"), desc.as_ptr());
            if enc.is_null() {
                return Err(RenderError::RenderEncoder);
            }
            let encoded = self.encode_frame(enc, frame);
            let _: () = msg0(enc, sel(c"endEncoding"));
            encoded?;
            Ok(cb)
        }
    }

    /// # Safety
    /// `layer` must be a CAMetalLayer configured for this device and pixel format.
    pub unsafe fn draw(&self, layer: &Owned, frame: &FrameDraw<'_>) {
        // Drain the drawable on every frame to release its IOSurfaceSharedEvent Mach port.
        pool(|| {
            let Some(resources) = &self.resources else { return };
            // SAFETY: the layer owns the drawable's texture through presentation.
            unsafe {
                let drawable: Id = msg0(layer.as_ptr(), sel(c"nextDrawable"));
                if drawable.is_null() {
                    return;
                }
                let target: Id = msg0(drawable, sel(c"texture"));
                // Preserve the backdrop blur wherever the scene leaves the window undrawn.
                let clear = MTLClearColor { red: 0.0, green: 0.0, blue: 0.0, alpha: 0.0 };
                let Ok(cb) = self.encode_pass(&resources.queue, target, clear, frame) else {
                    return;
                };
                let synchronized: Bool = msg0(layer.as_ptr(), sel(c"presentsWithTransaction"));
                if synchronized != NO {
                    // Resize inside the active transaction to move the border and pixels together.
                    let _: () = msg0(cb, sel(c"commit"));
                    let _: () = msg0(cb, sel(c"waitUntilScheduled"));
                    let _: () = msg0(drawable, sel(c"present"));
                } else {
                    let _: () = msg1(cb, sel(c"presentDrawable:"), drawable);
                    let _: () = msg0(cb, sel(c"commit"));
                }
            }
        });
    }

    /// Render a frame directly into an offscreen CPU-readable Metal texture and return it
    /// encoded as PNG (deterministic, zero Screen Recording permissions required). Writing the
    /// file is the caller's: the renderer does no file IO.
    pub fn render_png(&self, width_px: usize, height_px: usize, frame: &FrameDraw<'_>) -> Result<Vec<u8>, RenderError> {
        // Drain autoreleased descriptor, command buffer, and render encoder even when called
        // from headless threads or loops without an outer AppKit autorelease pool.
        pool(|| {
            let resources = self.resources.as_ref().ok_or(RenderError::RenderEncoder)?;
            let w = width_px.max(1);
            let h = height_px.max(1);
            let target_error = || RenderError::OffscreenTarget { width: w, height: h };
            // Metal's 2D texture limit also keeps the single PNG IDAT below 2 GiB.
            if w > 16_384 || h > 16_384 {
                return Err(target_error());
            }
            let row_bytes = w.checked_mul(4).ok_or_else(target_error)?;
            let byte_len = row_bytes.checked_mul(h).ok_or_else(target_error)?;
            if byte_len > MAX_FRAME_BYTES {
                return Err(target_error());
            }
            let tex = texture(&self.dev, PIXEL_FORMAT, w, h, true).ok_or_else(target_error)?;
            let [red, green, blue] = frame.clear;
            let clear = MTLClearColor {
                red: f64::from(red),
                green: f64::from(green),
                blue: f64::from(blue),
                alpha: 1.0,
            };
            let cb = self.encode_pass(&resources.queue, tex.as_ptr(), clear, frame)?;
            // SAFETY: the pool still owns this encoded command buffer.
            unsafe {
                let _: () = msg0(cb, sel(c"commit"));
                let _: () = msg0(cb, sel(c"waitUntilCompleted"));
            }

            let mut pixels = Vec::new();
            pixels.try_reserve_exact(byte_len).map_err(|source| RenderError::Buffer { width: w, height: h, source })?;
            pixels.resize(byte_len, 0u8);
            let region = MTLRegion {
                origin: MTLOrigin { x: 0, y: 0, z: 0 },
                size: MTLSize { width: w, height: h, depth: 1 },
            };
            // SAFETY: `pixels` holds h complete BGRA8Unorm rows, and `tex` uses
            // `StorageModeShared` after `waitUntilCompleted()`.
            unsafe {
                let _: () = msg4(
                    tex.as_ptr(), sel(c"getBytes:bytesPerRow:fromRegion:mipmapLevel:"),
                    pixels.as_mut_ptr(), row_bytes, region, 0usize,
                );
            }

            // Convert BGRA8 -> RGBA8.
            for pixel in pixels.chunks_exact_mut(4) {
                let [blue, _, red, alpha] = pixel else { return Err(target_error()) };
                core::mem::swap(blue, red);
                *alpha = 0xff;
            }

            encode_png_rgba(
                u32::try_from(w).map_err(RenderError::Count)?,
                u32::try_from(h).map_err(RenderError::Count)?,
                &pixels,
            )
        })
    }
}

/// Why [`Renderer::render_png`] made no image.
#[derive(Debug)]
pub enum RenderError {
    /// The requested frame dimensions, storage size or Metal texture are invalid.
    OffscreenTarget { width: usize, height: usize },
    /// A CPU-side pixel or PNG buffer could not be allocated.
    Buffer { width: usize, height: usize, source: std::collections::TryReserveError },
    /// A Metal or PNG count exceeded the corresponding integer field.
    Count(core::num::TryFromIntError),
    /// The command queue gave no command buffer.
    CommandBuffer,
    /// The offscreen pass could not create an encoder or fit its draw buffers.
    RenderEncoder,
}

impl blaze_text::Show for RenderError {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        use blaze_text::Writes;
        match *self {
            RenderError::OffscreenTarget { width, height } => {
                _ = out.str("invalid or unavailable offscreen target of ").int(width).str("x").int(height)
            }
            RenderError::Buffer { width, height, ref source } => {
                _ = out.str("allocating buffers for ").int(width).str("x").int(height).str(": ").str(&source.to_string())
            }
            RenderError::Count(ref source) => _ = out.str("Metal or PNG count: ").str(&source.to_string()),
            RenderError::CommandBuffer => _ = out.str("Metal commandBuffer failed"),
            RenderError::RenderEncoder => _ = out.str("Metal render encoder or frame buffer allocation failed"),
        }
    }
}

/// The bridge `{}` callers need: the text is `Show`'s.
impl core::fmt::Display for RenderError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// Minimal zero-dependency valid PNG encoder (RGBA8, uncompressed stored zlib blocks).
fn encode_png_rgba(width: u32, height: u32, rgba: &[u8]) -> Result<Vec<u8>, RenderError> {
    let w = crate::u32_to_usize(width);
    let h = crate::u32_to_usize(height);
    let error = || RenderError::OffscreenTarget { width: w, height: h };
    let row_bytes = w.checked_mul(4).ok_or_else(error)?;
    if row_bytes == 0 || height == 0 || rgba.len() > MAX_FRAME_BYTES
        || row_bytes.checked_mul(h) != Some(rgba.len())
    {
        return Err(error());
    }
    let mut raw = Vec::new();
    raw.try_reserve_exact(rgba.len().checked_add(h).ok_or_else(error)?)
        .map_err(|source| RenderError::Buffer { width: w, height: h, source })?;
    for row in rgba.chunks_exact(row_bytes) {
        raw.push(0); // filter type 0 (None)
        raw.extend_from_slice(row);
    }

    // Wrap raw scanlines in valid zlib stream using uncompressed stored DEFLATE blocks (<= 65535B).
    let overhead = (raw.len() / 65535 + 1) * 5 + 6;
    let mut zlib = Vec::new();
    zlib.try_reserve_exact(raw.len().checked_add(overhead).ok_or_else(error)?)
        .map_err(|source| RenderError::Buffer { width: w, height: h, source })?;
    zlib.push(0x78); // CMF: deflate, 32K window
    zlib.push(0x01); // FLG: no dict, check bits (0x7801 % 31 == 0)
    let mut chunks = raw.chunks(65_535).peekable();
    while let Some(chunk) = chunks.next() {
        let is_final = chunks.peek().is_none();
        zlib.push(if is_final { 0x01 } else { 0x00 });
        let len_u16 = u16::try_from(chunk.len()).map_err(RenderError::Count)?;
        let nlen_u16 = !len_u16;
        zlib.extend_from_slice(&len_u16.to_le_bytes());
        zlib.extend_from_slice(&nlen_u16.to_le_bytes());
        zlib.extend_from_slice(chunk);
    }
    let adler = adler32(&raw);
    zlib.extend_from_slice(&adler.to_be_bytes());
    drop(raw);

    let mut out = Vec::new();
    out.try_reserve_exact(zlib.len().checked_add(64).ok_or_else(error)?)
        .map_err(|source| RenderError::Buffer { width: w, height: h, source })?;
    out.extend_from_slice(b"\x89PNG\r\n\x1a\n");

    let [w0, w1, w2, w3] = width.to_be_bytes();
    let [h0, h1, h2, h3] = height.to_be_bytes();
    // Width, height, 8-bit RGBA, standard compression and filter, no interlace.
    let ihdr = [w0, w1, w2, w3, h0, h1, h2, h3, 8, 6, 0, 0, 0];
    write_png_chunk(&mut out, b"IHDR", &ihdr).map_err(RenderError::Count)?;
    write_png_chunk(&mut out, b"IDAT", &zlib).map_err(RenderError::Count)?;
    write_png_chunk(&mut out, b"IEND", &[]).map_err(RenderError::Count)?;
    Ok(out)
}

fn write_png_chunk(out: &mut Vec<u8>, kind: &[u8; 4], data: &[u8]) -> Result<(), core::num::TryFromIntError> {
    let len = u32::try_from(data.len())?;
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(kind);
    out.extend_from_slice(data);
    let mut crc = 0xffff_ffffu32;
    crc = crc32_update(crc, kind);
    crc = crc32_update(crc, data);
    out.extend_from_slice(&(!crc).to_be_bytes());
    Ok(())
}

fn crc32_update(mut crc: u32, bytes: &[u8]) -> u32 {
    for &b in bytes {
        crc ^= u32::from(b);
        for _ in 0..8 {
            if crc & 1 != 0 {
                crc = (crc >> 1) ^ 0xedb8_8320;
            } else {
                crc >>= 1;
            }
        }
    }
    crc
}

fn adler32(bytes: &[u8]) -> u32 {
    const MOD: u32 = 65_521;
    let mut a: u32 = 1;
    let mut b: u32 = 0;
    for &byte in bytes {
        a = (a + u32::from(byte)) % MOD;
        b = (b + a) % MOD;
    }
    (b << 16) | a
}
