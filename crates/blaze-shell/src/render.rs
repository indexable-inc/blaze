//! Metal renderer using `blaze-ui`'s Rust-authored MSL 2.4 shaders (`ui_sdf_*` and
//! `ui_glyph_*`), fragment-shader rounded-rect clip table, 5-layer pass order (cards, glyphs,
//! over-rects, popup overlays, popup glyphs), and offscreen PNG screenshot capture.

use core::ffi::c_void;
use core::ptr::NonNull;

use blaze_ui::shaders::{ClipRectGpu, GlyphInst, RectInst, ViewportUniform};
use objc2::rc::{Retained, autoreleasepool};
use objc2::runtime::ProtocolObject;
use objc2_foundation::NSString;
use objc2_metal::{
    MTLBlendFactor, MTLBuffer, MTLClearColor, MTLCommandBuffer, MTLCommandEncoder,
    MTLCommandQueue, MTLDevice, MTLDrawable, MTLLibrary, MTLLoadAction, MTLOrigin, MTLPixelFormat,
    MTLPrimitiveType, MTLRenderCommandEncoder, MTLRenderPassDescriptor,
    MTLRenderPipelineDescriptor, MTLRenderPipelineState, MTLResourceOptions,
    MTLSamplerDescriptor, MTLSamplerMinMagFilter, MTLSamplerState, MTLSize, MTLStoreAction,
    MTLTexture, MTLTextureDescriptor, MTLTextureUsage, MTLRegion,
};
use objc2_quartz_core::{CAMetalDrawable, CAMetalLayer};

use crate::font::{ATLAS, Slot};
use crate::image_atlas::{IMAGE_ATLAS_SIZE, ImageSlot};
use crate::svg_icons::{ICON_ATLAS_SIZE, IconSlot};

type Dev = Retained<ProtocolObject<dyn MTLDevice>>;

pub const PIXEL_FORMAT: MTLPixelFormat = MTLPixelFormat::BGRA8Unorm;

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
    dev: Dev,
    resources: Option<Resources>,
}

struct Resources {
    queue: Retained<ProtocolObject<dyn MTLCommandQueue>>,
    sdf: Retained<ProtocolObject<dyn MTLRenderPipelineState>>,
    glyph: Retained<ProtocolObject<dyn MTLRenderPipelineState>>,
    sprite: Retained<ProtocolObject<dyn MTLRenderPipelineState>>,
    atlas: Retained<ProtocolObject<dyn MTLTexture>>,
    icon_atlas: Retained<ProtocolObject<dyn MTLTexture>>,
    image_atlas: Retained<ProtocolObject<dyn MTLTexture>>,
    sampler: Retained<ProtocolObject<dyn MTLSamplerState>>,
    linear_sampler: Retained<ProtocolObject<dyn MTLSamplerState>>,
}

fn pipeline(
    dev: &Dev,
    src: &str,
    vs: &str,
    fs: &str,
) -> Result<Retained<ProtocolObject<dyn MTLRenderPipelineState>>, String> {
    let lib = dev
        .newLibraryWithSource_options_error(&NSString::from_str(src), None)
        .map_err(|e| format!("MSL for {vs}/{fs} does not compile: {e}"))?;
    let f = |n: &str| {
        lib.newFunctionWithName(&NSString::from_str(n))
            .ok_or_else(|| format!("missing MSL shader function `{n}`"))
    };
    let vertex = f(vs)?;
    let fragment = f(fs)?;
    let desc = MTLRenderPipelineDescriptor::new();
    desc.setVertexFunction(Some(&vertex));
    desc.setFragmentFunction(Some(&fragment));
    // SAFETY: attachment 0 always exists on a newly created `MTLRenderPipelineDescriptor`.
    let att = unsafe { desc.colorAttachments().objectAtIndexedSubscript(0) };
    att.setPixelFormat(PIXEL_FORMAT);
    // `blaze-ui` fragment shaders return straight (unpremultiplied) RGB with coverage in alpha.
    att.setBlendingEnabled(true);
    att.setSourceRGBBlendFactor(MTLBlendFactor::SourceAlpha);
    att.setSourceAlphaBlendFactor(MTLBlendFactor::One);
    att.setDestinationRGBBlendFactor(MTLBlendFactor::OneMinusSourceAlpha);
    att.setDestinationAlphaBlendFactor(MTLBlendFactor::OneMinusSourceAlpha);
    dev.newRenderPipelineStateWithDescriptor_error(&desc)
        .map_err(|e| format!("Metal pipeline {vs}/{fs} failed: {e}"))
}

impl Resources {
    fn new(dev: &Dev) -> Result<Self, String> {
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
        let queue = dev.newCommandQueue().ok_or("Metal command queue")?;
        let make_atlas = |format, size, message: &'static str| {
            // SAFETY: each caller supplies a valid pixel format and square atlas size.
            let desc = unsafe {
                MTLTextureDescriptor::texture2DDescriptorWithPixelFormat_width_height_mipmapped(
                    format, size, size, false,
                )
            };
            dev.newTextureWithDescriptor(&desc).ok_or(message)
        };
        let atlas = make_atlas(MTLPixelFormat::A8Unorm, ATLAS, "Metal glyph atlas texture")?;
        let icon_atlas = make_atlas(MTLPixelFormat::RGBA8Unorm, ICON_ATLAS_SIZE, "Metal icon atlas texture")?;
        let image_atlas = make_atlas(MTLPixelFormat::RGBA8Unorm, IMAGE_ATLAS_SIZE, "Metal image atlas texture")?;
        let sd = MTLSamplerDescriptor::new();
        sd.setMinFilter(MTLSamplerMinMagFilter::Nearest);
        sd.setMagFilter(MTLSamplerMinMagFilter::Nearest);
        let sampler = dev.newSamplerStateWithDescriptor(&sd).ok_or("Metal sampler")?;
        let lsd = MTLSamplerDescriptor::new();
        lsd.setMinFilter(MTLSamplerMinMagFilter::Linear);
        lsd.setMagFilter(MTLSamplerMinMagFilter::Linear);
        let linear_sampler = dev.newSamplerStateWithDescriptor(&lsd).ok_or("Metal linear sampler")?;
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
    pub fn new(dev: Dev) -> Renderer {
        // Keep the device usable even when Metal cannot initialize the full pass.
        let resources = match Resources::new(&dev) {
            Ok(resources) => Some(resources),
            Err(error) => {
                use std::io::Write as _;
                let _ = writeln!(std::io::stderr(), "blaze-shell: renderer unavailable: {error}");
                None
            }
        };
        Renderer { dev, resources }
    }

    pub fn device(&self) -> &Dev {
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
        atlas: &ProtocolObject<dyn MTLTexture>,
        [x, y, width, height]: [usize; 4],
        bytes: &[u8],
        bytes_per_pixel: usize,
    ) {
        if width == 0 || height == 0
            || width > atlas.width().saturating_sub(x)
            || height > atlas.height().saturating_sub(y)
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
            atlas.replaceRegion_mipmapLevel_withBytes_bytesPerRow(
                region,
                0,
                NonNull::from(bytes).cast::<c_void>(),
                row_bytes,
            );
        }
    }

    fn buffer<T: Copy>(&self, items: &[T]) -> Option<Retained<ProtocolObject<dyn MTLBuffer>>> {
        let len = core::mem::size_of_val(items);
        if len == 0 || len > MAX_FRAME_BYTES {
            return None;
        }
        let ptr = NonNull::from(items).cast::<c_void>();
        // SAFETY: encode_frame passes only padding-free GPU records or u32s.
        // Metal copies exactly the slice's byte length before returning.
        unsafe {
            self.dev
                .newBufferWithBytes_length_options(ptr, len, MTLResourceOptions::StorageModeShared)
        }
    }

    fn encode_frame(
        &self,
        enc: &ProtocolObject<dyn MTLRenderCommandEncoder>,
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

        let draw_layer = |pso: &ProtocolObject<dyn MTLRenderPipelineState>,
                          insts: Option<Retained<ProtocolObject<dyn MTLBuffer>>>,
                          n: usize,
                          tex: Option<(&ProtocolObject<dyn MTLTexture>, &ProtocolObject<dyn MTLSamplerState>)>| -> Result<(), RenderError> {
            if n == 0 {
                return Ok(());
            }
            let count = u32::try_from(n).map_err(RenderError::Count)?;
            let (Some(insts), Some(vert_sizes)) = (insts, self.buffer(&[count, 0, 0, 0])) else {
                return Err(RenderError::RenderEncoder);
            };
            enc.setRenderPipelineState(pso);
            // SAFETY: every Metal buffer is retained by the command encoder until the command
            // buffer finishes; buffer/texture/sampler slots match `blaze-ui`'s emitted MSL.
            unsafe {
                enc.setVertexBuffer_offset_atIndex(Some(&vpb), 0, 0);
                enc.setVertexBuffer_offset_atIndex(Some(&insts), 0, 1);
                enc.setVertexBuffer_offset_atIndex(Some(&vert_sizes), 0, 2);
                enc.setFragmentBuffer_offset_atIndex(Some(&clipb), 0, 0);
                enc.setFragmentBuffer_offset_atIndex(Some(&frag_sizes), 0, 1);
                if let Some((texture, samp)) = tex {
                    enc.setFragmentTexture_atIndex(Some(texture), 0);
                    enc.setFragmentSamplerState_atIndex(Some(samp), 0);
                }
                enc.drawPrimitives_vertexStart_vertexCount_instanceCount(
                    MTLPrimitiveType::Triangle,
                    0,
                    6,
                    n,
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

    pub fn draw(&self, layer: &CAMetalLayer, frame: &FrameDraw<'_>) {
        // Drain autoreleased `CAMetalDrawable` (which holds an `IOSurfaceSharedEvent` Mach port),
        // `MTLCommandBuffer`, and render encoder on every frame so callers outside an AppKit
        // runloop pool never accumulate drawables or exhaust macOS's 65,535 shared-event table.
        autoreleasepool(|_| {
            let Some(resources) = &self.resources else { return };
            let Some(drawable) = layer.nextDrawable() else {
                return;
            };
            let rpd = MTLRenderPassDescriptor::new();
            // SAFETY: color attachment 0 always exists on a freshly allocated descriptor.
            let att = unsafe { rpd.colorAttachments().objectAtIndexedSubscript(0) };
            att.setTexture(Some(&drawable.texture()));
            att.setLoadAction(MTLLoadAction::Clear);
            att.setStoreAction(MTLStoreAction::Store);
            // The window is see-through: what the scene leaves undrawn (the sidebar's backdrop and
            // the margin around the content card) stays transparent so the blur behind shows. The
            // blend writes premultiplied alpha, which CoreAnimation composites as-is.
            att.setClearColor(MTLClearColor { red: 0.0, green: 0.0, blue: 0.0, alpha: 0.0 });
            let Some(cb) = resources.queue.commandBuffer() else {
                return;
            };
            let Some(enc) = cb.renderCommandEncoderWithDescriptor(&rpd) else {
                return;
            };
            let encoded = self.encode_frame(&enc, frame);
            enc.endEncoding();
            if encoded.is_err() {
                return;
            }
            if layer.presentsWithTransaction() {
                // Apple Metal / `den-native` synchronized resize protocol: commit, wait until
                // scheduled, and present inside the active CoreAnimation transaction so the window
                // border and reflowed pixels move atomically with zero stretching or black gaps.
                cb.commit();
                cb.waitUntilScheduled();
                drawable.present();
            } else {
                cb.presentDrawable(ProtocolObject::from_ref(&*drawable));
                cb.commit();
            }
        });
    }

    /// Render a frame directly into an offscreen CPU-readable Metal texture and return it
    /// encoded as PNG (deterministic, zero Screen Recording permissions required). Writing the
    /// file is the caller's: the renderer does no file IO.
    pub fn render_png(&self, width_px: usize, height_px: usize, frame: &FrameDraw<'_>) -> Result<Vec<u8>, RenderError> {
        // Drain autoreleased descriptor, command buffer, and render encoder even when called
        // from headless threads or loops without an outer AppKit autorelease pool.
        autoreleasepool(|_| {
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
            // SAFETY: both dimensions are in 1..=16384 for a 2D BGRA8Unorm descriptor.
            let td = unsafe {
                MTLTextureDescriptor::texture2DDescriptorWithPixelFormat_width_height_mipmapped(
                    PIXEL_FORMAT,
                    w,
                    h,
                    false,
                )
            };
            td.setUsage(MTLTextureUsage::RenderTarget);
            td.setResourceOptions(MTLResourceOptions::StorageModeShared);
            let tex = self
                .dev
                .newTextureWithDescriptor(&td)
                .ok_or_else(target_error)?;

            let rpd = MTLRenderPassDescriptor::new();
            // SAFETY: color attachment 0 always exists.
            let att = unsafe { rpd.colorAttachments().objectAtIndexedSubscript(0) };
            att.setTexture(Some(&tex));
            att.setLoadAction(MTLLoadAction::Clear);
            att.setStoreAction(MTLStoreAction::Store);
            let [red, green, blue] = frame.clear;
            att.setClearColor(MTLClearColor {
                red: f64::from(red),
                green: f64::from(green),
                blue: f64::from(blue),
                alpha: 1.0,
            });

            let cb = resources
                .queue
                .commandBuffer()
                .ok_or(RenderError::CommandBuffer)?;
            let enc = cb.renderCommandEncoderWithDescriptor(&rpd).ok_or(RenderError::RenderEncoder)?;
            let encoded = self.encode_frame(&enc, frame);
            enc.endEncoding();
            encoded?;
            cb.commit();
            cb.waitUntilCompleted();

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
                tex.getBytes_bytesPerRow_fromRegion_mipmapLevel(
                    NonNull::from(pixels.as_mut_slice()).cast(),
                    row_bytes,
                    region,
                    0,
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
