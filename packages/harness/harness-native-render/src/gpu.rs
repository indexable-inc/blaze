//! The Metal renderer: pipelines compiled from pure-Rust shaders in `harness-native-shaders`
//! (`gpu::emit::emit_msl`, compiled by Metal when the renderer is made: [`library`]), instance rings,
//! one pass per target a frame draws (the window, and each windowed overlay's window: [`Pass`]), all
//! in one command buffer.
//!
//! Copied from den-native's gpu.rs (github.com/andrewgazelka/den) and stripped to what harness draws: panels, glyphs and
//! lines in paint order over a clear colour, plus den's outline glyphs (Slug) for the brand marks (icons.rs), whose curves
//! and bands are one static pair of buffers. den's backdrop blur chain, Apple glass, art cache, live textures, image atlas,
//! shader elements and 3D scenes are gone; den's mascot, Kip, is back (kip.rs). Per-frame CPU-written buffers are rings of [`FRAMES`]
//! slots gated by a semaphore per slot; the tiny uniforms go by setBytes.
pub use crate::draw::*;
use crate::media::Media;
use crate::numeric::{to_f32, to_f64, to_u8, to_usize};
use crate::pack::{GlyphInst, ImageInst, LineInst, PanelInst, PathInst, SpriteInst, SurfaceInst};
use block2::RcBlock;
use dispatch2::{DispatchRetained, DispatchSemaphore, DispatchTime};
use harness_native_shaders::harness as shaders;
use objc2::rc::Retained;
use objc2::runtime::ProtocolObject;
use objc2_foundation::{NSError, NSString};
use objc2_metal::*;
use objc2_quartz_core::CAMetalDrawable as _;
use blaze_text::{Put, PutDisplay, Show, Shown, Writes};
use core::cell::RefCell;
use core::ffi::c_void;
use core::ptr::NonNull;
use std::rc::Rc;

/// The one pixel format of the layer and every pipeline's colour attachment. Half floats: sRGB-encoded colour.
pub const PIXEL_FORMAT: MTLPixelFormat = MTLPixelFormat::RGBA16Float;
pub const FRAMES: usize = 3;

/// Keep unwinding inside the Metal block, including during panic payload cleanup.
pub(crate) fn metal_callback(body: impl FnOnce()) {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    if let Err(payload) = catch_unwind(AssertUnwindSafe(body)) {
        // A second payload may also panic on drop. Never recurse across the ABI.
        if let Err(second) = catch_unwind(AssertUnwindSafe(|| drop(payload))) {
            let _secondary = core::mem::ManuallyDrop::new(second);
        }
    }
}

/// Convert a compile-time `gpu::Slot` index to Metal's `usize` binding index.
pub(crate) fn slot_index(index: u32) -> usize {
    // Metal platforms have at least 32-bit pointers.
    usize::try_from(index).unwrap_or(usize::MAX)
}

pub type Dev = Retained<ProtocolObject<dyn MTLDevice>>;
pub type Tex = Retained<ProtocolObject<dyn MTLTexture>>;
pub(crate) type Buf = Retained<ProtocolObject<dyn MTLBuffer>>;
pub(crate) type Pso = Retained<ProtocolObject<dyn MTLRenderPipelineState>>;

pub enum Dest {
    Drawable(Retained<ProtocolObject<dyn objc2_quartz_core::CAMetalDrawable>>),
    Texture(Tex),
}

/// The instance rings one pass uses (panels, glyphs, lines, sprites, images, paths, edges, surfaces).
const RINGS: usize = 8;
/// Match the native screenshot driver's maximum 2D texture edge.
pub(crate) const TEXTURE_EDGE: core::ops::RangeInclusive<usize> = 1..=16_384;
pub use harness_mach::iosurface::MAX_FRAME_PIXELS;

/// One target a frame draws: its draw list, where it goes, and whether the target is cleared first (`over`: drawn over
/// what an earlier pass of the same frame left in it, as a shot lays a windowed overlay's picture over the window's).
/// A drawable whose layer presents with its transaction (`presentsWithTransaction`: a windowed overlay's, so its picture
/// and its window's new frame land together) is presented once the frame is scheduled; any other with the frame.
pub struct Pass<'a> {
    pub draw: &'a Draw,
    pub dest: Dest,
    pub over: bool,
}

pub(crate) fn texture_2d(format: MTLPixelFormat, w: usize, h: usize) -> Retained<MTLTextureDescriptor> {
    // SAFETY: positive dimensions and a single level. Callers choose ordinary 2D color or depth formats.
    unsafe {
        MTLTextureDescriptor::texture2DDescriptorWithPixelFormat_width_height_mipmapped(
            format, w.max(1), h.max(1), false,
        )
    }
}

struct Ring {
    bufs: Vec<Buf>,
    cap: usize,
}

pub struct Renderer {
    dev: Dev,
    queue: Retained<ProtocolObject<dyn MTLCommandQueue>>,
    panel: Pso,
    glyph: Pso,
    line: Pso,
    path: Pso,
    sprite: Pso,
    image: Pso,
    surface: Pso,
    sampler: Retained<ProtocolObject<dyn MTLSamplerState>>,
    /// Kip's pictures and pipelines (kip.rs, harness-native-shaders' `mascot`).
    kips: crate::kip::Mascots,
    pub atlas: Tex,
    /// Slots which may still sample the atlas, including after the packer resets.
    atlas_readers: [core::cell::Cell<bool>; FRAMES],
    atlas_error: core::cell::Cell<Option<RendererError>>,
    /// A distinct non-renderable handle carries an allocation failure from offscreen to render.
    failed_target: Tex,
    /// The brand marks' Slug curves and bands (icons.rs), uploaded once.
    curves: Buf,
    bands: Buf,
    /// [`RINGS`] a pass, pass by pass (a frame drawing a windowed overlay has more than one).
    rings: Vec<Option<Ring>>,
    slot: usize,
    sem: [DispatchRetained<DispatchSemaphore>; FRAMES],
    /// Only headers produced together with the uploaded band and curve tables are valid.
    outlines: Vec<[u32; 4]>,
    /// The last finished command buffer's GPU time (GPUEndTime - GPUStartTime), milliseconds as f32 bits: two reads in
    /// the completion handler the frame already has. F3's overlay (src/app/stats.rs) reads it.
    gpu_ms: std::sync::Arc<core::sync::atomic::AtomicU32>,
    /// Shaders' and videos' live pictures (media/), shared with the host, which reads their status and states.
    media: Rc<RefCell<Media>>,
}

fn s(x: &str) -> Retained<NSString> {
    NSString::from_str(x)
}

pub type Library = Retained<ProtocolObject<dyn MTLLibrary>>;

/// Why one of the renderer's shaders could not be made ready, naming it (`harness` or `mascot` from
/// `harness-native-shaders`).
pub struct ShaderError {
    pub shader: &'static str,
    pub why: ShaderWhy,
}

pub enum ShaderWhy {
    Resource(&'static str),
    TransparentTexture(String),
    /// Emitting MSL from `harness-native-shaders` failed.
    Emit,
    SourceAllocation(blaze_own::AllocFailure),
    /// Metal refused the emitted MSL.
    Compile(Retained<NSError>),
    /// An entry point the renderer binds is not in the compiled library.
    NoEntry(&'static str),
    /// Metal could not make the pipeline of these two entries.
    Pipeline { vs: &'static str, fs: &'static str, error: Retained<NSError> },
}

impl Show for ShaderError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("harness-native-shaders::").str(self.shader).str(": ");
        match &self.why {
            ShaderWhy::Resource(what) => out.str("Metal could not create ").str(what),
            ShaderWhy::TransparentTexture(error) => out.str("1x1 transparent texture: ").str(error),
            ShaderWhy::Emit => out.str("could not emit MSL from Rust shader IR"),
            ShaderWhy::SourceAllocation(error) => out.str("MSL source allocation: ").put_display(error),
            ShaderWhy::Compile(e) => out.str("Metal could not compile it: ").str(&e.localizedDescription().to_string()),
            ShaderWhy::NoEntry(n) => out.str("its entry point ").str(n).str(" is not in the compiled library"),
            ShaderWhy::Pipeline { vs, fs, error } => out
                .str("Metal could not make the pipeline ")
                .str(vs)
                .str("/")
                .str(fs)
                .str(": ")
                .str(&error.localizedDescription().to_string()),
        };
    }
}

impl core::fmt::Display for ShaderError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

/// Renderer setup, frame encoding or Metal execution failed.
pub enum RendererError {
    Shader(ShaderError),
    Mark(crate::icons::MarkError),
    /// The device made no command queue.
    NoQueue,
    /// The device made no sampler for the atlas and pictures.
    NoSampler,
    /// The device made no `ATLAS_SIZE`-square RGBA8 glyph atlas texture.
    NoAtlas,
    /// The device made no shared buffer for the brand marks' outline `curves` or `bands`.
    NoOutlineBuffer(&'static str),
    NoCommandBuffer,
    NoTarget,
    InvalidDraw(&'static str),
    Resource(&'static str),
    Size { field: &'static str, value: u32, error: core::num::TryFromIntError },
    RingAllocation(std::collections::TryReserveError),
    Semaphore { resource: &'static str, error: dispatch2::WaitError },
    MediaBorrow(core::cell::BorrowMutError),
    NoEncoder { pass: usize },
    Frame { status: MTLCommandBufferStatus, error: Option<Retained<NSError>> },
}

impl From<ShaderError> for RendererError {
    fn from(e: ShaderError) -> Self {
        Self::Shader(e)
    }
}

impl Show for RendererError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("the harness renderer: ");
        match self {
            Self::Shader(e) => out.show(e),
            Self::Mark(e) => out.show(e),
            Self::NoQueue => out.str("Metal made no command queue"),
            Self::NoSampler => out.str("Metal made no sampler"),
            Self::NoAtlas => out.str("Metal made no glyph atlas texture"),
            Self::NoOutlineBuffer(which) => out.str("Metal made no buffer for the brand marks' ").str(which),
            Self::NoCommandBuffer => out.str("Metal made no frame command buffer"),
            Self::NoTarget => out.str("Metal could not allocate the offscreen target"),
            Self::InvalidDraw(what) => out.str("invalid draw data: ").str(what),
            Self::Resource(what) => out.str("unavailable frame resource: ").str(what),
            Self::Size { field, value, error } => out.str(field).str(" ").int(*value).str(": ").put_display(error),
            Self::RingAllocation(error) => out.str("ring allocation: ").put_display(error),
            Self::Semaphore { resource, error } => out.str(resource).str(" semaphore: ").debug(error),
            Self::MediaBorrow(error) => out.str("media: ").put_display(error),
            Self::NoEncoder { pass } => out.str("Metal made no render encoder for pass ").int(*pass),
            Self::Frame { status, error } => {
                out.str("frame ended in Metal status ").int(status.0);
                match error {
                    Some(e) => out.str(": ").str(&e.localizedDescription().to_string()),
                    None => out.str(" without an error description"),
                }
            }
        };
    }
}

impl core::fmt::Display for RendererError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

/// The options the emitted MSL is compiled with: Metal 3.1 with fast math.
/// No SDK is chosen: the device's own compiler builds for the OS it runs on, so the old per-SDK table (macosx,
/// iphoneos, iphonesimulator with `-mios-version-min=17.0`) has no counterpart; Metal 3.1 is still iOS 17's and macOS 14's.
fn compile_options() -> Retained<MTLCompileOptions> {
    let opts = MTLCompileOptions::new();
    opts.setLanguageVersion(MTLLanguageVersion::Version3_1);
    opts.setFastMathEnabled(true);
    opts
}

/// `shader`'s library, compiled from its Blaze-emitted MSL `msl` on this thread before the first frame (as
/// media/shader.rs compiles an element's MSL, but waited for: the renderer has no frame without it). Metal
/// keeps compiled libraries in its own on-disk shader cache, keyed by the source, so later starts read them back.
pub fn library(dev: &Dev, shader: &'static str, msl: &str) -> Result<Library, ShaderError> {
    dev.newLibraryWithSource_options_error(&s(msl), Some(&compile_options()))
        .map_err(|e| ShaderError { shader, why: ShaderWhy::Compile(e) })
}

/// Keep the allocator's reason when the emitter can report only a formatting failure.
pub(crate) fn emitted_library(
    dev: &Dev,
    shader: &'static str,
    scratch: blaze_own::Alloc<'_>,
    emit: impl FnOnce(&mut dyn core::fmt::Write) -> core::fmt::Result,
) -> Result<Library, ShaderError> {
    use blaze_own::{DropWith, LinearGuard, cap};
    struct Source<'s, 'a> {
        text: &'s mut cap::String,
        alloc: blaze_own::Alloc<'a>,
        failure: Option<blaze_own::AllocFailure>,
    }
    impl core::fmt::Write for Source<'_, '_> {
        fn write_str(&mut self, part: &str) -> core::fmt::Result {
            let result = with alloc = self.alloc { self.text.try_push_str(part) };
            result.map_err(|error| {
                self.failure = Some(error);
                core::fmt::Error
            })
        }
    }
    let mut text = LinearGuard::new(cap::String::new(), |s: cap::String| s.drop_with(scratch));
    let mut source = Source { text: &mut *text, alloc: scratch, failure: None };
    let result = emit(&mut source);
    if let Some(error) = source.failure {
        return Err(ShaderError { shader, why: ShaderWhy::SourceAllocation(error) });
    }
    result.map_err(|core::fmt::Error| ShaderError { shader, why: ShaderWhy::Emit })?;
    library(dev, shader, text.as_str())
}

/// The function `name` of `shader`'s library `lib`.
pub fn entry(
    lib: &Library,
    shader: &'static str,
    name: &'static str,
) -> Result<Retained<ProtocolObject<dyn MTLFunction>>, ShaderError> {
    lib.newFunctionWithName(&s(name)).ok_or(ShaderError { shader, why: ShaderWhy::NoEntry(name) })
}

fn pipeline(dev: &Dev, lib: &Library, vs: &'static str, fs: &'static str) -> Result<Pso, ShaderError> {
    let desc = MTLRenderPipelineDescriptor::new();
    // Bound first: `Some(&entry(..)?)` is refused, since `&`'s expected `ProtocolObject` reaches the `?` match's arm.
    let vs_fn = entry(lib, "harness", vs)?;
    let fs_fn = entry(lib, "harness", fs)?;
    desc.setVertexFunction(Some(&vs_fn));
    desc.setFragmentFunction(Some(&fs_fn));
    // SAFETY: attachment 0 always exists.
    let att = unsafe { desc.colorAttachments().objectAtIndexedSubscript(0) };
    att.setPixelFormat(PIXEL_FORMAT);
    // Premultiplied alpha: every fragment shader returns colour already multiplied by its coverage.
    att.setBlendingEnabled(true);
    att.setSourceRGBBlendFactor(MTLBlendFactor::One);
    att.setSourceAlphaBlendFactor(MTLBlendFactor::One);
    att.setDestinationRGBBlendFactor(MTLBlendFactor::OneMinusSourceAlpha);
    att.setDestinationAlphaBlendFactor(MTLBlendFactor::OneMinusSourceAlpha);
    dev.newRenderPipelineStateWithDescriptor_error(&desc)
        .map_err(|error| ShaderError { shader: "harness", why: ShaderWhy::Pipeline { vs, fs, error } })
}

impl Renderer {
    /// A renderer on `dev`, its shaders emitted from `harness-native-shaders` and compiled by Metal ([`library`]).
    /// The emitted MSL and brand marks' outlines (icons.rs) are built in `scratch` and copied into Metal buffers;
    /// nothing of `scratch` is kept.
    ///
    /// # Errors
    /// A shader Metal does not compile, an entry point missing from it, or a pipeline Metal does not make, naming the
    /// shader ([`RendererError::Shader`]); a brand mark that does not load ([`RendererError::Mark`]); or a queue,
    /// sampler, atlas or outline buffer the device does not make.
    pub fn compiled(dev: Dev, scratch: blaze_own::Alloc<'_>) -> Result<Self, RendererError> {
        let queue = dev.newCommandQueue().ok_or(RendererError::NoQueue)?;
        let lib = emitted_library(&dev, "harness", scratch, |out| harness_native_shaders::emit_msl(&shaders::MODULE, out))?;
        let sd = MTLSamplerDescriptor::new();
        sd.setMinFilter(MTLSamplerMinMagFilter::Linear);
        sd.setMagFilter(MTLSamplerMinMagFilter::Linear);
        sd.setSAddressMode(MTLSamplerAddressMode::ClampToEdge);
        sd.setTAddressMode(MTLSamplerAddressMode::ClampToEdge);
        let sampler = dev.newSamplerStateWithDescriptor(&sd).ok_or(RendererError::NoSampler)?;
        let edge = usize::try_from(ATLAS_SIZE)
            .map_err(|error| RendererError::Size { field: "atlas edge", value: ATLAS_SIZE, error })?;
        let ad = texture_2d(MTLPixelFormat::RGBA8Unorm, edge, edge);
        ad.setUsage(MTLTextureUsage::ShaderRead);
        let atlas = dev.newTextureWithDescriptor(&ad).ok_or(RendererError::NoAtlas)?;
        let marker = texture_2d(MTLPixelFormat::RGBA8Unorm, 1, 1);
        marker.setUsage(MTLTextureUsage::ShaderRead);
        let failed_target = dev.newTextureWithDescriptor(&marker).ok_or(RendererError::NoTarget)?;
        let marks = crate::icons::Marks::new(scratch, scratch).map_err(RendererError::Mark)?;
        let fixed = |which: &'static str, bytes: &[u8]| -> Result<Buf, RendererError> {
            if bytes.is_empty() {
                return dev.newBufferWithLength_options(256, MTLResourceOptions::StorageModeShared)
                    .ok_or(RendererError::NoOutlineBuffer(which));
            }
            // SAFETY: Metal synchronously copies exactly this nonempty initialized byte slice.
            let b = unsafe {
                dev.newBufferWithBytes_length_options(
                    NonNull::from(bytes).cast(), bytes.len(), MTLResourceOptions::StorageModeShared,
                )
            };
            b.filter(|buf| buf.length() >= bytes.len()).ok_or(RendererError::NoOutlineBuffer(which))
        };
        let curves = fixed("curves", blaze_own::pod::bytes_of_slice(marks.curves.as_slice()))?;
        let bands = fixed("bands", blaze_own::pod::bytes_of_slice(marks.bands.as_slice()))?;
        let media = Rc::new(RefCell::new(Media::new(&dev)?));
        Ok(Self {
            panel: pipeline(&dev, &lib, "panel_vs", "panel_fs")?,
            glyph: pipeline(&dev, &lib, "glyph_vs", "glyph_fs")?,
            line: pipeline(&dev, &lib, "line_vs", "line_fs")?,
            path: pipeline(&dev, &lib, "path_vs", "path_fs")?,
            sprite: pipeline(&dev, &lib, "sprite_vs", "sprite_fs")?,
            image: pipeline(&dev, &lib, "image_vs", "image_fs")?,
            kips: crate::kip::Mascots::new(&dev, scratch)?,
            surface: pipeline(&dev, &lib, "surface_vs", "surface_fs")?,
            dev,
            queue,
            sampler,
            atlas,
            atlas_readers: core::array::from_fn(|_| core::cell::Cell::new(false)),
            atlas_error: core::cell::Cell::new(None),
            failed_target,
            curves,
            bands,
            rings: Vec::new(), // alloc: the renderer's rings, a pass's eight made once
            slot: 0,
            sem: core::array::from_fn(|_| DispatchSemaphore::new(1)),
            outlines: marks.marks.as_slice().iter().map(|m| m.gdata).collect(),
            gpu_ms: std::sync::Arc::default(),
            media,
        })
    }

    /// The live pictures Surface nodes show: the host reads shader status and video state from it (and, in the offscreen
    /// shot, pumps and settles it). Borrowed mutably only inside [`Self::render`].
    pub fn media(&self) -> Rc<RefCell<Media>> {
        self.media.clone()
    }

    /// Where the last frame's GPU time lands (milliseconds as f32 bits).
    pub fn gpu_clock(&self) -> std::sync::Arc<core::sync::atomic::AtomicU32> {
        self.gpu_ms.clone()
    }

    pub fn device(&self) -> &Dev {
        &self.dev
    }

    /// Upload glyph pixels (premultiplied RGBA) into the atlas.
    /// An invalid upload is rejected and reported by the next render.
    pub fn upload_atlas(&self, x: u32, y: u32, w: u32, h: u32, bytes: &[u8]) {
        let [Ok(x), Ok(y), Ok(w), Ok(h), Ok(edge)] = [x, y, w, h, ATLAS_SIZE].map(usize::try_from) else {
            self.atlas_error.set(Some(RendererError::InvalidDraw("glyph atlas dimensions")));
            return;
        };
        let region = MTLRegion {
            origin: MTLOrigin { x, y, z: 0 },
            size: MTLSize { width: w, height: h, depth: 1 },
        };
        // The public atlas handle may have been replaced since construction.
        if x > edge || w > edge - x || y > edge || h > edge - y
            || bytes.len() != w * h * 4
            || self.atlas.textureType() != MTLTextureType::Type2D || self.atlas.isFramebufferOnly()
            || self.atlas.pixelFormat() != MTLPixelFormat::RGBA8Unorm
            || !matches!(self.atlas.storageMode(), MTLStorageMode::Shared | MTLStorageMode::Managed)
            || self.atlas.width() < x + w || self.atlas.height() < y + h
        {
            self.atlas_error.set(Some(RendererError::InvalidDraw("glyph atlas upload")));
            return;
        }
        if w == 0 || h == 0 {
            return;
        }
        // replaceRegion is a CPU write, outside Metal's queue ordering. In
        // particular, the first upload after cache overflow reuses texels.
        // Drain each prior reader once per upload batch. Only render_passes
        // can submit a new reader, and it requires exclusive renderer access.
        for (reader, sem) in self.atlas_readers.iter().zip(&self.sem) {
            if reader.get() {
                let _permit = match sem.try_acquire(DispatchTime::FOREVER) {
                    Ok(permit) => permit,
                    Err(error) => {
                        self.atlas_error.set(Some(RendererError::Semaphore { resource: "atlas reader", error }));
                        return;
                    }
                };
                reader.set(false);
            }
        }
        // SAFETY: bytes holds w*h tightly packed RGBA texels and stays alive for the call; the region lies inside the atlas.
        unsafe {
            self.atlas.replaceRegion_mipmapLevel_withBytes_bytesPerRow(
                region,
                0,
                NonNull::from(bytes).cast(),
                w * 4,
            )
        };
    }

    /// A picture's texture: `w` by `h` texels of `bytes` each: straight RGBA8 (4), or an HDR picture's RGBA half floats
    /// (8, `ImageInst::texel_bytes`).
    fn picture(&self, image: &ImageInst, px: &[u8]) -> Result<Tex, RendererError> {
        let [width, height, ..] = image.size;
        let (w, h, bytes) = (to_usize(width), to_usize(height), image.texel_bytes());
        if !TEXTURE_EDGE.contains(&w) || !TEXTURE_EDGE.contains(&h)
            || to_f32(w) != width || to_f32(h) != height
            || !matches!(bytes, 4 | 8)
            || w.checked_mul(h).and_then(|n| n.checked_mul(bytes)) != Some(px.len())
        {
            return Err(RendererError::InvalidDraw("picture dimensions or texels"));
        }
        let format = if bytes == 8 { MTLPixelFormat::RGBA16Float } else { MTLPixelFormat::RGBA8Unorm };
        let d = texture_2d(format, w, h);
        d.setUsage(MTLTextureUsage::ShaderRead);
        let t = self.dev.newTextureWithDescriptor(&d).ok_or(RendererError::Resource("picture texture"))?;
        let region = MTLRegion {
            origin: MTLOrigin { x: 0, y: 0, z: 0 },
            size: MTLSize { width: w, height: h, depth: 1 },
        };
        // SAFETY: px holds w*h tightly packed texels of `bytes` each, the texture's format, and stays alive for the call;
        // the region is the whole texture.
        unsafe {
            t.replaceRegion_mipmapLevel_withBytes_bytesPerRow(
                region,
                0,
                NonNull::from(px).cast(),
                w * bytes,
            )
        };
        Ok(t)
    }

    /// An offscreen destination (for screenshots), readable by [`Self::read`].
    /// Allocation failure is reported as [`RendererError::NoTarget`] on submission.
    pub fn offscreen(&self, w: usize, h: usize) -> Tex {
        if !TEXTURE_EDGE.contains(&w) || !TEXTURE_EDGE.contains(&h)
            || w.checked_mul(h).map_or(true, |n| n > MAX_FRAME_PIXELS)
        {
            return self.failed_target.clone();
        }
        let d = texture_2d(PIXEL_FORMAT, w, h);
        d.setUsage(MTLTextureUsage::RenderTarget | MTLTextureUsage::ShaderRead);
        d.setStorageMode(MTLStorageMode::Shared);
        self.dev.newTextureWithDescriptor(&d).unwrap_or_else(|| self.failed_target.clone())
    }

    fn ring<T: blaze_own::pod::NoUninit>(&mut self, which: usize, slot: usize, items: &[T]) -> Result<Buf, RendererError> {
        if self.rings.len() <= which {
            let len = which.checked_add(1).ok_or(RendererError::InvalidDraw("ring count"))?;
            self.rings.try_reserve(len - self.rings.len()).map_err(RendererError::RingAllocation)?;
            self.rings.resize_with(len, || None);
        }
        let need = core::mem::size_of_val(items).max(256);
        let ring = self.rings.get_mut(which).ok_or(RendererError::Resource("ring index"))?;
        if ring.as_ref().map_or(true, |r| r.cap < need) {
            let limit = self.dev.maxBufferLength();
            if need > limit {
                return Err(RendererError::Resource("ring exceeds device buffer limit"));
            }
            let cap = need.checked_next_power_of_two().ok_or(RendererError::InvalidDraw("ring size"))?.min(limit);
            let bufs = (0..FRAMES)
                .map(|_| {
                    self.dev
                        .newBufferWithLength_options(cap, MTLResourceOptions::StorageModeShared)
                        .ok_or(RendererError::Resource("ring buffer"))
                })
                .collect::<Result<_, _>>()?;
            *ring = Some(Ring { bufs, cap });
        }
        let buf = ring.as_ref().and_then(|r| r.bufs.get(slot)).ok_or(RendererError::Resource("ring slot"))?.clone();
        let bytes = blaze_own::pod::bytes_of_slice(items);
        if buf.length() < need || buf.storageMode() != MTLStorageMode::Shared {
            return Err(RendererError::Resource("shared ring capacity"));
        }
        if !bytes.is_empty() {
            // SAFETY: MTLBuffer.contents returns void*. Receive it as nullable before making
            // any non-null assumption. This slot's permit excludes GPU users. The separate
            // shared allocation covers bytes.len() and u8 has alignment one.
            unsafe {
                let dst: *mut c_void = objc2::msg_send![&*buf, contents];
                let dst = NonNull::new(dst).ok_or(RendererError::Resource("shared ring mapping"))?;
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst.as_ptr().cast::<u8>(), bytes.len());
            }
        }
        Ok(buf)
    }

    /// Draw one target: [`Self::render_passes`] with one pass.
    pub fn render(&mut self, draw: &Draw, dest: Dest) -> Result<(), RendererError> {
        self.render_passes(&[Pass { draw, dest, over: false }])
    }

    /// Draw a frame's targets in order (the window, then each windowed overlay's own window), in one command buffer and
    /// one ring slot, so a frame that shows an overlay waits on the GPU no more than one that does not. Media and Kips are
    /// prepared once, for what every pass shows: preparing them a pass at a time would stop what only another pass shows.
    /// Frames with offscreen targets return after GPU completion, including mixed
    /// frames whose textures the caller can immediately read back. Window-only
    /// frames return after submission.
    pub fn render_passes(&mut self, passes: &[Pass<'_>]) -> Result<(), RendererError> {
        if let Some(error) = self.atlas_error.take() {
            return Err(error);
        }
        let mut offscreen = false;
        for pass in passes {
            let t = match &pass.dest {
                Dest::Texture(t) => {
                    offscreen = true;
                    t.clone()
                }
                Dest::Drawable(d) => d.texture(),
            };
            if core::ptr::eq(&*t, &*self.failed_target) {
                return Err(RendererError::NoTarget);
            }
            if t.pixelFormat() != PIXEL_FORMAT || t.textureType() != MTLTextureType::Type2D
                || !core::ptr::eq(&*t.device(), &*self.dev)
                || (t.usage() != MTLTextureUsage::Unknown && !t.usage().contains(MTLTextureUsage::RenderTarget))
                || t.storageMode() == MTLStorageMode::Memoryless
            {
                return Err(RendererError::InvalidDraw("incompatible Metal render target"));
            }
        }
        // A failed or unwinding submission releases only its own slot. A later frame
        // cannot reuse another slot even if completion handlers run out of order.
        let ring_slot = self.slot;
        let permit = self.sem.get(ring_slot).ok_or(RendererError::Resource("ring semaphore slot"))?
            .try_acquire(DispatchTime::FOREVER)
            .map_err(|error| RendererError::Semaphore { resource: "ring", error })?;
        self.atlas_readers.get(ring_slot).ok_or(RendererError::Resource("atlas reader slot"))?.set(false);
        let cmd = self.queue.commandBuffer().ok_or(RendererError::NoCommandBuffer)?;
        // Media steps first (renders sent, frames pulled), then each Surface samples its latest finished picture.
        let media_rc = self.media.clone();
        let mut media = media_rc.try_borrow_mut().map_err(RendererError::MediaBorrow)?;
        match passes {
            [one] => media.prepare(&one.draw.media),
            _ => {
                let all: Vec<_> = passes.iter().flat_map(|p| p.draw.media.iter().cloned()).collect(); // alloc: a frame's media specs, while an overlay's window is up
                media.prepare(&all);
            }
        }
        let (frames_done, serial) = media.frame_token();
        // Kips whose pose changed render their pictures first, in a command buffer committed before the frame's.
        match passes {
            [one] => self.kips.prepare(&self.queue, &one.draw.kips),
            _ => {
                let all: Vec<_> = passes.iter().flat_map(|p| p.draw.kips.iter().cloned()).collect(); // alloc: a frame's Kips, while an overlay's window is up
                self.kips.prepare(&self.queue, &all);
            }
        }
        // Even a failed pass must end its encoder and drain earlier passes through the completion
        // handler, so the ring slot is released and sampled media is unpinned.
        let encoded = passes.iter().enumerate().try_for_each(|(pass_no, pass)| {
            let draw = pass.draw;
            let base = pass_no.checked_mul(RINGS).ok_or(RendererError::InvalidDraw("pass count"))?;
            if [
                draw.panels.len(), draw.glyphs.len(), draw.lines.len(), draw.sprites.len(),
                draw.images.len(), draw.paths.len(), draw.surfaces.len(), draw.kips.len(),
            ].into_iter().any(|n| u32::try_from(n).is_err()) {
                return Err(RendererError::InvalidDraw("instance count exceeds Metal limit"));
            }
            if draw.images.len() != draw.texels.len() || draw.surfaces.len() != draw.surface_keys.len() {
                return Err(RendererError::InvalidDraw("missing or excess image texels or surface keys"));
            }
            for g in &draw.glyphs {
                let [.., outline] = g.kind;
                if !outline.is_finite() || (outline > 0.5 && !self.outlines.contains(&g.gdata)) {
                    return Err(RendererError::InvalidDraw("glyph kind or outline band header"));
                }
            }
            for path in &draw.paths {
                let [first, count, ..] = path.shape;
                let end = f64::from(first) + f64::from(count);
                if first < 0.0 || count < 0.0 || first.fract() != 0.0 || count.fract() != 0.0
                    || end > to_f64(draw.edges.len()) || end > f64::from(u32::MAX)
                {
                    return Err(RendererError::InvalidDraw("path edge range"));
                }
            }
            let pb = self.ring(base, ring_slot, &draw.panels)?;
            let gb = self.ring(base + 1, ring_slot, &draw.glyphs)?;
            let lb = self.ring(base + 2, ring_slot, &draw.lines)?;
            let sb = self.ring(base + 3, ring_slot, &draw.sprites)?;
            let ib = self.ring(base + 4, ring_slot, &draw.images)?;
            let ab = self.ring(base + 5, ring_slot, &draw.paths)?;
            let eb = self.ring(base + 6, ring_slot, &draw.edges)?;
            let surfaces: Vec<SurfaceInst> = draw
                .surfaces
                .iter()
                .zip(&draw.surface_keys)
                .map(|(inst, key)| {
                    let mut inst = *inst;
                    if let Some((_, size)) = media.texture(*key) {
                        let [.., cover] = inst.shape;
                        inst.uv = cover_uv(inst.rect, cover != 0.0, size);
                        // How its texels encode light (an HDR video's PQ or HLG), so the pass brings it into the frame's range.
                        inst.hdr = media.encoding(*key);
                    }
                    inst
                })
                .collect();
            let fb_surf = self.ring(base + 7, ring_slot, &surfaces)?;
            // A texture per picture, filled now: small, and alive until the command buffer that reads it is done with it.
            let texs: Vec<Tex> = draw
                .images
                .iter()
                .zip(&draw.texels)
                .map(|(m, px)| self.picture(m, px))
                .collect::<Result<_, _>>()?;
            let target = match &pass.dest {
                Dest::Drawable(d) => d.texture(),
                Dest::Texture(t) => t.clone(),
            };
            let rp = MTLRenderPassDescriptor::new();
            // SAFETY: attachment 0 always exists.
            let ca = unsafe { rp.colorAttachments().objectAtIndexedSubscript(0) };
            ca.setTexture(Some(&target));
            ca.setStoreAction(MTLStoreAction::Store);
            ca.setLoadAction(if pass.over { MTLLoadAction::Load } else { MTLLoadAction::Clear });
            let [red, green, blue, a] = draw.clear.map(f64::from);
            // Premultiplied, as every pipeline's blend and the layer's compositing take colour.
            ca.setClearColor(MTLClearColor {
                red: red * a,
                green: green * a,
                blue: blue * a,
                alpha: a,
            });
            if let Some(enc) = cmd.renderCommandEncoderWithDescriptor(&rp) {
                let fb = blaze_own::pod::bytes_of(&draw.frame);
                let result = draw.segs.iter().try_for_each(|sg| {
                    if sg.count == 0 {
                        return Ok(());
                    }
                    let first = usize::try_from(sg.first)
                        .map_err(|error| RendererError::Size { field: "segment start", value: sg.first, error })?;
                    let count = usize::try_from(sg.count)
                        .map_err(|error| RendererError::Size { field: "segment count", value: sg.count, error })?;
                    let end = first.checked_add(count)
                        .ok_or(RendererError::InvalidDraw("segment range overflow"))?;
                    if matches!(sg.kind, SegKind::Image | SegKind::Surface) && sg.count != 1 {
                        return Err(RendererError::InvalidDraw("multiple instances for a single texture"));
                    }
                    let (pso, vs_frame, vs_insts, fs_frame, buf, stride, available) = match sg.kind {
                        SegKind::Kip => {
                            let kips = draw.kips.get(first..end).ok_or(RendererError::InvalidDraw("Kip segment range"))?;
                            self.kips.draw(&enc, &draw.frame, kips);
                            return Ok(());
                        }
                        SegKind::Panel => (
                            &self.panel,
                            shaders::panel_vs::frame.index,
                            shaders::panel_vs::insts.index,
                            Some(shaders::panel_fs::frame.index),
                            &pb,
                            core::mem::size_of::<PanelInst>(),
                            draw.panels.len(),
                        ),
                        SegKind::Glyph => (
                            &self.glyph,
                            shaders::glyph_vs::frame.index,
                            shaders::glyph_vs::insts.index,
                            Some(shaders::glyph_fs::frame.index),
                            &gb,
                            core::mem::size_of::<GlyphInst>(),
                            draw.glyphs.len(),
                        ),
                        SegKind::Line => (
                            &self.line,
                            shaders::line_vs::frame.index,
                            shaders::line_vs::insts.index,
                            Some(shaders::line_fs::frame.index),
                            &lb,
                            core::mem::size_of::<LineInst>(),
                            draw.lines.len(),
                        ),
                        SegKind::Path => (
                            &self.path,
                            shaders::path_vs::frame.index,
                            shaders::path_vs::insts.index,
                            Some(shaders::path_fs::frame.index),
                            &ab,
                            core::mem::size_of::<PathInst>(),
                            draw.paths.len(),
                        ),
                        SegKind::Sprite => (
                            &self.sprite,
                            shaders::sprite_vs::frame.index,
                            shaders::sprite_vs::insts.index,
                            None,
                            &sb,
                            core::mem::size_of::<SpriteInst>(),
                            draw.sprites.len(),
                        ),
                        SegKind::Image => (
                            &self.image,
                            shaders::image_vs::frame.index,
                            shaders::image_vs::insts.index,
                            Some(shaders::image_fs::frame.index),
                            &ib,
                            core::mem::size_of::<ImageInst>(),
                            texs.len(),
                        ),
                        SegKind::Surface => (
                            &self.surface,
                            shaders::surface_vs::frame.index,
                            shaders::surface_vs::insts.index,
                            Some(shaders::surface_fs::frame.index),
                            &fb_surf,
                            core::mem::size_of::<SurfaceInst>(),
                            surfaces.len(),
                        ),
                    };
                    if end > available || end > buf.length() / stride {
                        return Err(RendererError::InvalidDraw("segment exceeds uploaded instances"));
                    }
                    let offset = first * stride;
                    if offset % 4 != 0 || fb.is_empty() || fb.len() > 4096 {
                        return Err(RendererError::InvalidDraw("instance alignment or frame size"));
                    }
                    // A Surface with nothing finished to show yet (a shader building or on its first render, a video before
                    // its first frame) draws nothing.
                    let live = match sg.kind {
                        SegKind::Surface => match media.texture(*draw.surface_keys.get(first)
                            .ok_or(RendererError::InvalidDraw("surface key"))?) {
                            Some((t, _)) => Some(&**t),
                            None => return Ok(()),
                        },
                        SegKind::Panel | SegKind::Glyph | SegKind::Line | SegKind::Sprite | SegKind::Path | SegKind::Image | SegKind::Kip => None,
                    };
                    enc.setRenderPipelineState(pso);
                    // SAFETY: the pointers are valid for the lengths given; setBytes copies them. Buffers, textures and the
                    // sampler are live and bound to slots the shader declares; the draw reads `count` instances from the
                    // bound offset, inside the ring buffer.
                    unsafe {
                        enc.setVertexBytes_length_atIndex(
                            NonNull::from(fb).cast(),
                            fb.len(),
                            slot_index(vs_frame),
                        );
                        if let Some(fs_frame_slot) = fs_frame {
                            enc.setFragmentBytes_length_atIndex(
                                NonNull::from(fb).cast(),
                                fb.len(),
                                slot_index(fs_frame_slot),
                            );
                        }
                        enc.setVertexBuffer_offset_atIndex(
                            Some(buf),
                            offset,
                            slot_index(vs_insts),
                        );
                        match sg.kind {
                            // Drawn by kip.rs above, never here.
                            SegKind::Kip => {}
                            SegKind::Panel => enc.setFragmentBuffer_offset_atIndex(
                                Some(buf),
                                offset,
                                slot_index(shaders::panel_fs::insts.index),
                            ),
                            SegKind::Line => enc.setFragmentBuffer_offset_atIndex(
                                Some(buf),
                                offset,
                                slot_index(shaders::line_fs::insts.index),
                            ),
                            SegKind::Sprite => enc.setFragmentBuffer_offset_atIndex(
                                Some(buf),
                                offset,
                                slot_index(shaders::sprite_fs::insts.index),
                            ),
                            SegKind::Path => {
                                enc.setFragmentBuffer_offset_atIndex(
                                    Some(buf),
                                    offset,
                                    slot_index(shaders::path_fs::insts.index),
                                );
                                enc.setFragmentBuffer_offset_atIndex(
                                    Some(&eb),
                                    0,
                                    slot_index(shaders::path_fs::edges.index),
                                );
                            }
                            SegKind::Image => {
                                let tex = texs.get(first).ok_or(RendererError::InvalidDraw("image texture"))?;
                                enc.setFragmentBuffer_offset_atIndex(
                                    Some(buf),
                                    offset,
                                    slot_index(shaders::image_fs::insts.index),
                                );
                                enc.setFragmentTexture_atIndex(
                                    Some(tex),
                                    slot_index(shaders::image_fs::tex.index),
                                );
                                enc.setFragmentSamplerState_atIndex(
                                    Some(&self.sampler),
                                    slot_index(shaders::image_fs::smp.index),
                                );
                            }
                            SegKind::Surface => {
                                enc.setFragmentBuffer_offset_atIndex(
                                    Some(buf),
                                    offset,
                                    slot_index(shaders::surface_fs::insts.index),
                                );
                                enc.setFragmentTexture_atIndex(live, slot_index(shaders::surface_fs::tex.index));
                                enc.setFragmentSamplerState_atIndex(
                                    Some(&self.sampler),
                                    slot_index(shaders::surface_fs::smp.index),
                                );
                            }
                            SegKind::Glyph => {
                                self.atlas_readers.get(ring_slot).ok_or(RendererError::Resource("atlas reader slot"))?.set(true);
                                enc.setFragmentTexture_atIndex(
                                    Some(&self.atlas),
                                    slot_index(shaders::glyph_fs::atlas.index),
                                );
                                enc.setFragmentSamplerState_atIndex(
                                    Some(&self.sampler),
                                    slot_index(shaders::glyph_fs::smp.index),
                                );
                                enc.setFragmentBuffer_offset_atIndex(
                                    Some(&self.curves),
                                    0,
                                    slot_index(shaders::glyph_fs::curves.index),
                                );
                                enc.setFragmentBuffer_offset_atIndex(
                                    Some(&self.bands),
                                    0,
                                    slot_index(shaders::glyph_fs::bands.index),
                                );
                            }
                        }
                        enc.drawPrimitives_vertexStart_vertexCount_instanceCount(
                            MTLPrimitiveType::TriangleStrip,
                            0,
                            4,
                            count,
                        );
                    }
                    Ok(())
                });
                enc.endEncoding();
                result
            } else {
                Err(RendererError::NoEncoder { pass: pass_no })
            }
        });
        media.retain_video_frames(&cmd);
        drop(media);
        // Present only complete frames. Overlays sharing a drawable present with their base pass.
        let mut with_transaction = Vec::new();
        let mut on_screen = false;
        if encoded.is_ok() {
            for pass in passes.iter().filter(|pass| !pass.over) {
                let Dest::Drawable(d) = &pass.dest else { continue };
                on_screen = true;
                if d.layer().presentsWithTransaction() {
                    with_transaction.push(d);
                } else {
                    cmd.presentDrawable(ProtocolObject::from_ref(&**d));
                }
            }
        }
        let gpu_ms = self.gpu_ms.clone();
        let permit = std::sync::Mutex::new(Some(permit));
        let done = RcBlock::new(move |cb: NonNull<ProtocolObject<dyn MTLCommandBuffer>>| {
            metal_callback(|| {
                frames_done.fetch_max(serial, core::sync::atomic::Ordering::Release);
                // Release immediately, even if Metal keeps the block alive after this call.
                let completed = permit.lock().unwrap_or_else(|e| e.into_inner()).take();
                drop(completed);
                // SAFETY: Metal lends its completed command buffer for this handler invocation.
                let cb = unsafe { cb.as_ref() };
                let ms = to_f32((cb.GPUEndTime() - cb.GPUStartTime()) * 1000.0);
                gpu_ms.store(ms.max(0.0).to_bits(), core::sync::atomic::Ordering::Relaxed);
            });
        });
        // SAFETY: Metal copies this correctly typed block, which owns its synchronized state.
        unsafe { cmd.addCompletedHandler(RcBlock::as_ptr(&done)) };
        cmd.commit();
        self.slot = (ring_slot + 1) % FRAMES;
        // A layer that presents with its transaction shows its new picture in the same Core Animation commit as its window's
        // new frame (Apple's CAMetalLayer docs: wait until scheduled, then present the drawable itself).
        if !with_transaction.is_empty() {
            cmd.waitUntilScheduled();
            for d in &with_transaction {
                d.present();
            }
        }
        if offscreen || !on_screen {
            cmd.waitUntilCompleted();
            let status = cmd.status();
            if status != MTLCommandBufferStatus::Completed {
                return Err(RendererError::Frame { status, error: cmd.error() });
            }
        }
        encoded
    }

    /// Read an offscreen texture back as tightly packed RGBA8 bytes, extended range clipped to SDR.
    /// Invalid or unreadable targets return no pixels.
    pub fn read(&self, t: &Tex) -> Vec<u8> {
        self.read_float(t).into_iter().map(|v| to_u8((v.clamp(0.0, 1.0) * 255.0).round())).collect()
    }

    /// Read an offscreen texture back as it is: RGBA floats, sRGB-encoded and extended (past 1.0 is brighter than SDR
    /// white, up to the frame's headroom), premultiplied. Invalid or unreadable targets return no pixels.
    pub fn read_float(&self, t: &Tex) -> Vec<f32> {
        if t.pixelFormat() != PIXEL_FORMAT || t.storageMode() != MTLStorageMode::Shared
            || t.textureType() != MTLTextureType::Type2D || t.isFramebufferOnly()
        {
            return Vec::new();
        }
        let (w, h) = (t.width(), t.height());
        let Some(len) = w.checked_mul(h).filter(|&n| n <= MAX_FRAME_PIXELS).and_then(|n| n.checked_mul(4)) else {
            return Vec::new();
        };
        if len == 0 || len > isize::MAX.unsigned_abs() / core::mem::size_of::<f32>() {
            return Vec::new();
        }
        let mut v = vec![0u16; len];
        let region = MTLRegion {
            origin: MTLOrigin { x: 0, y: 0, z: 0 },
            size: MTLSize { width: w, height: h, depth: 1 },
        };
        // SAFETY: the buffer is w*h*8 bytes, one RGBA16Float texel per 8 bytes, and the texture is CPU readable (shared).
        unsafe {
            t.getBytes_bytesPerRow_fromRegion_mipmapLevel(
                NonNull::from(v.as_mut_slice()).cast(),
                w * 8,
                region,
                0,
            )
        };
        v.into_iter().map(half_to_f32).collect()
    }
}

/// The part of a `size` texture a Surface shows over `rect` (points): with `cover`, the middle of it at the box's aspect
/// (cropped, never stretched); without, all of it.
fn cover_uv(rect: [f32; 4], cover: bool, size: [u32; 2]) -> [f32; 4] {
    let [_, _, width, height] = rect;
    let (bw, bh) = (width.max(1e-3), height.max(1e-3));
    let [tw, th] = size.map(|v| to_f32(v.max(1)));
    if !cover {
        return [0.0, 0.0, 1.0, 1.0];
    }
    let (box_aspect, tex_aspect) = (bw / bh, tw / th);
    if tex_aspect > box_aspect {
        // Wider than the box: crop left and right.
        let k = box_aspect / tex_aspect;
        [0.5 - k / 2.0, 0.0, 0.5 + k / 2.0, 1.0]
    } else {
        // Taller: crop top and bottom.
        let k = tex_aspect / box_aspect;
        [0.0, 0.5 - k / 2.0, 1.0, 0.5 + k / 2.0]
    }
}

/// An IEEE half float's bits as an f32.
pub(crate) fn half_to_f32(h: u16) -> f32 {
    let sign = if h & 0x8000 != 0 { -1.0 } else { 1.0 };
    let exp = i32::from((h >> 10) & 0x1f);
    let frac = f32::from(h & 0x3ff);
    match exp {
        0 => sign * frac * 2f32.powi(-24),
        31 => {
            if frac == 0.0 {
                sign * f32::INFINITY
            } else {
                f32::NAN
            }
        }
        _ => sign * (1.0 + frac / 1024.0) * 2f32.powi(exp - 15),
    }
}
