//! HDR10 frames on the GPU: a Metal compute pass takes the renderer's extended-range target (sRGB-encoded half floats,
//! 1.0 is SDR white, above it brighter) to BT.2020 primaries, the SMPTE ST 2084 (PQ) curve and 10-bit limited-range
//! Y'CbCr 4:2:0 (BT.2020 non-constant luminance, chroma sited left as HDR10 wants), written straight into the two planes
//! of the encoder's own pixel buffer (`x420`: 10-bit codes MSB-aligned in 16 bits, an `R16Unorm` luma plane and an
//! `RG16Unorm` CbCr plane at half size, IOSurface-backed and mapped into Metal by CoreVideo, see `encode.rs`). No byte of a
//! frame crosses the CPU.
//!
//! SDR white is placed at 203 nits (ITU-R BT.2408's reference white for graphics in HDR), so the UI reads as it does on
//! an SDR screen and only what the renderer draws above 1.0 (the mark's fire, white-hot letters) rises past it, up to
//! the 1000-nit mastering peak, where it clips.
//!
//! A driver over Metal.
use core::ptr::NonNull;
use std::sync::Mutex;

use blaze_text::{Put, PutDisplay, Show, Writes};
use harness_native_render::gpu::{Dev, MAX_FRAME_PIXELS, PIXEL_FORMAT, Tex};
use harness_native_render::hdr::WHITE_NITS;
use objc2::rc::Retained;
use objc2::runtime::ProtocolObject;
use objc2_foundation::{NSError, NSString};
use objc2_metal::*;

/// What the HDR10 pass could not do, naming the Metal step.
pub enum HdrError {
    /// The kernel source did not compile (Metal's words).
    Kernel(Retained<NSError>),
    /// The compiled library has no `p010` function.
    NoFunction,
    /// The compute pipeline was refused (Metal's words).
    Pipeline(Retained<NSError>),
    NoQueue,
    NoPeakBuffer,
    PeakLock(String),
    NoCommandBuffer,
    NoComputeEncoder,
    InvalidThreadgroup { width: usize, limit: usize },
    Incomplete { status: usize },
    InvalidDimensions { w: usize, h: usize },
    SourceSize { actual: (usize, usize), w: usize, h: usize },
    InvalidTexture { role: &'static str, reason: &'static str },
    TextureFormat { role: &'static str, actual: MTLPixelFormat, expected: MTLPixelFormat },
    /// The planes handed in are not the sizes a `w x h` frame's are.
    Planes { luma: (usize, usize), chroma: (usize, usize), w: usize, h: usize },
    /// The pass ran and failed (Metal's words).
    Pass(Retained<NSError>),
}

impl Show for HdrError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("hdr: ");
        match self {
            HdrError::Kernel(e) => _ = out.str("the P010 kernel does not compile: ").put_display(&**e),
            HdrError::NoFunction => _ = out.str("the P010 kernel has no `p010` function"),
            HdrError::Pipeline(e) => _ = out.str("P010 pipeline: ").put_display(&**e),
            HdrError::NoQueue => _ = out.str("no Metal command queue"),
            HdrError::NoPeakBuffer => _ = out.str("no peak buffer"),
            HdrError::PeakLock(why) => _ = out.str("peak buffer lock: ").str(why),
            HdrError::NoCommandBuffer => _ = out.str("no command buffer"),
            HdrError::NoComputeEncoder => _ = out.str("no compute encoder"),
            HdrError::InvalidThreadgroup { width, limit } => {
                out.str("invalid execution width ").int(*width).str(" for threadgroup limit ").int(*limit);
            }
            HdrError::Incomplete { status } => _ = out.str("P010 did not complete, Metal status ").int(*status),
            HdrError::InvalidDimensions { w, h } => {
                out.str("invalid P010 size ").int(*w).byte(b'x').int(*h).str(" (expected positive even i32 dimensions)");
            }
            HdrError::SourceSize { actual, w, h } => {
                out.str("source is ").int(actual.0).byte(b'x').int(actual.1).str(", expected ").int(*w).byte(b'x').int(*h);
            }
            HdrError::InvalidTexture { role, reason } => _ = out.str(role).str(" texture ").str(reason),
            HdrError::TextureFormat { role, actual, expected } => {
                out.str(role).str(" texture format is ").debug(actual).str(", expected ").debug(expected);
            }
            HdrError::Planes { luma, chroma, w, h } => {
                out.str("planes [(").int(luma.0).str(", ").int(luma.1).str("), (").int(chroma.0).str(", ").int(chroma.1);
                out.str(")] for a ").int(*w).byte(b'x').int(*h).str(" frame (want luma ").int(*w).byte(b'x').int(*h);
                out.str(", chroma ").int(w / 2).byte(b'x').int(h / 2).byte(b')');
            }
            HdrError::Pass(e) => _ = out.str("the P010 pass failed: ").put_display(&**e),
        }
    }
}

/// The mastering display's peak, nits; brighter is clipped here.
pub const PEAK_NITS: f32 = 1000.0;
/// The renderer grades frames for this target before the HDR or SDR readout.
pub const HEADROOM: f32 = PEAK_NITS / WHITE_NITS;
/// Maximum single Metal texture edge accepted by the HDR10 P010 pass.
const MAX_EDGE: usize = 16_384;

/// Whether `(w, h)` is a valid 4:2:0 P010 frame size: positive, even, within Metal's edge and pixel caps,
/// and representable as `i32` for shader coordinates.
pub(crate) fn valid_dimensions(w: usize, h: usize) -> bool {
    (2..=MAX_EDGE).contains(&w)
        && (2..=MAX_EDGE).contains(&h)
        && w % 2 == 0
        && h % 2 == 0
        && i32::try_from(w).is_ok()
        && i32::try_from(h).is_ok()
        && w.checked_mul(h).is_some_and(|n| n <= MAX_FRAME_PIXELS)
}

const KERNEL: &str = r#"
#include <metal_stdlib>
using namespace metal;

struct Params { uint w; uint h; float white; float peak; };

static float srgb_linear(float v) {
    float a = fabs(v);
    float l = a <= 0.04045f ? a / 12.92f : pow((a + 0.055f) / 1.055f, 2.4f);
    return copysign(l, v);
}

// ST 2084 inverse EOTF: nits to signal.
static float pq(float nits) {
    float y = pow(clamp(nits / 10000.0f, 0.0f, 1.0f), 0.1593017578125f);
    return pow((0.8359375f + 18.8515625f * y) / (1.0f + 18.6875f * y), 78.84375f);
}

// One texel to PQ R'G'B' over BT.2020; `nits` gets its brightest channel.
static float3 hdr(texture2d<half, access::read> t, int x, int y, constant Params& p, thread float& nits) {
    uint2 at = uint2(clamp(x, 0, int(p.w) - 1), clamp(y, 0, int(p.h) - 1));
    float3 s = float3(t.read(at).rgb);
    // Sanitize NaN/Inf half-float pixels before matrix math so +Inf/-Inf cannot produce NaN or poison peak_nits.
    s = clamp(select(float3(0.0f), s, !isnan(s)), -65504.0f, 65504.0f);
    float3 l = float3(srgb_linear(s.r), srgb_linear(s.g), srgb_linear(s.b));
    // BT.709 to BT.2020 primaries, linear light (ITU-R BT.2087).
    float3 r = float3(dot(float3(0.627404f, 0.329283f, 0.043313f), l),
                      dot(float3(0.069097f, 0.919540f, 0.011362f), l),
                      dot(float3(0.016391f, 0.088013f, 0.895595f), l));
    float3 n = min(max(r, 0.0f) * p.white, p.peak);
    n = select(float3(0.0f), n, isfinite(n));
    nits = max(nits, max(n.r, max(n.g, n.b)));
    return float3(pq(n.r), pq(n.g), pq(n.b));
}

static float luma(float3 c) { return dot(float3(0.2627f, 0.6780f, 0.0593f), c); }
// A 10-bit code, MSB-aligned in 16 bits, as the unorm value that stores those exact bits.
static float code(float v) {
    float safe = isfinite(v) ? v : 4.0f;
    return float(ushort(clamp(rint(safe), 4.0f, 1019.0f)) << 6) / 65535.0f;
}

// One thread per 2x2 block: four luma samples and one chroma pair, filtered [1 2 1] across (left sited) and averaged
// down the two rows.
kernel void p010(texture2d<half, access::read> src [[texture(0)]],
                 texture2d<float, access::write> luma_plane [[texture(1)]],
                 texture2d<float, access::write> chroma_plane [[texture(2)]],
                 device atomic_uint* top [[buffer(0)]],
                 constant Params& p [[buffer(1)]],
                 uint2 g [[thread_position_in_grid]]) {
    if (g.x >= p.w / 2 || g.y >= p.h / 2) return;
    int x = int(g.x) * 2, y = int(g.y) * 2;
    float nits = 0.0f, spare = 0.0f;
    float3 a0 = hdr(src, x, y, p, nits), b0 = hdr(src, x + 1, y, p, nits);
    float3 a1 = hdr(src, x, y + 1, p, nits), b1 = hdr(src, x + 1, y + 1, p, nits);
    float3 l0 = hdr(src, x - 1, y, p, spare), l1 = hdr(src, x - 1, y + 1, p, spare);
    uint2 at = uint2(x, y);
    luma_plane.write(float4(code(64.0f + 876.0f * luma(a0))), at);
    luma_plane.write(float4(code(64.0f + 876.0f * luma(b0))), at + uint2(1, 0));
    luma_plane.write(float4(code(64.0f + 876.0f * luma(a1))), at + uint2(0, 1));
    luma_plane.write(float4(code(64.0f + 876.0f * luma(b1))), at + uint2(1, 1));
    float3 c = ((l0 + 2.0f * a0 + b0) + (l1 + 2.0f * a1 + b1)) / 8.0f;
    float yc = luma(c);
    float cb = code(512.0f + 896.0f * (c.b - yc) / 1.8814f), cr = code(512.0f + 896.0f * (c.r - yc) / 1.4746f);
    chroma_plane.write(float4(cb, cr, 0.0f, 0.0f), g);
    // Non-negative floats order as their bits do: one atomic per SIMD group for the frame's brightest pixel.
    float m = simd_max(nits);
    m = isfinite(m) ? max(m, 0.0f) : 0.0f;
    if (simd_is_first()) atomic_fetch_max_explicit(top, as_type<uint>(m), memory_order_relaxed);
}
"#;

#[repr(C)]
struct Params {
    w: u32,
    h: u32,
    white: f32,
    peak: f32,
}

/// The compute pass and its peak buffer, made once for a video's size.
pub struct P010 {
    queue: Retained<ProtocolObject<dyn MTLCommandQueue>>,
    pso: Retained<ProtocolObject<dyn MTLComputePipelineState>>,
    top: Mutex<Retained<ProtocolObject<dyn MTLBuffer>>>,
    w: u32,
    h: u32,
}

fn peak_word(buffer: &ProtocolObject<dyn MTLBuffer>) -> Option<NonNull<u32>> {
    if buffer.storageMode() != MTLStorageMode::Shared || buffer.length() < core::mem::size_of::<u32>() {
        return None;
    }
    // SAFETY: MTLBuffer.contents returns void*. Request the raw ABI type so a null
    // result can be rejected before constructing the binding's NonNull.
    let raw: *mut core::ffi::c_void = unsafe { objc2::msg_send![buffer, contents] };
    NonNull::new(raw.cast::<u32>()).filter(|p| p.as_ptr().is_aligned())
}

impl P010 {
    pub fn new(dev: &Dev, w: u32, h: u32) -> Result<Self, HdrError> {
        let wu = usize::try_from(w).unwrap_or(usize::MAX);
        let hu = usize::try_from(h).unwrap_or(usize::MAX);
        if !valid_dimensions(wu, hu) {
            return Err(HdrError::InvalidDimensions { w: wu, h: hu });
        }
        let lib = dev.newLibraryWithSource_options_error(&NSString::from_str(KERNEL), None).map_err(HdrError::Kernel)?;
        let f = lib.newFunctionWithName(&NSString::from_str("p010")).ok_or(HdrError::NoFunction)?;
        let pso = dev.newComputePipelineStateWithFunction_error(&f).map_err(HdrError::Pipeline)?;
        let queue = dev.newCommandQueue().ok_or(HdrError::NoQueue)?;
        let top = dev.newBufferWithLength_options(4, MTLResourceOptions::StorageModeShared).ok_or(HdrError::NoPeakBuffer)?;
        let word = peak_word(&top).ok_or(HdrError::NoPeakBuffer)?;
        // SAFETY: checked aligned, writable shared word in a new buffer with no other users.
        unsafe { word.write(0) };
        Ok(Self { queue, pso, top: Mutex::new(top), w, h })
    }

    /// Convert one rendered frame (the renderer has finished with `src`) into a pixel buffer's planes, `luma` (`R16Unorm`,
    /// `w x h`) and `chroma` (`RG16Unorm`, `w/2 x h/2`), and wait for it, so `src` can be drawn over next.
    pub fn convert(&self, src: &Tex, luma: &Tex, chroma: &Tex) -> Result<(), HdrError> {
        let sizes = [(luma.width(), luma.height()), (chroma.width(), chroma.height())];
        let w = usize::try_from(self.w).unwrap_or(usize::MAX);
        let h = usize::try_from(self.h).unwrap_or(usize::MAX);
        if !valid_dimensions(w, h) {
            return Err(HdrError::InvalidDimensions { w, h });
        }
        let actual = (src.width(), src.height());
        if actual != (w, h) {
            return Err(HdrError::SourceSize { actual, w, h });
        }
        if sizes != [(w, h), (w / 2, h / 2)] {
            let [luma, chroma] = sizes;
            return Err(HdrError::Planes { luma, chroma, w, h });
        }
        let device = self.queue.device();
        for (role, texture, expected, usage) in [
            ("source", src, PIXEL_FORMAT, MTLTextureUsage::ShaderRead),
            ("luma", luma, MTLPixelFormat::R16Unorm, MTLTextureUsage::ShaderWrite),
            ("chroma", chroma, MTLPixelFormat::RG16Unorm, MTLTextureUsage::ShaderWrite),
        ] {
            if Retained::as_ptr(&texture.device()) != Retained::as_ptr(&device) {
                return Err(HdrError::InvalidTexture { role, reason: "belongs to a different Metal device" });
            }
            if texture.textureType() != MTLTextureType::Type2D {
                return Err(HdrError::InvalidTexture { role, reason: "must be 2D" });
            }
            if texture.isFramebufferOnly() {
                return Err(HdrError::InvalidTexture { role, reason: "is framebuffer-only" });
            }
            let actual = texture.pixelFormat();
            if actual != expected {
                return Err(HdrError::TextureFormat { role, actual, expected });
            }
            let flags = texture.usage();
            if !flags.is_empty() && !flags.contains(usage) {
                let reason = if usage == MTLTextureUsage::ShaderRead { "requires ShaderRead usage" } else { "requires ShaderWrite usage" };
                return Err(HdrError::InvalidTexture { role, reason });
            }
        }
        let tg = self.pso.threadExecutionWidth();
        let limit = self.pso.maxTotalThreadsPerThreadgroup();
        if tg == 0 || tg > limit {
            return Err(HdrError::InvalidThreadgroup { width: tg, limit });
        }
        // Serialize all GPU writes and CPU reads through completion, including calls
        // from different threads sharing this P010. Poison prevents reuse after unwind.
        let top = self.top.lock().map_err(|why| HdrError::PeakLock(why.to_string()))?;
        let cmd = self.queue.commandBuffer().ok_or(HdrError::NoCommandBuffer)?;
        let enc = cmd.computeCommandEncoder().ok_or(HdrError::NoComputeEncoder)?;
        let p = Params { w: self.w, h: self.h, white: WHITE_NITS, peak: PEAK_NITS };
        enc.setComputePipelineState(&self.pso);
        // SAFETY: indices match the kernel's bindings; Params is repr(C) and matches its struct; the textures are borrowed
        // and the peak buffer owned by self, all outliving the command buffer (we wait on it below); the planes were
        // checked to be the sizes the kernel writes.
        unsafe {
            enc.setTexture_atIndex(Some(src), 0);
            enc.setTexture_atIndex(Some(luma), 1);
            enc.setTexture_atIndex(Some(chroma), 2);
            enc.setBuffer_offset_atIndex(Some(&**top), 0, 0);
            enc.setBytes_length_atIndex(
                NonNull::from(&p).cast(),
                core::mem::size_of::<Params>(),
                1,
            );
        }
        enc.dispatchThreads_threadsPerThreadgroup(
            MTLSize { width: w / 2, height: h / 2, depth: 1 },
            MTLSize { width: tg, height: limit / tg, depth: 1 },
        );
        enc.endEncoding();
        cmd.commit();
        cmd.waitUntilCompleted();
        if let Some(e) = cmd.error() {
            return Err(HdrError::Pass(e));
        }
        let status = cmd.status();
        if status != MTLCommandBufferStatus::Completed {
            return Err(HdrError::Incomplete { status: status.0 });
        }
        Ok(())
    }

    /// The brightest pixel of every frame so far, nits (after the clip).
    /// Returns NaN if the pass was interrupted or its shared buffer is unavailable.
    pub fn peak_nits(&self) -> f32 {
        let Ok(top) = self.top.lock() else { return f32::NAN };
        let Some(word) = peak_word(&top) else { return f32::NAN };
        // SAFETY: aligned word initialized in new, kept live and excluded from every
        // GPU dispatch by the guard until this read completes.
        f32::from_bits(unsafe { word.read() })
    }
}
