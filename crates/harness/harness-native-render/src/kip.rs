//! Kip's Metal pass (copied from den-native's src/mascot/gpu.rs): each Kip's picture rendered off screen at its own
//! device pixels (4x MSAA with depth, both memoryless on Apple GPUs, resolved into a half-float texture), then set into
//! the frame by a composite quad over its contact shadow (`harness-native-shaders::mascot`). harness-native-kip says what to draw.
//!
//! A picture renders again only when its uniforms change (its pose, its look, its size), so a still Kip costs one quad a
//! frame and nothing when nothing else draws. The renders go in a command buffer of their own on the frame's queue,
//! committed just before the frame's, so the frame samples them finished (Metal orders tracked textures on one queue).
use crate::gpu::{Buf, Dev, PIXEL_FORMAT, Pso, ShaderError, ShaderWhy, TEXTURE_EDGE, Tex, entry, library, slot_index, texture_2d};
use crate::pack::Frame;
use harness_native_kip::MascotQuad;
use harness_native_kip::model::Vertex;
use bytemuck::{Pod, Zeroable};
use harness_native_shaders::mascot as shaders;
use objc2::rc::Retained;
use objc2::runtime::ProtocolObject;
use objc2_metal::*;
use std::collections::HashMap;
use core::ptr::NonNull;

/// Samples a pixel of the picture takes.
const SAMPLES: usize = 4;
/// Frames a mascot may go undrawn before its picture is let go.
const FORGET: u64 = 300;

/// `MascotQuad` in `harness-native-shaders::mascot`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Pod, Zeroable)]
pub(crate) struct QuadParams {
    pub(crate) rect: [f32; 4],
    pub(crate) shape: [f32; 4],
    pub(crate) color: [f32; 4],
}

struct Picture {
    tex: Tex,
    msaa: Tex,
    depth: Tex,
    /// What it holds, once rendered.
    shown: Option<(u64, harness_native_kip::Uniforms)>,
    seen: u64,
}

/// Every Kip's picture, its pipelines and the meshes they draw.
pub struct Mascots {
    dev: Dev,
    mesh: Pso,
    composite: Pso,
    depth: Retained<ProtocolObject<dyn MTLDepthStencilState>>,
    sampler: Retained<ProtocolObject<dyn MTLSamplerState>>,
    memoryless: bool,
    meshes: HashMap<u64, (Buf, usize)>,
    pictures: HashMap<u64, Picture>,
    serial: u64,
}

fn bytes<T: Pod>(v: &T) -> (NonNull<core::ffi::c_void>, usize) {
    const {
        assert!(core::mem::size_of::<T>() > 0 && core::mem::size_of::<T>() <= 4096, "Metal inline uniform size");
    }
    (NonNull::from(v).cast(), core::mem::size_of::<T>())
}

impl Mascots {
    /// Kip's pipelines on `dev`, emitted from `harness-native-shaders::mascot` and compiled by Metal.
    ///
    /// # Errors
    /// MSL emission failure, MSL that Metal does not compile, an entry missing from it, or a pipeline Metal does not make ([`ShaderError`]).
    pub fn new(dev: &Dev, scratch: blaze_own::Alloc<'_>) -> Result<Self, ShaderError> {
        const SHADER: &str = "mascot";
        if !dev.supportsTextureSampleCount(SAMPLES) {
            return Err(ShaderError { shader: SHADER, why: ShaderWhy::Resource("mascot 4x MSAA") });
        }
        let mut msl = blaze_own::String::new_in(scratch);
        harness_native_shaders::emit_msl(&shaders::MODULE, &mut msl)
            .map_err(|core::fmt::Error| ShaderError { shader: SHADER, why: ShaderWhy::Emit })?;
        let lib = library(dev, SHADER, msl.as_str())?;
        let made = |desc: &MTLRenderPipelineDescriptor, vs: &'static str, fs: &'static str| {
            dev.newRenderPipelineStateWithDescriptor_error(desc)
                .map_err(|error| ShaderError { shader: SHADER, why: ShaderWhy::Pipeline { vs, fs, error } })
        };

        let desc = MTLRenderPipelineDescriptor::new();
        // Bound first: `Some(&entry(..)?)` is refused, since `&`'s expected `ProtocolObject` reaches the `?` match's arm.
        let (vs_fn, fs_fn) = (entry(&lib, SHADER, "mascot_vs")?, entry(&lib, SHADER, "mascot_fs")?);
        desc.setVertexFunction(Some(&vs_fn));
        desc.setFragmentFunction(Some(&fs_fn));
        desc.setRasterSampleCount(SAMPLES);
        desc.setDepthAttachmentPixelFormat(MTLPixelFormat::Depth32Float);
        // SAFETY: attachment 0 always exists.
        unsafe { desc.colorAttachments().objectAtIndexedSubscript(0) }.setPixelFormat(PIXEL_FORMAT);
        let mesh = made(&desc, "mascot_vs", "mascot_fs")?;

        let desc = MTLRenderPipelineDescriptor::new();
        let (vs_fn, fs_fn) = (entry(&lib, SHADER, "mascot_quad_vs")?, entry(&lib, SHADER, "mascot_quad_fs")?);
        desc.setVertexFunction(Some(&vs_fn));
        desc.setFragmentFunction(Some(&fs_fn));
        // SAFETY: attachment 0 always exists.
        let att = unsafe { desc.colorAttachments().objectAtIndexedSubscript(0) };
        att.setPixelFormat(PIXEL_FORMAT);
        att.setBlendingEnabled(true);
        att.setSourceRGBBlendFactor(MTLBlendFactor::One);
        att.setSourceAlphaBlendFactor(MTLBlendFactor::One);
        att.setDestinationRGBBlendFactor(MTLBlendFactor::OneMinusSourceAlpha);
        att.setDestinationAlphaBlendFactor(MTLBlendFactor::OneMinusSourceAlpha);
        let composite = made(&desc, "mascot_quad_vs", "mascot_quad_fs")?;

        let dd = MTLDepthStencilDescriptor::new();
        dd.setDepthCompareFunction(MTLCompareFunction::Less);
        dd.setDepthWriteEnabled(true);
        let depth = dev.newDepthStencilStateWithDescriptor(&dd)
            .ok_or(ShaderError { shader: SHADER, why: ShaderWhy::Resource("mascot depth state") })?;

        let sd = MTLSamplerDescriptor::new();
        sd.setMinFilter(MTLSamplerMinMagFilter::Linear);
        sd.setMagFilter(MTLSamplerMinMagFilter::Linear);
        sd.setSAddressMode(MTLSamplerAddressMode::ClampToEdge);
        sd.setTAddressMode(MTLSamplerAddressMode::ClampToEdge);
        let sampler = dev.newSamplerStateWithDescriptor(&sd)
            .ok_or(ShaderError { shader: SHADER, why: ShaderWhy::Resource("mascot sampler") })?;
        let memoryless = dev.supportsFamily(MTLGPUFamily::Apple1);
        Ok(Self { dev: dev.clone(), mesh, composite, depth, sampler, memoryless, meshes: HashMap::new(), pictures: HashMap::new(), serial: 0 })
    }

    fn texture(&self, format: MTLPixelFormat, (w, h): (usize, usize), samples: usize) -> Option<Tex> {
        if !TEXTURE_EDGE.contains(&w) || !TEXTURE_EDGE.contains(&h) {
            return None;
        }
        let d = texture_2d(format, w, h);
        if samples > 1 {
            d.setTextureType(MTLTextureType::Type2DMultisample);
            if !self.dev.supportsTextureSampleCount(samples) {
                return None;
            }
            // SAFETY: this multisample texture uses a device-supported count.
            unsafe { d.setSampleCount(samples) };
            d.setUsage(MTLTextureUsage::RenderTarget);
            d.setStorageMode(if self.memoryless { MTLStorageMode::Memoryless } else { MTLStorageMode::Private });
        } else {
            d.setUsage(MTLTextureUsage::RenderTarget | MTLTextureUsage::ShaderRead);
            d.setStorageMode(MTLStorageMode::Private);
        }
        self.dev.newTextureWithDescriptor(&d)
    }

    fn mesh_of(&mut self, q: &MascotQuad) -> Option<(Buf, usize)> {
        if let Some(m) = self.meshes.get(&q.mesh_key) {
            return Some(m.clone());
        }
        let bytes: &[u8] = bytemuck::cast_slice::<Vertex, u8>(&q.mesh);
        if bytes.is_empty() || bytes.len() > self.dev.maxBufferLength() || u32::try_from(q.mesh.len()).is_err() {
            return None;
        }
        // SAFETY: Metal copies the nonempty Pod slice synchronously, within the device limit.
        let buf = unsafe {
            self.dev.newBufferWithBytes_length_options(
                NonNull::from(bytes).cast(), bytes.len(), MTLResourceOptions::StorageModeShared,
            )
        }?;
        if buf.length() < bytes.len() {
            return None;
        }
        self.meshes.insert(q.mesh_key, (buf.clone(), q.mesh.len()));
        Some((buf, q.mesh.len()))
    }

    /// Before a frame that draws `quads`: render each picture whose uniforms changed, in a command buffer of its own on
    /// `queue` committed now (before the frame's).
    pub fn prepare(&mut self, queue: &ProtocolObject<dyn MTLCommandQueue>, quads: &[MascotQuad]) {
        self.serial = self.serial.wrapping_add(1);
        let serial = self.serial;
        let mut cmd = None;
        for q in quads {
            let [Ok(width), Ok(height)] = q.pixels.map(usize::try_from) else { continue };
            let size = (width, height);
            let fits = self.pictures.get(&q.id).is_some_and(|p| (p.tex.width(), p.tex.height()) == size);
            if !fits {
                let (Some(tex), Some(msaa), Some(depth)) = (self.texture(PIXEL_FORMAT, size, 1), self.texture(PIXEL_FORMAT, size, SAMPLES), self.texture(MTLPixelFormat::Depth32Float, size, SAMPLES))
                else {
                    continue;
                };
                self.pictures.insert(q.id, Picture { tex, msaa, depth, shown: None, seen: serial });
            }
            let Some(p) = self.pictures.get_mut(&q.id) else { continue };
            p.seen = serial;
            let requested = (q.mesh_key, q.uniforms);
            if p.shown.as_ref() == Some(&requested) {
                continue;
            }
            let Some((verts, count)) = self.mesh_of(q) else { continue };
            let Some(p) = self.pictures.get_mut(&q.id) else { continue };
            if cmd.is_none() {
                cmd = queue.commandBuffer();
            }
            let Some(cb) = &cmd else { return };
            let pass = MTLRenderPassDescriptor::new();
            // SAFETY: attachment 0 always exists.
            let ca = unsafe { pass.colorAttachments().objectAtIndexedSubscript(0) };
            ca.setTexture(Some(&p.msaa));
            ca.setResolveTexture(Some(&p.tex));
            ca.setLoadAction(MTLLoadAction::Clear);
            ca.setClearColor(MTLClearColor { red: 0.0, green: 0.0, blue: 0.0, alpha: 0.0 });
            ca.setStoreAction(MTLStoreAction::MultisampleResolve);
            let da = pass.depthAttachment();
            da.setTexture(Some(&p.depth));
            da.setLoadAction(MTLLoadAction::Clear);
            da.setClearDepth(1.0);
            da.setStoreAction(MTLStoreAction::DontCare);
            let Some(enc) = cb.renderCommandEncoderWithDescriptor(&pass) else { continue };
            enc.setRenderPipelineState(&self.mesh);
            enc.setDepthStencilState(Some(&self.depth));
            let (ptr, len) = bytes(&q.uniforms);
            // SAFETY: live bytes (under 4 KB), copied by setBytes; the mesh buffer is live and holds `count` vertices.
            unsafe {
                enc.setVertexBytes_length_atIndex(ptr, len, slot_index(shaders::mascot_vs::mf.index));
                enc.setFragmentBytes_length_atIndex(ptr, len, slot_index(shaders::mascot_fs::mf.index));
                enc.setVertexBuffer_offset_atIndex(Some(&verts), 0, slot_index(shaders::mascot_vs::verts.index));
                enc.drawPrimitives_vertexStart_vertexCount(MTLPrimitiveType::Triangle, 0, count);
            }
            enc.endEncoding();
            p.shown = Some(requested);
        }
        self.pictures.retain(|_, p| serial.wrapping_sub(p.seen) < FORGET);
        if let Some(cb) = cmd {
            cb.commit();
        }
    }

    /// Draw `quads` into the pass `enc` is encoding: each mascot's shadow, then its picture.
    pub fn draw(&self, enc: &ProtocolObject<dyn MTLRenderCommandEncoder>, frame: &Frame, quads: &[MascotQuad]) {
        let mut bound = false;
        for q in quads {
            // A failed resize, upload or render can leave the previous picture in this slot.
            let Some(p) = self.pictures.get(&q.id) else { continue };
            if p.shown.as_ref() != Some(&(q.mesh_key, q.uniforms))
                || [p.tex.width(), p.tex.height()].map(u32::try_from) != q.pixels.map(Ok)
            {
                continue;
            }
            if !bound {
                enc.setRenderPipelineState(&self.composite);
                let (ptr, len) = bytes(frame);
                // SAFETY: live bytes, copied by setBytes; a live sampler at a slot the shader declares.
                unsafe {
                    enc.setVertexBytes_length_atIndex(ptr, len, slot_index(shaders::mascot_quad_vs::frame.index));
                    enc.setFragmentSamplerState_atIndex(Some(&self.sampler), slot_index(shaders::mascot_quad_fs::smp.index));
                }
                bound = true;
            }
            let shadow = QuadParams { rect: q.shadow, shape: [q.alpha, 1.0, 0.0, 0.0], color: q.shadow_color };
            let picture = QuadParams { rect: q.rect, shape: [q.alpha, 0.0, 0.0, 0.0], color: [0.0; 4] };
            for params in [shadow, picture] {
                let (ptr, len) = bytes(&params);
                // SAFETY: live bytes, copied by setBytes; a live texture at a slot the shader declares; one quad.
                unsafe {
                    enc.setVertexBytes_length_atIndex(ptr, len, slot_index(shaders::mascot_quad_vs::quad.index));
                    enc.setFragmentBytes_length_atIndex(ptr, len, slot_index(shaders::mascot_quad_fs::quad.index));
                    enc.setFragmentTexture_atIndex(Some(&p.tex), slot_index(shaders::mascot_quad_fs::src.index));
                    enc.drawPrimitives_vertexStart_vertexCount(MTLPrimitiveType::TriangleStrip, 0, 4);
                }
            }
        }
    }
}
