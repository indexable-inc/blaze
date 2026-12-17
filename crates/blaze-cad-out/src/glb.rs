//! A binary glTF 2.0 writer (Khronos, "glTF 2.0 Specification", 2021, section 4.4 for the GLB
//! container), from first principles.
//!
//! # The container
//!
//! A 12-byte header (`glTF`, version 2, the whole length), then a JSON chunk (its length, `JSON`,
//! the text padded with spaces to a multiple of 4), then, when any mesh is written, a BIN chunk
//! (its length, `BIN\0`, the data). Every length is little-endian `u32`, so a `.glb` is at most
//! `u32::MAX` bytes ([`Limits::most_glb_bytes`]).
//!
//! # The BIN chunk
//!
//! One buffer. Each accessor has its own buffer view, and every view starts on a 4-byte
//! boundary (zeros between), so every element of every vertex attribute is 4-byte aligned as
//! the specification asks (3.6.2.4) and every offset is a multiple of its component's size. The
//! buffer's `byteLength` is the chunk's, a multiple of 4. A part's mesh is one glTF mesh: one
//! `POSITION` and one `NORMAL` accessor shared by one primitive per role, each with its own
//! indices (`u16` when the mesh has at most 65,535 vertices, so 65,535, the restart value glTF
//! forbids, never occurs; `u32` otherwise) and the role's material.
//!
//! # Float and quantized
//!
//! [`Encoding::Float`]: positions and unit normals as `f32` `VEC3`, `POSITION` with its exact
//! `min` and `max`. [`Encoding::Quantized`] (`KHR_mesh_quantization`, in `extensionsRequired`):
//! positions as `u16` `VEC3` (stride 8) on a grid over the PART's box (its mesh, levels of detail
//! and collider hulls together, so they share one transform), with blaze-cad-mesh's stated
//! round-trip bound; normals as normalized `i8` (stride 4) or `i16` (stride 8) `VEC3`. The
//! dequantization `p = offset + q · scale` is the transform of a child node `<name>.mesh` that
//! carries the mesh (so the part's own children are not scaled with it), and is also written in
//! the part's `extras.dequantize` for its levels of detail and hulls, which no node draws. A
//! renderer turns normals by the inverse transpose of that scale, so each stored normal is the
//! unit vector along `scale ⊙ n` (an axis of zero extent gets scale 1: its `q` is 0, so the
//! position does not change, and the normal is turned by nothing there). Tangents transform
//! as directions, so their stored xyz is along the tangent divided by the same scale.
//!
//! # A part's node
//!
//! `name`; `children` (its `.mesh` node first, then its child parts in scene order);
//! `translation`, `rotation` and `scale` where not the identity's; `mesh` (float encoding); and
//! `extras`: `name`, `roles` (the material names its mesh uses, in role order), `mass`,
//! `centre`, `inertia` (rows), `joint` (`name`, `kind`, `axis`, `lower`, `upper`), `collider`
//! (`kind`: `box` with `centre` and `half`, `sphere` with `centre` and `radius`, `hulls` with the
//! `meshes` indices, or `mesh` with the part's own), `lod` (each level's `mesh` index, `error`
//! and `switch_distance`; levels of detail are written as EXTRAS, not `MSFT_lod`: blaze's switch
//! is a distance with a stated error, MSFT_lod's is a screen coverage, and a viewer that ignores
//! extras still draws the full mesh), and `dequantize` when quantized. Absent facts are left
//! out, never written as zero.
//!
//! # Materials
//!
//! One per role, in role order: `pbrMetallicRoughness` (`baseColorFactor`, `metallicFactor`,
//! `roughnessFactor`), `emissiveFactor` where not black, `alphaMode: BLEND` where alpha is below
//! 1, `doubleSided` where asked, and in `extensions` `KHR_materials_clearcoat`
//! (`clearcoatFactor`, `clearcoatRoughnessFactor`) and `KHR_materials_emissive_strength`
//! (`emissiveStrength`), each listed in `extensionsUsed` (not required: a viewer without them
//! draws the base material).
//!
//! # Determinism
//!
//! Keys in the fixed order above; arrays in scene, role and triangle order; numbers by the
//! crate's emitter; nothing else read. Two calls on one scene give equal bytes.

#![blaze::sans_io]

use blaze_cad_mesh::geom::{Aabb, P3, narrow, plus_zero, plus_zeros, round_even, unit, wide};
use blaze_cad_mesh::{Columns, Dequantize, MaterialRole, MeshView, QuantError, QuantOpts, ShapeError, Within, quantize_positions};
use blaze_int::{Int, idx};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, DropWith, cap};
use blaze_text::Put;
use blaze_units::Length;

use crate::Limits;
use crate::json::{Json, JsonFault};
use crate::plant::GlbPlant;
use crate::png::{Image as PngImage, PngKind, PngOpts, SIGNATURE as PNG_SIGNATURE, png_planted as encode_png};
use crate::scene::{
    Children, Collider, ImageData, ImageId, Material, MaterialTextures, Matrix, Part, Scene, TexturePack, TextureRef, Transform, Up, turn,
    turn_extent, turn_rotation, turn_tensor,
};
use crate::sink::Bytes;

/// The `asset.generator` written.
pub const GENERATOR: &str = "blaze-cad-out 1";

pub(super) const FLOAT: u64 = 5126;
pub(super) const UNSIGNED_BYTE: u64 = 5121;
pub(super) const BYTE: u64 = 5120;
pub(super) const SHORT: u64 = 5122;
pub(super) const UNSIGNED_SHORT: u64 = 5123;
pub(super) const UNSIGNED_INT: u64 = 5125;
const ARRAY_BUFFER: u64 = 34962;
const ELEMENT_ARRAY_BUFFER: u64 = 34963;
const MAG_LINEAR: u64 = 9729;
const MIN_LINEAR_MIPMAP_LINEAR: u64 = 9987;
const WRAP_REPEAT: u64 = 10497;

/// How many bits each quantized normal component has.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NormalBits {
    Eight,
    Sixteen,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Encoding {
    Float,
    /// `KHR_mesh_quantization` (module documentation).
    Quantized { normals: NormalBits },
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct GlbOpts<'a, 's> {
    pub encoding: Encoding,
    pub up: Up,
    pub limits: Limits,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// A part's field that a refusal names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Field {
    Translation,
    Rotation,
    Scale,
    Mass,
    Centre,
    Inertia,
    JointAxis,
    JointLimits,
    ColliderCentre,
    ColliderSize,
    LodError,
    LodSwitchDistance,
    /// A matrix transform that is not finite or is singular.
    Matrix,
}

/// A material's field that a refusal names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MaterialField {
    BaseColour,
    Metallic,
    Roughness,
    Emissive,
    EmissiveStrength,
    Clearcoat,
    ClearcoatRoughness,
    NormalScale,
    Anisotropy,
    Sheen,
    Transmission,
    OcclusionStrength,
}

/// Which of a part's meshes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MeshSlot {
    Main,
    /// Level `k`, from 1 (level 0 is the main mesh).
    Lod(u32),
    /// Collider hull `k`, from 0.
    Hull(u32),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum GlbError {
    TooManyParts { parts: usize, most: u32 },
    /// A parent that is not an earlier part.
    ParentOrder { part: u32, parent: u32 },
    /// A number that is NaN or infinite, or out of its range (a negative mass, size or
    /// distance, a joint's lower limit above its upper, a zero scale).
    BadValue { part: u32, field: Field },
    /// A rotation more than `2^-20` from unit length.
    NotUnitRotation { part: u32, length: f64 },
    /// A triangle's role past the scene's materials.
    UnknownRole { part: u32, mesh: MeshSlot, role: MaterialRole },
    /// A material factor that is not finite or outside its range.
    BadMaterial { material: u32, field: MaterialField },
    /// More `material_textures` entries than `scene.materials`.
    TooManyMaterialTextures { got: usize, materials: usize },
    /// An embedded image slice does not start with the 8-byte PNG signature.
    InvalidPngImage { image: u32 },
    InvalidJpegImage { image: u32 },
    EncodePng { image: u32, error: crate::png::PngError },
    /// A material texture index past `textures.png_images`.
    UnknownTexture { material: u32, index: u32, count: usize },
    /// A material `pbr_textures` image id past `scene.images`.
    UnknownImage { material: u32, image: ImageId },
    EmptyMesh { part: u32, mesh: MeshSlot },
    /// A vertex normal of no direction.
    ZeroNormal { part: u32, mesh: MeshSlot, vertex: u32 },
    /// A vertex UV coordinate that is not finite.
    BadUv { part: u32, mesh: MeshSlot, vertex: u32 },
    /// A vertex tangent whose `xyz` is zero/non-finite or whose handedness `w` is not `±1`.
    BadTangent { part: u32, mesh: MeshSlot, vertex: u32 },
    Quant { part: u32, mesh: MeshSlot, error: QuantError },
    /// The positions-only view quantization reads was refused (a bug: it is built from a
    /// mesh already shape-checked).
    Shape { part: u32, mesh: MeshSlot, error: ShapeError },
    TooLarge { bytes: u64, most: u64 },
    /// The emitter's fault (a bug in this module).
    Json(JsonFault),
    Alloc(AllocFailure),
}

impl From<AllocFailure> for GlbError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// `scene` as one `.glb`, in `opts.alloc`.
pub fn glb<'a>(scene: &Scene<'_>, opts: GlbOpts<'a, '_>) -> Result<cap::Vec<u8>, GlbError> {
    glb_textured_with_alpha(scene, &TexturePack::EMPTY, opts, &[])
}

/// `scene` with embedded PNG textures and per-material texture bindings as one `.glb`, in `opts.alloc`.
pub fn glb_textured<'a>(
    scene: &Scene<'_>,
    textures: &TexturePack<'_>,
    opts: GlbOpts<'a, '_>,
) -> Result<cap::Vec<u8>, GlbError> {
    glb_textured_planted(scene, textures, opts, NoPlant)
}

#[derive(Clone, Copy)]
struct ViewRec {
    offset: u32,
    length: u32,
    /// 0 for tightly packed (no `byteStride` written).
    stride: u32,
    target: Option<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AccType {
    Scalar,
    Vec2,
    Vec3,
    Vec4,
}

impl AccType {
    fn name(self) -> &'static str {
        match self {
            AccType::Scalar => "SCALAR",
            AccType::Vec2 => "VEC2",
            AccType::Vec3 => "VEC3",
            AccType::Vec4 => "VEC4",
        }
    }
}

#[derive(Clone, Copy)]
enum Bounds {
    None,
    F32 { min: P3, max: P3 },
    U16 { min: [u16; 3], max: [u16; 3] },
}

#[derive(Clone, Copy)]
enum Attribute {
    Position(Bounds),
    Normal(Option<NormalBits>),
    Texcoord,
    Tangent,
    Color,
}

#[derive(Clone, Copy)]
struct AccRec {
    view: u32,
    component: u64,
    normalized: bool,
    count: u32,
    kind: AccType,
    bounds: Bounds,
}

#[derive(Clone, Copy)]
struct PrimRec {
    indices: u32,
    material: Option<u32>,
}

#[derive(Clone, Copy)]
struct MeshRec {
    part: u32,
    slot: MeshSlot,
    position: u32,
    normal: u32,
    texcoord: Option<u32>,
    tangent: Option<u32>,
    color: Option<u32>,
    prims: (u32, u32),
}

#[derive(Clone, Copy)]
struct PartRec {
    main: Option<u32>,
    lods: (u32, u32),
    hulls: (u32, u32),
    /// The dequantization offset and the scale the node carries (zero axes as 1).
    dequant: Option<(P3, P3)>,
}

/// `n` as a 32-bit count, or the file is too large.
fn count32(n: usize) -> Result<u32, GlbError> {
    crate::checked_int(n, GlbError::TooLarge { bytes: n.widen_to(), most: u64::from(u32::MAX) })
}

/// The BIN chunk as it is laid out, with the views, accessors, primitives and meshes in it.
#[blaze::linear]
struct Bin<'s, P> {
    bytes: cap::Vec<u8>,
    most: u64,
    views: cap::Vec<ViewRec>,
    accs: cap::Vec<AccRec>,
    prims: cap::Vec<PrimRec>,
    meshes: cap::Vec<MeshRec>,
    scratch: Alloc<'s>,
    plant: P,
    /// Which planted bug has fired (each fires once): misaligned view, accessor past view,
    /// wrong min/max.
    misaligned: bool,
    past_view: bool,
    wrong_bounds: bool,
}

impl<P> DropWith<Alloc<'_>> for Bin<'_, P> {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.bytes.drop_with(alloc);
        self.views.drop_with(alloc);
        self.accs.drop_with(alloc);
        self.prims.drop_with(alloc);
        self.meshes.drop_with(alloc);
    }
}

impl<'s, P: Planted<GlbPlant>> Bin<'s, P> {
    // Container header, JSON and BIN headers, then at least the BIN payload.
    fn check_space(&self, additional: u64) -> Result<(), GlbError> {
        let bytes = 28 + self.bytes.len().widen_to::<u64>() + additional;
        if bytes > self.most {
            return Err(GlbError::TooLarge { bytes, most: self.most });
        }
        Ok(())
    }

    fn put(&mut self, bytes: &[u8]) -> Result<(), GlbError> {
        self.check_space(bytes.len().widen_to())?;
        with alloc = self.scratch { self.bytes.try_extend_from_slice(bytes)? };
        Ok(())
    }

    fn pad(&mut self) -> Result<(), GlbError> {
        while self.bytes.len() % 4 != 0 {
            self.put(&[0])?;
        }
        Ok(())
    }

    fn begin_view(&mut self) -> Result<u32, GlbError> {
        self.pad()?;
        if self.plant.has(GlbPlant::MisalignView) && !self.misaligned {
            self.misaligned = true;
            self.put(&[0])?;
        }
        count32(self.bytes.len())
    }

    fn end_view(&mut self, start: u32, stride: u32, target: Option<u64>) -> Result<u32, GlbError> {
        let end = count32(self.bytes.len())?;
        with alloc = self.scratch {
            self.views.try_push(ViewRec { offset: start, length: end - start, stride, target })
                .map_err(|r| r.why)?;
        };
        self.pad()?;
        count32(self.views.len() - 1)
    }

    fn accessor(&mut self, mut acc: AccRec) -> Result<u32, GlbError> {
        if self.plant.has(GlbPlant::AccessorPastView) && !self.past_view {
            self.past_view = true;
            acc.count = acc.count.saturating_add(1);
        }
        with alloc = self.scratch { self.accs.try_push(acc).map_err(|r| r.why)? };
        count32(self.accs.len() - 1)
    }

    fn end_attribute(&mut self, start: u32, count: u32, attr: Attribute) -> Result<u32, GlbError> {
        use AccType::{Vec2, Vec3, Vec4};
        let (stride, component, kind) = match attr {
            Attribute::Position(Bounds::U16 { .. }) => (8, UNSIGNED_SHORT, Vec3),
            Attribute::Position(Bounds::F32 { .. } | Bounds::None) | Attribute::Normal(None) => (0, FLOAT, Vec3),
            Attribute::Normal(Some(NormalBits::Eight)) => (4, BYTE, Vec3),
            Attribute::Normal(Some(NormalBits::Sixteen)) => (8, SHORT, Vec3),
            Attribute::Texcoord => (0, FLOAT, Vec2),
            Attribute::Tangent => (0, FLOAT, Vec4),
            Attribute::Color => (0, UNSIGNED_BYTE, Vec4),
        };
        let view = self.end_view(start, stride, Some(ARRAY_BUFFER))?;
        let bounds = match attr {
            Attribute::Position(b) => self.position_bounds(b),
            Attribute::Normal(_) | Attribute::Texcoord | Attribute::Tangent | Attribute::Color => Bounds::None,
        };
        let normalized = matches!(attr, Attribute::Normal(Some(_)) | Attribute::Color);
        self.accessor(AccRec { view, component, normalized, count, kind, bounds })
    }

    fn position_bounds(&mut self, bounds: Bounds) -> Bounds {
        if !self.plant.has(GlbPlant::WrongMinMax) || self.wrong_bounds {
            return bounds;
        }
        self.wrong_bounds = true;
        match bounds {
            Bounds::F32 { min, mut max } => {
                let [first, ..] = &mut max;
                let [value, ..] = min;
                *first = value;
                Bounds::F32 { min, max }
            }
            Bounds::U16 { min, mut max } => {
                let [first, ..] = &mut max;
                let [value, ..] = min;
                *first = value;
                Bounds::U16 { min, max }
            }
            Bounds::None => Bounds::None,
        }
    }
}

/// A position or normal in glTF's frame, `-0` made `+0` (exact: a signed permutation).
fn turn_p3(p: P3, up: Up) -> P3 {
    let [x, y, z] = p;
    plus_zeros(match up {
        Up::Y => p,
        Up::Z => [x, z, -y],
    })
}

/// What [`put_mesh`] needs beyond the mesh.
struct MeshCtx<'m> {
    part: u32,
    slot: MeshSlot,
    up: Up,
    encoding: Encoding,
    /// The part's box in glTF's frame, when quantized.
    within: Option<Aabb>,
    /// The scene's materials, for a mesh drawn with them; `None` for a collider hull.
    materials: Option<&'m [Material<'m>]>,
}

/// `view` laid into the BIN chunk as one glTF mesh; its index and, when quantized, the
/// dequantization.
fn put_mesh<P: Planted<GlbPlant>>(
    bin: &mut Bin<'_, P>,
    view: &MeshView<'_>,
    ctx: &MeshCtx<'_>,
) -> Result<(u32, Option<Dequantize>), GlbError> {
    let (part, slot) = (ctx.part, ctx.slot);
    let s = bin.scratch;
    if view.triangle_count() == 0 {
        return Err(GlbError::EmptyMesh { part, mesh: slot });
    }
    let nv = view.vertex_count();
    // Reject impossible meshes before allocating scratch columns.
    let vertex_bytes: u64 = match ctx.encoding {
        Encoding::Float => 24,
        Encoding::Quantized { normals: NormalBits::Eight } => 12,
        Encoding::Quantized { normals: NormalBits::Sixteen } => 16,
    };
    let triangle_bytes: u64 = if nv > 65_535 { 12 } else { 6 };
    bin.check_space(u64::from(nv) * vertex_bytes + u64::from(view.triangle_count()) * triangle_bytes)?;
    let mut positions = crate::work_vec::<P3>(view.positions().len(), s)?;
    for &p in view.positions() {
        with alloc = s { positions.try_push(turn_p3(p, ctx.up)).map_err(|r| r.why)? };
    }
    let mut units = crate::work_vec::<[f64; 3]>(view.normals().len(), s)?;
    for (v, &n) in view.normals().iter().enumerate() {
        let Some(u) = unit(wide(turn_p3(n, ctx.up))) else {
            return Err(GlbError::ZeroNormal { part, mesh: slot, vertex: count32(v)? });
        };
        with alloc = s { units.try_push(u).map_err(|r| r.why)? };
    }
    let (position, normal, dequant) = match ctx.encoding {
        Encoding::Float => {
            let start = bin.begin_view()?;
            let mut b = Aabb::EMPTY;
            for p in positions.iter() {
                b.include(*p);
                for x in p {
                    bin.put(&x.to_le_bytes())?;
                }
            }
            let bounds = Bounds::F32 { min: b.min, max: b.max };
            let position = bin.end_attribute(start, nv, Attribute::Position(bounds))?;
            let start = bin.begin_view()?;
            for &u in units.iter() {
                for x in plus_zeros(narrow(u)) {
                    bin.put(&x.to_le_bytes())?;
                }
            }
            let normal = bin.end_attribute(start, nv, Attribute::Normal(None))?;
            (position, normal, None)
        }
        Encoding::Quantized { normals } => {
            // Quantization reads positions alone; a view needs a normals column of the same
            // length, and the positions serve.
            let qview = MeshView::new(Columns {
                positions: &positions,
                normals: &positions,
                tangents: &[],
                uvs: &[],
                colours: &[],
                triangles: &[],
                parts: &[],
                roles: &[],
                creases: &[],
            })
            .map_err(|error| GlbError::Shape { part, mesh: slot, error })?;
            let within = match ctx.within {
                Some(b) => Within::Box(b),
                None => Within::OwnBounds,
            };
            let q = quantize_positions(&qview, QuantOpts { within, alloc: s })
                .map_err(|error| GlbError::Quant { part, mesh: slot, error })?;
            let q = crate::guard(q, s);
            let start = bin.begin_view()?;
            let (mut lo, mut hi) = ([u16::MAX; 3], [0u16; 3]);
            for code in q.values.iter() {
                for ((low, high), &value) in lo.iter_mut().zip(&mut hi).zip(code) {
                    *low = (*low).min(value);
                    *high = (*high).max(value);
                    bin.put(&value.to_le_bytes())?;
                }
                bin.put(&[0, 0])?;
            }
            let bounds = Bounds::U16 { min: lo, max: hi };
            let position = bin.end_attribute(start, nv, Attribute::Position(bounds))?;
            let [sx, sy, sz] = wide(node_scale(q.dequantize));
            let start = bin.begin_view()?;
            for (v, &[x, y, z]) in units.iter().enumerate() {
                let Some(w) = unit([x * sx, y * sy, z * sz])
                    .filter(|v| finite3(*v))
                else {
                    return Err(GlbError::ZeroNormal { part, mesh: slot, vertex: count32(v)? });
                };
                match normals {
                    NormalBits::Eight => {
                        let [[x, _], [y, _], [z, _]] = w.map(|v| snorm(v, 127.0));
                        bin.put(&[x, y, z, 0])?;
                    }
                    NormalBits::Sixteen => {
                        for x in w {
                            bin.put(&snorm(x, 32767.0))?;
                        }
                        bin.put(&[0, 0])?;
                    }
                }
            }
            let normal = bin.end_attribute(start, nv, Attribute::Normal(Some(normals)))?;
            (position, normal, Some(q.dequantize))
        }
    };
    let texcoord = match view.uvs() {
        Some(uvs) => {
            let start = bin.begin_view()?;
            for (v, &[u, w]) in uvs.iter().enumerate() {
                if !u.is_finite() || !w.is_finite() {
                    return Err(GlbError::BadUv { part, mesh: slot, vertex: count32(v)? });
                }
                bin.put(&plus_zero(u).to_le_bytes())?;
                bin.put(&plus_zero(w).to_le_bytes())?;
            }
            Some(bin.end_attribute(start, nv, Attribute::Texcoord)?)
        }
        None => None,
    };
    let tangent = match view.tangents() {
        Some(tangents) => {
            let start = bin.begin_view()?;
            let scale = wide(dequant.map(node_scale).unwrap_or([1.0; 3]));
            // Even the smallest positive f32 scale keeps a widened f32 quotient finite.
            if !scale.iter().all(|&s| s.is_finite() && s > 0.0) {
                return Err(GlbError::BadValue { part, field: Field::Scale });
            }
            let [sx, sy, sz] = scale;
            for (v, &[tx, ty, tz, w]) in tangents.iter().enumerate() {
                if w != 1.0 && w != -1.0 {
                    return Err(GlbError::BadTangent { part, mesh: slot, vertex: count32(v)? });
                }
                let [x, y, z] = wide(turn_p3([tx, ty, tz], ctx.up));
                let Some(u) = unit([x / sx, y / sy, z / sz]) else {
                    return Err(GlbError::BadTangent { part, mesh: slot, vertex: count32(v)? });
                };
                for x in plus_zeros(narrow(u)) {
                    bin.put(&x.to_le_bytes())?;
                }
                bin.put(&w.to_le_bytes())?;
            }
            Some(bin.end_attribute(start, nv, Attribute::Tangent)?)
        }
        None => None,
    };
    let color = match view.colours() {
        Some(colours) => {
            let start = bin.begin_view()?;
            for &c in colours {
                bin.put(&c)?;
            }
            Some(bin.end_attribute(start, nv, Attribute::Color)?)
        }
        None => None,
    };
    // Indices, one primitive per role run (or one for a hull), triangles in input order within it.
    let first_prim = count32(bin.prims.len())?;
    let wide_indices = nv > 65_535;
    let triangles = view.triangles();
    let mut order = crate::work_vec::<(u32, u32)>(triangles.len(), s)?;
    for (t, role) in view.roles().iter().enumerate() {
        let key = if ctx.materials.is_some() { role.0 } else { 0 };
        with alloc = s { order.try_push((key, count32(t)?)).map_err(|r| r.why)? };
    }
    order.sort_unstable();
    let mut remaining = order.iter().peekable();
    while let Some(&&(role, _)) = remaining.peek() {
        let material = match ctx.materials {
            Some(materials) => {
                if idx(role) >= materials.len() {
                    return Err(GlbError::UnknownRole { part, mesh: slot, role: MaterialRole(role) });
                }
                Some(role)
            }
            None => None,
        };
        let start = bin.begin_view()?;
        let mut run = 0usize;
        while let Some(&(_, t)) = remaining.next_if(|&&(key, _)| key == role) {
            run += 1;
            let triangle = triangles.get(idx(t)).ok_or(GlbError::EmptyMesh { part, mesh: slot })?;
            for &v in triangle {
                if wide_indices {
                    bin.put(&v.to_le_bytes())?;
                } else {
                    // At most 65,535 vertices: every index fits in 16 bits.
                    let index: u16 = crate::checked_int(v, GlbError::TooLarge {
                        bytes: u64::from(v),
                        most: u64::from(u16::MAX),
                    })?;
                    bin.put(&index.to_le_bytes())?;
                }
            }
        }
        let iview = bin.end_view(start, 0, Some(ELEMENT_ARRAY_BUFFER))?;
        let indices = bin.accessor(AccRec {
            view: iview,
            component: if wide_indices { UNSIGNED_INT } else { UNSIGNED_SHORT },
            normalized: false,
            count: count32(run * 3)?,
            kind: AccType::Scalar,
            bounds: Bounds::None,
        })?;
        with alloc = s { bin.prims.try_push(PrimRec { indices, material }).map_err(|r| r.why)? };
    }
    let prims = (first_prim, count32(bin.prims.len())?);
    with alloc = s {
        bin.meshes.try_push(MeshRec { part, slot, position, normal, texcoord, tangent, color, prims })
            .map_err(|r| r.why)?;
    };
    Ok((count32(bin.meshes.len() - 1)?, dequant))
}

/// The node's scale: each axis's dequantization scale, 1 for an axis of zero extent.
fn node_scale(d: Dequantize) -> P3 {
    d.scale.map(|x| if x == 0.0 { 1.0 } else { x })
}

/// A signed normalized integer's value for `x` in `[-1, 1]` (glTF 3.11: `c = round(x · m)`).
fn snorm(x: f64, m: f64) -> [u8; 2] {
    // Unit normals are finite and m is 127 or 32767. At 2^52 the spacing is one,
    // so adding the rounded integer to 2^52 + 2^16 leaves its two's-complement
    // encoding in the low 16 bits, including for negative components.
    const BIAS: f64 = 4_503_599_627_370_496.0 + 65_536.0;
    let biased = BIAS + round_even(x.clamp(-1.0, 1.0) * m);
    let [lo, hi, ..] = biased.to_le_bytes();
    [lo, hi]
}

fn finite3(v: [f64; 3]) -> bool {
    v.iter().all(|x| x.is_finite())
}

fn check_transform(i: u32, transform: Transform) -> Result<(), GlbError> {
    let bad = |field| GlbError::BadValue { part: i, field };
    match transform {
        Transform::Trs(t) => {
            if !finite3(t.translation) {
                return Err(bad(Field::Translation));
            }
            let [x, y, z, w] = t.rotation;
            let squared = x * x + y * y + z * z + w * w;
            if !squared.is_finite() {
                return Err(bad(Field::Rotation));
            }
            let length = blaze_cad_mesh::geom::sqrt(squared);
            if (length - 1.0).abs() > 1.0 / 1_048_576.0 {
                return Err(GlbError::NotUnitRotation { part: i, length });
            }
            if !finite3(t.scale) || t.scale.contains(&0.0) {
                return Err(bad(Field::Scale));
            }
        }
        Transform::Matrix(m) => {
            if !finite3(m.translation) {
                return Err(bad(Field::Translation));
            }
            let det = m.det();
            if !(m.linear.iter().all(|row| finite3(*row)) && det.is_finite() && det != 0.0) {
                return Err(bad(Field::Matrix));
            }
        }
    }
    Ok(())
}

fn check_part(i: u32, part: &Part<'_>) -> Result<(), GlbError> {
    let bad = |field| GlbError::BadValue { part: i, field };
    if let Some(p) = part.parent {
        if p >= i {
            return Err(GlbError::ParentOrder { part: i, parent: p });
        }
    }
    check_transform(i, part.transform)?;
    for socket in part.sockets {
        check_transform(i, socket.transform)?;
    }
    if let Some(m) = part.mass {
        if !(m.mass.is_finite() && m.mass >= 0.0) {
            return Err(bad(Field::Mass));
        }
        if !finite3(m.centre) {
            return Err(bad(Field::Centre));
        }
        if !m.inertia.iter().all(|row| finite3(*row)) {
            return Err(bad(Field::Inertia));
        }
    }
    if let Some(j) = part.joint {
        if !finite3(j.axis) {
            return Err(bad(Field::JointAxis));
        }
        if let Some([lo, hi]) = j.limits {
            if !(lo.is_finite() && hi.is_finite() && lo <= hi) {
                return Err(bad(Field::JointLimits));
            }
        }
    }
    match part.collider {
        Some(Collider::Box { centre, half }) => {
            if !finite3(centre) {
                return Err(bad(Field::ColliderCentre));
            }
            if !(finite3(half) && half.iter().all(|&h| h >= 0.0)) {
                return Err(bad(Field::ColliderSize));
            }
        }
        Some(Collider::Sphere { centre, radius }) => {
            if !finite3(centre) {
                return Err(bad(Field::ColliderCentre));
            }
            if !(radius.is_finite() && radius >= 0.0) {
                return Err(bad(Field::ColliderSize));
            }
        }
        Some(Collider::Mesh) if part.mesh.is_none() => {
            return Err(GlbError::EmptyMesh { part: i, mesh: MeshSlot::Main });
        }
        Some(Collider::Hulls(_) | Collider::Mesh) | None => {}
    }
    for lod in part.lods {
        if lod.error < Length::ZERO {
            return Err(bad(Field::LodError));
        }
        if lod.switch_distance < Length::ZERO {
            return Err(bad(Field::LodSwitchDistance));
        }
    }
    Ok(())
}

pub(super) fn check_material(m: &Material<'_>) -> Result<(), MaterialField> {
    let unit_range = |x: f64| x.is_finite() && (0.0..=1.0).contains(&x);
    if !m.base_colour.iter().all(|&x| unit_range(x)) {
        return Err(MaterialField::BaseColour);
    }
    if !unit_range(m.metallic) {
        return Err(MaterialField::Metallic);
    }
    if !unit_range(m.roughness) {
        return Err(MaterialField::Roughness);
    }
    if !m.emissive.iter().all(|&x| unit_range(x)) {
        return Err(MaterialField::Emissive);
    }
    if m.emissive_strength.is_some_and(|e| !(e.is_finite() && e >= 0.0)) {
        return Err(MaterialField::EmissiveStrength);
    }
    if m.anisotropy.is_some_and(|a| !unit_range(a.strength) || !a.rotation.is_finite()) {
        return Err(MaterialField::Anisotropy);
    }
    if m.sheen.is_some_and(|s| !unit_range(s.roughness) || !s.colour.iter().copied().all(unit_range)) {
        return Err(MaterialField::Sheen);
    }
    if let Some(t) = m.transmission {
        if !unit_range(t.factor)
            || !t.ior.is_finite() || (t.ior != 0.0 && t.ior < 1.0)
            || !t.thickness.is_finite() || t.thickness < 0.0
            || !t.attenuation_distance.is_finite() || t.attenuation_distance < 0.0
            || !t.attenuation_colour.iter().copied().all(unit_range)
        {
            return Err(MaterialField::Transmission);
        }
    }
    if m.pbr_textures.normal.is_some_and(|n| !n.scale.is_finite() || n.scale < 0.0) {
        return Err(MaterialField::NormalScale);
    }
    if m.pbr_textures.occlusion.is_some_and(|o| !unit_range(o.strength)) {
        return Err(MaterialField::OcclusionStrength);
    }
    if let Some(c) = m.clearcoat {
        if !unit_range(c.factor) {
            return Err(MaterialField::Clearcoat);
        }
        if !unit_range(c.roughness) {
            return Err(MaterialField::ClearcoatRoughness);
        }
    }
    Ok(())
}

/// The box of every position of every mesh of `part`, in glTF's frame; `None` when it has none.
fn part_box(part: &Part<'_>, up: Up) -> Option<Aabb> {
    let mut b = Aabb::EMPTY;
    let mut add = |view: &MeshView<'_>| {
        for &p in view.positions() {
            b.include(turn_p3(p, up));
        }
    };
    if let Some(view) = &part.mesh {
        add(view);
    }
    for lod in part.lods {
        add(&lod.mesh);
    }
    if let Some(Collider::Hulls(hulls)) = part.collider {
        for view in hulls {
            add(view);
        }
    }
    if b.is_empty() { None } else { Some(b) }
}

fn check_textures(scene: &Scene<'_>, textures: &TexturePack<'_>) -> Result<(), GlbError> {
    if textures.material_textures.len() > scene.materials.len() {
        return Err(GlbError::TooManyMaterialTextures {
            got: textures.material_textures.len(),
            materials: scene.materials.len(),
        });
    }
    for (i, &img) in textures.png_images.iter().enumerate() {
        if !img.starts_with(&PNG_SIGNATURE) {
            return Err(GlbError::InvalidPngImage { image: count32(i)? });
        }
    }
    let count = textures.png_images.len();
    for (i, mt) in textures.material_textures.iter().enumerate() {
        let material = count32(i)?;
        if !(mt.normal_scale.is_finite() && mt.normal_scale >= 0.0) {
            return Err(GlbError::BadMaterial { material, field: MaterialField::NormalScale });
        }
        for opt in [mt.base_colour, mt.metallic_roughness, mt.normal] {
            if let Some(index) = opt {
                if idx(index) >= count {
                    return Err(GlbError::UnknownTexture { material, index, count });
                }
            }
        }
    }
    let img_count = scene.images.len();
    for (i, m) in scene.materials.iter().enumerate() {
        let material = count32(i)?;
        let pt = &m.pbr_textures;
        for opt in [
            pt.base_colour.map(|r| r.image),
            pt.metallic_roughness.map(|r| r.image),
            pt.normal.map(|r| r.image),
            pt.occlusion.map(|r| r.image),
            pt.emissive.map(|r| r.image),
        ] {
            if let Some(image) = opt {
                if idx(image.0) >= img_count {
                    return Err(GlbError::UnknownImage { material, image });
                }
            }
        }
    }
    Ok(())
}

/// Count even refused writes so an oversized JSON chunk never needs to be buffered.
struct GlbText<'b, 's> {
    bytes: Bytes<'b, 's>,
    length: u64,
    limit: u64,
}

impl Put for GlbText<'_, '_> {
    fn put_str(&mut self, text: &str) {
        self.length = self.length.saturating_add(text.len().widen_to());
        if self.length <= self.limit {
            self.bytes.put_str(text);
        }
    }
}

/// [`glb`] with a planted bug, for the tests' controls.
pub fn glb_planted<'a>(
    scene: &Scene<'_>,
    opts: GlbOpts<'a, '_>,
    plant: impl Planted<GlbPlant>,
) -> Result<cap::Vec<u8>, GlbError> {
    glb_textured_planted(scene, &TexturePack::EMPTY, opts, plant)
}

/// [`glb_textured`] with a planted bug, for the tests' controls.
pub fn glb_textured_planted<'a>(
    scene: &Scene<'_>,
    textures: &TexturePack<'_>,
    opts: GlbOpts<'a, '_>,
    plant: impl Planted<GlbPlant>,
) -> Result<cap::Vec<u8>, GlbError> {
    write_glb(scene, textures, opts, plant, &[])
}

/// As [`glb_textured`], with known transparency flags indexed by packed PNG image.
/// Set a flag when any pixel has alpha below 255. Only base colour maps affect blending.
pub fn glb_textured_with_alpha<'a>(
    scene: &Scene<'_>,
    textures: &TexturePack<'_>,
    opts: GlbOpts<'a, '_>,
    png_alpha: &[bool],
) -> Result<cap::Vec<u8>, GlbError> {
    write_glb(scene, textures, opts, NoPlant, png_alpha)
}

fn write_glb<'a>(
    scene: &Scene<'_>,
    textures: &TexturePack<'_>,
    opts: GlbOpts<'a, '_>,
    plant: impl Planted<GlbPlant>,
    png_alpha: &[bool],
) -> Result<cap::Vec<u8>, GlbError> {
    let s = opts.scratch;
    let parts = scene.parts;
    let most = u64::from(opts.limits.most_glb_bytes);
    if parts.len() > idx(opts.limits.most_parts) {
        return Err(GlbError::TooManyParts { parts: parts.len(), most: opts.limits.most_parts });
    }
    // Even an empty node occupies two JSON bytes. This also bounds node numbering
    // (at most two nodes per part) below u32::MAX.
    let minimum = 20 + 2 * parts.len().widen_to::<u64>();
    if minimum > most {
        return Err(GlbError::TooLarge { bytes: minimum, most });
    }
    // Combined texture indices use a u32 base plus a checked scene image index.
    let image_count = textures.png_images.len().widen_to::<u64>() + scene.images.len().widen_to::<u64>();
    // Each image needs at least one byte in its own four-byte-aligned BIN view.
    let minimum = minimum + 4 * image_count;
    if minimum > most {
        return Err(GlbError::TooLarge { bytes: minimum, most });
    }
    for (i, m) in scene.materials.iter().enumerate() {
        let material = count32(i)?;
        check_material(m).map_err(|field| GlbError::BadMaterial { material, field })?;
    }
    check_textures(scene, textures)?;
    for (i, part) in parts.iter().enumerate() {
        check_part(count32(i)?, part)?;
    }
    let quantized = matches!(opts.encoding, Encoding::Quantized { .. });
    let n = parts.len();

    // Node numbers: each part, then its `.mesh` node when quantized.
    let mut node_of = crate::work_vec::<u32>(n, s)?;
    let mut next = 0u32;
    for part in parts {
        with alloc = s { node_of.try_push(next).map_err(|r| r.why)? };
        next += 1 + u32::from(quantized && part.mesh.is_some());
    }
    let children = Children::new(parts, s, GlbError::Json(JsonFault::Unbalanced))?;

    // The BIN chunk, part by part: main mesh, levels of detail, hulls.
    let bin = Bin {
        bytes: cap::Vec::new(),
        most,
        views: cap::Vec::new(),
        accs: cap::Vec::new(),
        prims: cap::Vec::new(),
        meshes: cap::Vec::new(),
        scratch: s,
        plant,
        misaligned: false,
        past_view: false,
        wrong_bounds: false,
    };
    let mut bin = crate::guard(bin, s);
    let mut recs = crate::work_vec::<PartRec>(n, s)?;
    for (i, part) in parts.iter().enumerate() {
        let pi = count32(i)?;
        let within = if quantized { part_box(part, opts.up) } else { None };
        let mut ctx = MeshCtx {
            part: pi,
            slot: MeshSlot::Main,
            up: opts.up,
            encoding: opts.encoding,
            within,
            materials: Some(scene.materials),
        };
        let mut dequant = None;
        let mut note = |d: Option<Dequantize>| {
            if dequant.is_none() {
                dequant = d.map(|d| (d.offset, node_scale(d)));
            }
        };
        let main = match &part.mesh {
            Some(view) => {
                let (m, d) = put_mesh(&mut bin, view, &ctx)?;
                note(d);
                Some(m)
            }
            None => None,
        };
        let lod_start = count32(bin.meshes.len())?;
        for (k, lod) in part.lods.iter().enumerate() {
            ctx.slot = MeshSlot::Lod(count32(k + 1)?);
            let (_, d) = put_mesh(&mut bin, &lod.mesh, &ctx)?;
            note(d);
        }
        let hull_start = count32(bin.meshes.len())?;
        if let Some(Collider::Hulls(hulls)) = part.collider {
            ctx.materials = None;
            for (k, view) in hulls.iter().enumerate() {
                ctx.slot = MeshSlot::Hull(count32(k)?);
                let (_, d) = put_mesh(&mut bin, view, &ctx)?;
                note(d);
            }
        }
        let hull_end = count32(bin.meshes.len())?;
        with alloc = s {
            recs.try_push(PartRec { main, lods: (lod_start, hull_start), hulls: (hull_start, hull_end), dequant })
                .map_err(|r| r.why)?;
        };
    }
    let image_count: usize = crate::checked_int(image_count, GlbError::TooLarge { bytes: minimum, most })?;
    let mut image_views = crate::work_vec::<(u32, &'static str, bool)>(image_count, s)?;
    for (i, &img) in textures.png_images.iter().enumerate() {
        let start = bin.begin_view()?;
        bin.put(img)?;
        let iv = bin.end_view(start, 0, None)?;
        with alloc = s {
            image_views.try_push((iv, "image/png", png_alpha.get(i).copied().unwrap_or(false)))
                .map_err(|r| r.why)?;
        };
    }
    let scene_img_base = count32(textures.png_images.len())?;
    for img in scene.images {
        let image = count32(image_views.len())?;
        let start = bin.begin_view()?;
        let mime = match img.data {
            ImageData::Png(bytes) => {
                if !bytes.starts_with(&PNG_SIGNATURE) {
                    return Err(GlbError::InvalidPngImage { image });
                }
                bin.put(bytes)?;
                "image/png"
            }
            ImageData::Jpeg(bytes) => {
                if !bytes.starts_with(&[0xff, 0xd8, 0xff]) {
                    return Err(GlbError::InvalidJpegImage { image });
                }
                bin.put(bytes)?;
                "image/jpeg"
            }
            ImageData::Rgba8 { width, height, pixels } => {
                let encoded = encode_png(
                    PngImage { width, height, kind: PngKind::Rgba8, pixels },
                    PngOpts { level: blaze_deflate::Level::Fast, alloc: s, scratch: s, limits: opts.limits },
                    NoPlant,
                )
                .map_err(|error| GlbError::EncodePng { image, error })?;
                let result = bin.put(&encoded);
                encoded.drop_with(s);
                result?;
                "image/png"
            }
        };
        let iv = bin.end_view(start, 0, None)?;
        let translucent = match img.data {
            ImageData::Rgba8 { pixels, .. } => pixels.iter().skip(3).step_by(4).any(|&a| a < 255),
            ImageData::Png(_) | ImageData::Jpeg(_) => false,
        };
        with alloc = s { image_views.try_push((iv, mime, translucent)).map_err(|r| r.why)? };
    }
    bin.pad()?;

    // The JSON chunk.
    let bin_len = bin.bytes.len();
    let fixed = 20 + if bin_len > 0 { 8 + bin_len.widen_to::<u64>() } else { 0 };
    let mut json_bytes = crate::work_vec::<u8>(0, s)?;
    let mut text = GlbText { bytes: Bytes::new(&mut json_bytes, s), length: 0, limit: most - fixed };
    {
        let doc = Doc {
            scene,
            material_textures: textures.material_textures,
            image_views: &image_views,
            scene_img_base,
            quantized,
            up: opts.up,
            node_of: &node_of,
            children: &children,
            recs: &recs,
            meshes: &bin.meshes,
            prims: &bin.prims,
            accs: &bin.accs,
            views: &bin.views,
            bin_len: bin.bytes.len(),
        };
        let mut j = Json::new(&mut text);
        doc.write(&mut j).ok_or(GlbError::Json(JsonFault::Unbalanced))?;
        j.finish().map_err(GlbError::Json)?;
    }
    let json_padded = text.length.saturating_add((4 - text.length % 4) % 4);
    let total = fixed.saturating_add(json_padded);
    if total > most {
        return Err(GlbError::TooLarge { bytes: total, most });
    }
    text.bytes.finish()?;
    // At most `most_glb_bytes`, a `u32`.
    let total32: u32 = crate::checked_int(total, GlbError::TooLarge { bytes: total, most })?;
    let json32: u32 = crate::checked_int(json_padded, GlbError::TooLarge { bytes: json_padded, most })?;
    let bin32 = count32(bin_len)?;
    let mut bytes = with alloc = opts.alloc { cap::Vec::try_with_capacity(idx(total32))? };
    let mut out = Bytes::new(&mut bytes, opts.alloc);
    out.raw(b"glTF");
    out.raw(&2u32.to_le_bytes());
    out.raw(&total32.to_le_bytes());
    out.raw(&json32.to_le_bytes());
    out.raw(b"JSON");
    out.raw(&json_bytes);
    for _ in json_bytes.len()..idx(json32) {
        out.raw(b" ");
    }
    if bin_len > 0 {
        out.raw(&bin32.to_le_bytes());
        out.raw(b"BIN\0");
        out.raw(&bin.bytes);
    }
    if let Err(error) = out.finish() {
        bytes.drop_with(opts.alloc);
        return Err(error.into());
    }
    Ok(bytes)
}

/// What the JSON chunk is written from.
struct Doc<'d> {
    scene: &'d Scene<'d>,
    material_textures: &'d [MaterialTextures],
    image_views: &'d [(u32, &'static str, bool)],
    scene_img_base: u32,
    quantized: bool,
    up: Up,
    node_of: &'d [u32],
    children: &'d Children,
    recs: &'d [PartRec],
    meshes: &'d [MeshRec],
    prims: &'d [PrimRec],
    accs: &'d [AccRec],
    views: &'d [ViewRec],
    bin_len: usize,
}

impl Doc<'_> {
    fn write<W: Put>(&self, j: &mut Json<'_, W>) -> Option<()> {
        let scene = self.scene;
        j.map();
        j.key("asset").map();
        j.key("generator").str(GENERATOR);
        j.key("version").str("2.0");
        j.end_map();
        let quant = self.quantized && !self.meshes.is_empty();
        let materials = scene.materials;
        let extensions = [
            ("KHR_materials_clearcoat", materials.iter().any(|m| m.clearcoat.is_some())),
            ("KHR_materials_emissive_strength", materials.iter().any(|m| m.emissive_strength.is_some())),
            ("KHR_materials_anisotropy", materials.iter().any(|m| m.anisotropy.is_some())),
            ("KHR_materials_sheen", materials.iter().any(|m| m.sheen.is_some())),
            ("KHR_materials_transmission", materials.iter().any(|m| m.transmission.is_some())),
            ("KHR_materials_ior", materials.iter().any(|m| m.transmission.is_some_and(|t| t.ior != 1.5))),
            ("KHR_materials_volume", materials.iter().any(|m| m.transmission.is_some_and(|t| t.thickness > 0.0))),
            ("KHR_texture_transform", materials.iter().any(material_uses_tex_transform)),
            ("KHR_mesh_quantization", quant),
        ];
        if extensions.iter().any(|&(_, used)| used) {
            j.key("extensionsUsed").list();
            for (name, used) in extensions {
                if used {
                    j.str(name);
                }
            }
            j.end_list();
        }
        if quant {
            j.key("extensionsRequired").list().str("KHR_mesh_quantization").end_list();
        }
        j.key("scene").uint(0);
        j.key("scenes").list().map();
        if scene.parts.iter().any(|p| p.parent.is_none()) {
            j.key("nodes").list();
            for (i, part) in scene.parts.iter().enumerate() {
                if part.parent.is_none() {
                    j.uint(u64::from(*self.node_of.get(i)?));
                }
            }
            j.end_list();
        }
        j.end_map().end_list();
        if !scene.parts.is_empty() {
            j.key("nodes").list();
            for (i, part) in scene.parts.iter().enumerate() {
                self.node(j, i, part)?;
            }
            j.end_list();
        }
        if !self.meshes.is_empty() {
            j.key("meshes").list();
            for m in self.meshes {
                let name = scene.parts.get(idx(m.part))?.name;
                j.map().key("name");
                match m.slot {
                    MeshSlot::Main => j.str(name),
                    MeshSlot::Lod(k) => j.str_from(name, ".lod", Some(k)),
                    MeshSlot::Hull(k) => j.str_from(name, ".hull", Some(k)),
                };
                j.key("primitives").list();
                for p in self.prims.get(idx(m.prims.0)..idx(m.prims.1))? {
                    j.map();
                    j.key("attributes").map();
                    j.key("POSITION").uint(u64::from(m.position));
                    j.key("NORMAL").uint(u64::from(m.normal));
                    for (key, attr) in [("TEXCOORD_0", m.texcoord), ("TANGENT", m.tangent), ("COLOR_0", m.color)] {
                        if let Some(index) = attr {
                            j.key(key).uint(u64::from(index));
                        }
                    }
                    j.end_map();
                    j.key("indices").uint(u64::from(p.indices));
                    if let Some(material) = p.material {
                        j.key("material").uint(u64::from(material));
                    }
                    j.end_map();
                }
                j.end_list().end_map();
            }
            j.end_list();
        }
        if !scene.materials.is_empty() {
            j.key("materials").list();
            for (i, m) in scene.materials.iter().enumerate() {
                let packed = self.material_textures.get(i).copied().unwrap_or(MaterialTextures::NONE);
                let base = packed.base_colour.or_else(|| m.pbr_textures.base_colour.map(|r| self.scene_img_base + r.image.0));
                // COLOR_0.a can pack surface height, so it cannot select blending.
                let translucent = match base {
                    Some(image) => self.image_views.get(idx(image))?.2,
                    None => false,
                };
                material(j, m, packed, self.scene_img_base, translucent);
            }
            j.end_list();
        }
        if !self.image_views.is_empty() {
            j.key("textures").list();
            for i in 0..self.image_views.len() {
                j.map();
                j.key("sampler").uint(0);
                j.key("source").uint(i.widen_to());
                j.end_map();
            }
            j.end_list();
            j.key("images").list();
            for &(view, mime, _) in self.image_views {
                j.map();
                j.key("bufferView").uint(u64::from(view));
                j.key("mimeType").str(mime);
                j.end_map();
            }
            j.end_list();
            j.key("samplers").list().map();
            j.key("magFilter").uint(MAG_LINEAR);
            j.key("minFilter").uint(MIN_LINEAR_MIPMAP_LINEAR);
            j.key("wrapS").uint(WRAP_REPEAT);
            j.key("wrapT").uint(WRAP_REPEAT);
            j.end_map().end_list();
        }
        if !self.accs.is_empty() {
            j.key("accessors").list();
            for a in self.accs {
                j.map();
                j.key("bufferView").uint(u64::from(a.view));
                j.key("componentType").uint(a.component);
                if a.normalized {
                    j.key("normalized").bool(true);
                }
                j.key("count").uint(u64::from(a.count));
                j.key("type").str(a.kind.name());
                match a.bounds {
                    Bounds::None => {}
                    Bounds::F32 { min, max } => {
                        j.key("min").nums(&wide(min));
                        j.key("max").nums(&wide(max));
                    }
                    Bounds::U16 { min, max } => {
                        j.key("min").uints(min.map(u64::from));
                        j.key("max").uints(max.map(u64::from));
                    }
                }
                j.end_map();
            }
            j.end_list();
        }
        if !self.views.is_empty() {
            j.key("bufferViews").list();
            for v in self.views {
                j.map();
                j.key("buffer").uint(0);
                j.key("byteOffset").uint(u64::from(v.offset));
                j.key("byteLength").uint(u64::from(v.length));
                if v.stride != 0 {
                    j.key("byteStride").uint(u64::from(v.stride));
                }
                if let Some(target) = v.target {
                    j.key("target").uint(target);
                }
                j.end_map();
            }
            j.end_list();
        }
        if self.bin_len != 0 {
            j.key("buffers").list().map();
            j.key("byteLength").uint(self.bin_len.widen_to());
            j.end_map().end_list();
        }
        j.end_map();
        Some(())
    }

    fn node<W: Put>(&self, j: &mut Json<'_, W>, i: usize, part: &Part<'_>) -> Option<()> {
        let rec = *self.recs.get(i)?;
        let up = self.up;
        let mesh_node = self.quantized && rec.main.is_some();
        let kids = self.children.get(i)?;
        j.map();
        j.key("name").str(part.name);
        if mesh_node || !kids.is_empty() {
            j.key("children").list();
            if mesh_node {
                j.uint(u64::from(*self.node_of.get(i)?) + 1);
            }
            for &k in kids {
                j.uint(u64::from(*self.node_of.get(idx(k))?));
            }
            j.end_list();
        }
        match part.transform {
            Transform::Trs(t) => {
                let translation = turn(t.translation, up);
                if translation != [0.0; 3] {
                    j.key("translation").nums(&translation);
                }
                let rotation = turn_rotation(t.rotation, up);
                if rotation != [0.0, 0.0, 0.0, 1.0] {
                    j.key("rotation").nums(&rotation);
                }
                let scale = turn_extent(t.scale, up);
                if scale != [1.0; 3] {
                    j.key("scale").nums(&scale);
                }
            }
            Transform::Matrix(m) => {
                // The frame change of a map: `C · L · Cᵀ` and the translation turned, exact.
                let turned = Matrix { linear: turn_tensor(m.linear, up), translation: turn(m.translation, up) };
                j.key("matrix").nums(&turned.column_major());
            }
        }
        if let (false, Some(m)) = (self.quantized, rec.main) {
            j.key("mesh").uint(u64::from(m));
        }
        j.key("extras");
        self.extras(j, rec, part)?;
        j.end_map();
        if let (true, Some(m)) = (self.quantized, rec.main) {
            j.map();
            j.key("name").str_from(part.name, ".mesh", None);
            if let Some((offset, scale)) = rec.dequant {
                if offset != [0.0; 3] {
                    j.key("translation").nums(&wide(offset));
                }
                if scale != [1.0; 3] {
                    j.key("scale").nums(&wide(scale));
                }
            }
            j.key("mesh").uint(u64::from(m));
            j.end_map();
        }
        Some(())
    }

    fn extras<W: Put>(&self, j: &mut Json<'_, W>, rec: PartRec, part: &Part<'_>) -> Option<()> {
        let up = self.up;
        j.map();
        j.key("name").str(part.name);
        j.key("roles").list();
        if let Some(m) = rec.main {
            // One primitive per role, in role order.
            let mesh = self.meshes.get(idx(m))?;
            for p in self.prims.get(idx(mesh.prims.0)..idx(mesh.prims.1))? {
                if let Some(material) = p.material {
                    j.str(self.scene.materials.get(idx(material))?.name);
                }
            }
        }
        j.end_list();
        if let Some(mass) = part.mass {
            j.key("mass").num(mass.mass);
            j.key("centre").nums(&turn(mass.centre, up));
            j.key("inertia").list();
            for row in turn_tensor(mass.inertia, up) {
                j.nums(&row);
            }
            j.end_list();
        }
        if let Some(joint) = part.joint {
            j.key("joint").map();
            j.key("name").str(joint.name);
            j.key("kind").str(joint.kind.name());
            j.key("axis").nums(&turn(joint.axis, up));
            if let Some([lower, upper]) = joint.limits {
                j.key("lower").num(lower);
                j.key("upper").num(upper);
            }
            j.end_map();
        }
        if let Some(collider) = part.collider {
            j.key("collider").map();
            match collider {
                Collider::Box { centre, half } => {
                    j.key("kind").str("box");
                    j.key("centre").nums(&turn(centre, up));
                    j.key("half").nums(&turn_extent(half, up));
                }
                Collider::Sphere { centre, radius } => {
                    j.key("kind").str("sphere");
                    j.key("centre").nums(&turn(centre, up));
                    j.key("radius").num(radius);
                }
                Collider::Hulls(_) => {
                    j.key("kind").str("hulls");
                    j.key("meshes").uints((rec.hulls.0..rec.hulls.1).map(u64::from));
                }
                Collider::Mesh => {
                    j.key("kind").str("mesh");
                    if let Some(m) = rec.main {
                        j.key("mesh").uint(u64::from(m));
                    }
                }
            }
            j.end_map();
        }
        if !part.lods.is_empty() {
            j.key("lod").list();
            for (k, lod) in part.lods.iter().enumerate() {
                j.map();
                j.key("mesh").uint(u64::from(rec.lods.0) + k.widen_to::<u64>());
                j.key("error").num(lod.error.as_m());
                j.key("switch_distance").num(lod.switch_distance.as_m());
                j.end_map();
            }
            j.end_list();
        }
        if let Some((offset, scale)) = rec.dequant {
            j.key("dequantize").map();
            j.key("translation").nums(&wide(offset));
            j.key("scale").nums(&wide(scale));
            j.end_map();
        }
        if !part.sockets.is_empty() {
            j.key("sockets").list();
            for sock in part.sockets {
                j.map();
                j.key("name").str(sock.name);
                match sock.transform {
                    Transform::Trs(t) => {
                        j.key("translation").nums(&turn(t.translation, up));
                        j.key("rotation").nums(&turn_rotation(t.rotation, up));
                        if t.scale != [1.0; 3] {
                            j.key("scale").nums(&turn_extent(t.scale, up));
                        }
                    }
                    Transform::Matrix(m) => {
                        let turned = Matrix { linear: turn_tensor(m.linear, up), translation: turn(m.translation, up) };
                        j.key("matrix").nums(&turned.column_major());
                    }
                }
                j.end_map();
            }
            j.end_list();
        }
        j.end_map();
        Some(())
    }
}

fn material_uses_tex_transform(m: &Material<'_>) -> bool {
    let t = &m.pbr_textures;
    let ref_has = |r: Option<TextureRef>| r.is_some_and(|x| x.scale != [1.0, 1.0] || x.offset != [0.0, 0.0]);
    ref_has(t.base_colour)
        || ref_has(t.metallic_roughness)
        || ref_has(t.emissive)
        || t.normal.is_some_and(|n| n.uv_scale != [1.0, 1.0])
        || t.occlusion.is_some_and(|o| o.uv_scale != [1.0, 1.0])
}

fn material<W: Put>(j: &mut Json<'_, W>, m: &Material<'_>, packed: MaterialTextures, img_base: u32, translucent: bool) {
    let texture = |j: &mut Json<'_, W>, key: &str, index: u32, scale: [f64; 2], offset: [f64; 2], factor: Option<(&str, f64)>| {
        j.key(key).map().key("index").uint(u64::from(index));
        if let Some((name, value)) = factor {
            if value != 1.0 {
                j.key(name).num(value);
            }
        }
        if scale != [1.0; 2] || offset != [0.0; 2] {
            j.key("extensions").map().key("KHR_texture_transform").map();
            if offset != [0.0; 2] {
                j.key("offset").nums(&offset);
            }
            if scale != [1.0; 2] {
                j.key("scale").nums(&scale);
            }
            j.end_map().end_map();
        }
        j.end_map();
    };
    let tex_ref = |j: &mut Json<'_, W>, key: &str, packed: Option<u32>, scene: Option<TextureRef>| {
        if let Some(index) = packed {
            texture(j, key, index, [1.0; 2], [0.0; 2], None);
        } else if let Some(r) = scene {
            texture(j, key, img_base + r.image.0, r.scale, r.offset, None);
        }
    };
    let pbr = m.pbr_textures;
    j.map();
    j.key("name").str(m.name);
    j.key("pbrMetallicRoughness").map();
    j.key("baseColorFactor").nums(&m.base_colour);
    tex_ref(j, "baseColorTexture", packed.base_colour, pbr.base_colour);
    j.key("metallicFactor").num(m.metallic);
    j.key("roughnessFactor").num(m.roughness);
    tex_ref(j, "metallicRoughnessTexture", packed.metallic_roughness, pbr.metallic_roughness);
    j.end_map();
    if let Some(index) = packed.normal {
        texture(j, "normalTexture", index, [1.0; 2], [0.0; 2], Some(("scale", packed.normal_scale)));
    } else if let Some(n) = pbr.normal {
        texture(j, "normalTexture", img_base + n.image.0, n.uv_scale, [0.0; 2], Some(("scale", n.scale)));
    }
    if let Some(o) = pbr.occlusion {
        texture(j, "occlusionTexture", img_base + o.image.0, o.uv_scale, [0.0; 2], Some(("strength", o.strength)));
    }
    tex_ref(j, "emissiveTexture", None, pbr.emissive);
    if m.emissive != [0.0; 3] {
        j.key("emissiveFactor").nums(&m.emissive);
    }
    let [.., alpha] = m.base_colour;
    if alpha < 1.0 || translucent {
        j.key("alphaMode").str("BLEND");
    }
    if m.double_sided {
        j.key("doubleSided").bool(true);
    }
    let has_ext = m.clearcoat.is_some()
        || m.emissive_strength.is_some()
        || m.anisotropy.is_some()
        || m.sheen.is_some()
        || m.transmission.is_some();
    if has_ext {
        j.key("extensions").map();
        if let Some(c) = m.clearcoat {
            j.key("KHR_materials_clearcoat").map();
            j.key("clearcoatFactor").num(c.factor);
            j.key("clearcoatRoughnessFactor").num(c.roughness);
            j.end_map();
        }
        if let Some(e) = m.emissive_strength {
            j.key("KHR_materials_emissive_strength").map();
            j.key("emissiveStrength").num(e);
            j.end_map();
        }
        if let Some(a) = m.anisotropy {
            j.key("KHR_materials_anisotropy").map();
            j.key("anisotropyStrength").num(a.strength);
            if a.rotation != 0.0 {
                j.key("anisotropyRotation").num(a.rotation);
            }
            j.end_map();
        }
        if let Some(sh) = m.sheen {
            j.key("KHR_materials_sheen").map();
            j.key("sheenColorFactor").nums(&sh.colour);
            j.key("sheenRoughnessFactor").num(sh.roughness);
            j.end_map();
        }
        if let Some(tr) = m.transmission {
            j.key("KHR_materials_transmission").map();
            j.key("transmissionFactor").num(tr.factor);
            j.end_map();
            if tr.ior != 1.5 {
                j.key("KHR_materials_ior").map().key("ior").num(tr.ior).end_map();
            }
            if tr.thickness > 0.0 {
                j.key("KHR_materials_volume").map();
                j.key("thicknessFactor").num(tr.thickness);
                if tr.attenuation_colour != [1.0, 1.0, 1.0] {
                    j.key("attenuationColor").nums(&tr.attenuation_colour);
                }
                if tr.attenuation_distance > 0.0 {
                    j.key("attenuationDistance").num(tr.attenuation_distance);
                }
                j.end_map();
            }
        }
        j.end_map();
    }
    if let Some(pack) = m.cc0_pack {
        j.key("extras").map().key("cc0_pack").str(pack).end_map();
    }
    j.end_map();
}
