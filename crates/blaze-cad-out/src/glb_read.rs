//! A binary glTF 2.0 (`.glb`) reader (Khronos, "glTF 2.0 Specification", 2021): parses the
//! GLB container, JSON chunk (with a bounded, zero-unsafe `#![no_std]` RFC 8259 parser), BIN
//! buffer views and accessors, float and `KHR_mesh_quantization` meshes (including `.mesh`
//! dequantization child nodes, `TEXCOORD_0`, `TANGENT`, `COLOR_0`, and multi-role primitives), node
//! hierarchy and transforms, PBR materials with texture bindings, LODs, mass properties, and
//! embedded PNG images decoded via [`crate::png::decode_png`].

#![blaze::sans_io]

use blaze_cad_mesh::geom::{P3, add, cross, narrow, plus_zero, plus_zeros, round_even, sub, unit, wide};
use blaze_cad_mesh::{MaterialRole, Mesh, MeshColumnMut, MeshColumnsMut, MeshVecs, PartId, ShapeError};
use blaze_int::{Int, idx};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};
use blaze_units::Length;

use crate::{Limits, guard};
use crate::glb::{BYTE, FLOAT, MaterialField, SHORT, UNSIGNED_BYTE, UNSIGNED_INT, UNSIGNED_SHORT};
use crate::png::{PngError, PngKind, decode_png};
use crate::scene::{
    Anisotropy, Clearcoat, MassFacts, Material, MaterialTextures, Matrix, Sheen, Transform, Transmission, Trs, Up,
    unturn, unturn_extent, unturn_rotation, unturn_tensor,
};

const MAX_JSON_DEPTH: u32 = 64;
// Until individual JSON records are validated, limit speculative allocations.
const MAX_INITIAL_ROWS: usize = 4096;

/// Options for [`read_glb`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct GlbReadOpts<'a, 's> {
    /// Coordinate frame to return positions, normals, tangents, transforms and mass facts in.
    /// [`Up::Y`] preserves glTF's native Y-up frame; [`Up::Z`] turns back to CAD Z-up.
    pub up: Up,
    pub limits: Limits,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// Why [`read_glb`] refused a `.glb` input.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum GlbReadError {
    TooShort { len: usize },
    BadMagic,
    UnsupportedVersion { version: u32 },
    LengthMismatch { declared: u32, actual: usize },
    BadChunk { why: &'static str },
    Json { offset: usize, why: &'static str },
    InvalidStructure { why: &'static str },
    OutOfRange { what: &'static str, index: u64, len: usize },
    TooManyParts { parts: usize, most: u32 },
    TooLarge { bytes: u64, most: u64 },
    BadAccessor { accessor: u32, why: &'static str },
    BadMesh { mesh: u32, why: &'static str },
    Shape(ShapeError),
    Png { image: u32, error: PngError },
    Alloc(AllocFailure),
}

impl From<AllocFailure> for GlbReadError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// An embedded PNG image decoded to RGBA8 (greyscale PNGs expanded to `[g, g, g, 255]`).
#[derive(Debug)]
#[blaze::linear]
pub struct LoadedImage {
    pub width: u32,
    pub height: u32,
    /// Tightly packed RGBA8 (`width * height * 4` bytes), row-major top-to-bottom.
    pub rgba: cap::Vec<u8>,
}

fn loaded_image(#[blaze::consumes] decoded: crate::png::DecodedPng, alloc: Alloc<'_>) -> Result<LoadedImage, GlbReadError> {
    let crate::png::DecodedPng { width, height, kind, pixels } = decoded;
    match kind {
        PngKind::Rgba8 => Ok(LoadedImage { width, height, rgba: pixels }),
        PngKind::Grey8 => {
            let grey = guard(pixels, alloc);
            let size = grey.len().checked_mul(4)
                .ok_or(GlbReadError::InvalidStructure { why: "RGBA image size overflow" })?;
            let mut expanded = crate::work_vec(size, alloc)?;
            for &g in grey.iter() {
                with alloc = alloc { expanded.try_extend_from_slice(&[g, g, g, 255]) }?;
            }
            Ok(LoadedImage { width, height, rgba: LinearGuard::dismiss(expanded) })
        }
    }
}

impl<'a> DropWith<Alloc<'a>> for LoadedImage {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.rgba.drop_with(alloc);
    }
}

/// A glTF 2.0 material with its PBR factors, extensions, and texture image indices.
#[derive(Debug)]
#[blaze::linear]
pub struct LoadedMaterial {
    pub name: cap::String,
    pub base_colour: [f64; 4],
    pub metallic: f64,
    pub roughness: f64,
    pub emissive: [f64; 3],
    pub emissive_strength: Option<f64>,
    pub clearcoat: Option<Clearcoat>,
    pub double_sided: bool,
    /// Resolved indices into [`LoadedGlb::images`].
    pub textures: MaterialTextures,
}

impl<'a> DropWith<Alloc<'a>> for LoadedMaterial {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
    }
}

impl LoadedMaterial {
    /// Borrow this material's scalar PBR fields as a [`Material`].
    pub fn as_material(&self) -> Material<'_> {
        Material {
            name: self.name.as_str(),
            base_colour: self.base_colour,
            metallic: self.metallic,
            roughness: self.roughness,
            emissive: self.emissive,
            emissive_strength: self.emissive_strength,
            clearcoat: self.clearcoat,
            double_sided: self.double_sided,
            ..
        }
    }
}

/// A level of detail loaded from a part's `extras.lod`.
#[derive(Debug)]
pub struct LoadedLod<'a> {
    pub mesh: Mesh<'a>,
    pub error: Length,
    pub switch_distance: Length,
}

/// One part reconstructed from the glTF node forest, in the requested [`Up`] frame.
#[derive(Debug)]
#[blaze::linear]
pub struct LoadedPart<'a> {
    pub name: cap::String,
    /// Index of the parent part in [`LoadedGlb::parts`] (always `< self` index), or `None` for a root.
    pub parent: Option<u32>,
    pub transform: Transform,
    pub mesh: Option<Mesh<'a>>,
    pub lods: cap::Vec<LoadedLod<'a>>,
    pub mass: Option<MassFacts>,
}

impl<'a> DropWith<Alloc<'a>> for LoadedPart<'_> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        // Each mesh owns its own column guard, including those in the LODs.
        self.lods.drop_with(alloc);
    }
}

impl LoadedPart<'_> {
    /// This part's local transform as an affine [`Matrix`].
    pub fn local_matrix(&self) -> Matrix {
        self.transform.to_matrix()
    }
}

/// A decoded `.glb` scene: parts (parent before child), materials, and decoded RGBA8 PNG images.
#[derive(Debug)]
#[blaze::linear]
pub struct LoadedGlb<'a> {
    pub parts: cap::Vec<LoadedPart<'a>>,
    pub materials: cap::Vec<LoadedMaterial>,
    pub images: cap::Vec<LoadedImage>,
}

impl<'a> DropWith<Alloc<'a>> for LoadedGlb<'_> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.parts.drop_with_alloc_elems(alloc);
        self.materials.drop_with_alloc_elems(alloc);
        self.images.drop_with_alloc_elems(alloc);
    }
}

// A refused row still owns its name, image or LOD storage.
fn push_loaded<'a, T: DropWith<Alloc<'a>>>(
    rows: &mut cap::Vec<T>,
    #[blaze::consumes] row: T,
    alloc: Alloc<'a>,
) -> Result<(), AllocFailure> {
    with alloc = alloc { rows.try_push(row) }.map_err(|refused| {
        refused.value.drop_with(alloc);
        refused.why
    })
}

#[derive(Clone, Copy, Debug)]
struct ExtraFactors {
    index: usize,
    anisotropy: Option<Anisotropy>,
    sheen: Option<Sheen>,
    transmission: Option<Transmission>,
}

impl ExtraFactors {
    fn apply(self, material: &mut Material<'_>) {
        material.anisotropy = self.anisotropy;
        material.sheen = self.sheen;
        material.transmission = self.transmission;
    }
}

/// A scene with scalar material extensions retained alongside the base material records.
#[derive(Debug)]
#[blaze::linear]
pub struct GlbWithMaterials<'a> {
    scene: LoadedGlb<'a>,
    // Only extended roles occupy space, in increasing material order.
    factors: cap::Vec<ExtraFactors>,
}

impl<'a> DropWith<Alloc<'a>> for GlbWithMaterials<'_> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.scene.drop_with(alloc);
        self.factors.drop_with(alloc);
    }
}

impl<'a> GlbWithMaterials<'a> {
    pub fn scene(&self) -> &LoadedGlb<'a> {
        &self.scene
    }

    /// Scalar factors in scene order. Texture bindings remain on the corresponding loaded role.
    pub fn materials(&self) -> impl Iterator<Item = Material<'_>> + '_ {
        let mut factors = self.factors.iter().peekable();
        self.scene.materials.iter().enumerate().map(move |(index, base)| {
            let mut material = base.as_material();
            if let Some(f) = factors.next_if(|f| f.index == index) {
                f.apply(&mut material);
            }
            material
        })
    }
}

impl<'a> LoadedGlb<'a> {
    /// World-space affine matrix of `parts[part_index]`, composed from its root down to it.
    pub fn world_matrix(&self, part_index: usize) -> Matrix {
        let Some(part) = self.parts.get(part_index) else {
            return Matrix::IDENTITY;
        };
        let mut acc = part.local_matrix();
        let mut cur = part.parent;
        let mut steps = 0usize;
        while let Some(p) = cur {
            if steps >= self.parts.len() {
                break;
            }
            steps += 1;
            let Some(parent) = self.parts.get(idx(p)) else {
                break;
            };
            acc = parent.local_matrix().compose(acc);
            cur = parent.parent;
        }
        acc
    }

    /// Look up a decoded embedded image by index.
    pub fn image(&self, index: u32) -> Option<&LoadedImage> {
        self.images.get(idx(index))
    }

    /// Look up a loaded material by index.
    pub fn material(&self, index: u32) -> Option<&LoadedMaterial> {
        self.materials.get(idx(index))
    }
}

fn count32(n: usize) -> Result<u32, GlbReadError> {
    crate::checked_int(n, GlbReadError::TooLarge { bytes: n.widen_to(), most: u64::from(u32::MAX) })
}

fn read_bytes<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], GlbReadError> {
    let truncated = GlbReadError::BadChunk { why: "truncated binary field" };
    let slice = at.checked_add(N).and_then(|end| bytes.get(at..end)).ok_or(truncated)?;
    let mut out = [0u8; N];
    out.copy_from_slice(slice);
    Ok(out)
}

fn le32(bytes: &[u8], at: usize) -> Result<u32, GlbReadError> {
    Ok(u32::from_le_bytes(read_bytes(bytes, at)?))
}

fn unturn_p3([x, y, z]: P3, up: Up) -> P3 {
    plus_zeros(match up {
        Up::Y => [x, y, z],
        Up::Z => [x, -z, y],
    })
}

// ---------------------------------------------------------------------------------------------
// Bounded, zero-unsafe, `#![no_std]` RFC 8259 JSON parser into a flat scratch arena.

#[derive(Clone, Copy)]
enum JVal {
    Null,
    Bool(bool),
    Uint(u64),
    Float(f64),
    Str(u32, u32),
    Arr(u32, u32),
    Obj(u32, u32),
}

#[blaze::linear]
struct JDoc {
    vals: cap::Vec<JVal>,
    strings: cap::Vec<u8>,
    items: cap::Vec<u32>,
    entries: cap::Vec<(u32, u32, u32)>,
}

// In [2^52, 2^53) consecutive integers have consecutive encodings.
fn exact_uint53(f: f64) -> Option<u64> {
    const BASE: f64 = 4_503_599_627_370_496.0;
    if !(0.0..2.0 * BASE).contains(&f) || round_even(f) != f {
        return None;
    }
    Some(if f < BASE {
        (BASE + f).to_bits() - BASE.to_bits()
    } else {
        (1u64 << 52) + (f.to_bits() - BASE.to_bits())
    })
}

impl<'a> DropWith<Alloc<'a>> for JDoc {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.vals.drop_with(alloc);
        self.strings.drop_with(alloc);
        self.items.drop_with(alloc);
        self.entries.drop_with(alloc);
    }
}

impl JDoc {
    fn new() -> Self {
        JDoc {
            vals: cap::Vec::new(),
            strings: cap::Vec::new(),
            items: cap::Vec::new(),
            entries: cap::Vec::new(),
        }
    }

    fn val(&self, id: u32) -> Option<JVal> {
        self.vals.get(idx(id)).copied()
    }

    fn str_span(&self, start: u32, len: u32) -> Option<&str> {
        let s = idx(start);
        let l = idx(len);
        // Every byte pushed to `strings` comes from a UTF-8 slice or `char::encode_utf8`.
        let Ok(text) = core::str::from_utf8(self.strings.get(s..s.checked_add(l)?)?) else {
            return None;
        };
        Some(text)
    }

    fn as_str(&self, id: u32) -> Option<&str> {
        match self.val(id)? {
            JVal::Str(s, l) => self.str_span(s, l),
            JVal::Null | JVal::Bool(_) | JVal::Uint(_) | JVal::Float(_) | JVal::Arr(..) | JVal::Obj(..) => None,
        }
    }

    fn as_bool(&self, id: u32) -> Option<bool> {
        match self.val(id)? {
            JVal::Bool(b) => Some(b),
            JVal::Null | JVal::Uint(_) | JVal::Float(_) | JVal::Str(..) | JVal::Arr(..) | JVal::Obj(..) => None,
        }
    }

    fn as_u64(&self, id: u32) -> Option<u64> {
        match self.val(id)? {
            JVal::Uint(n) => Some(n),
            JVal::Float(f) => exact_uint53(f),
            JVal::Null | JVal::Bool(_) | JVal::Str(..) | JVal::Arr(..) | JVal::Obj(..) => None,
        }
    }

    fn as_f64(&self, id: u32) -> Option<f64> {
        match self.val(id)? {
            JVal::Uint(n) => {
                // Each half converts exactly. Only the sum rounds.
                let [a, b, c, d, e, f, g, h] = n.to_le_bytes();
                let high = u32::from_le_bytes([e, f, g, h]);
                let low = u32::from_le_bytes([a, b, c, d]);
                Some(f64::from(high) * 4_294_967_296.0 + f64::from(low))
            }
            JVal::Float(f) => Some(f),
            JVal::Null | JVal::Bool(_) | JVal::Str(..) | JVal::Arr(..) | JVal::Obj(..) => None,
        }
    }

    fn as_arr(&self, id: u32) -> Option<&[u32]> {
        match self.val(id)? {
            JVal::Arr(s, e) => self.items.get(idx(s)..idx(e)),
            JVal::Null | JVal::Bool(_) | JVal::Uint(_) | JVal::Float(_) | JVal::Str(..) | JVal::Obj(..) => None,
        }
    }

    fn as_obj(&self, id: u32) -> Option<&[(u32, u32, u32)]> {
        match self.val(id)? {
            JVal::Obj(s, e) => self.entries.get(idx(s)..idx(e)),
            JVal::Null | JVal::Bool(_) | JVal::Uint(_) | JVal::Float(_) | JVal::Str(..) | JVal::Arr(..) => None,
        }
    }

    fn get(&self, obj: u32, key: &str) -> Option<u32> {
        let entries = self.as_obj(obj)?;
        let want = key.as_bytes();
        for &(ks, kl, v) in entries {
            let s = idx(ks);
            let l = idx(kl);
            if self.strings.get(s..s.checked_add(l)?)? == want {
                return Some(v);
            }
        }
        None
    }

    fn uint(&self, obj: u32, key: &str) -> Option<u64> {
        self.get(obj, key).and_then(|v| self.as_u64(v))
    }

    fn factor(&self, obj: u32, key: &str, default: f64, why: &'static str) -> Result<f64, GlbReadError> {
        match self.get(obj, key) {
            Some(v) => self.as_f64(v).ok_or(GlbReadError::InvalidStructure { why }),
            None => Ok(default),
        }
    }

    fn list(&self, obj: u32, key: &'static str) -> Result<&[u32], GlbReadError> {
        match self.get(obj, key) {
            Some(id) => self.as_arr(id).ok_or(GlbReadError::InvalidStructure { why: key }),
            None => Ok(&[]),
        }
    }
}

struct JParser<'i, 's, 'd> {
    text: &'i str,
    bytes: &'i [u8],
    pos: usize,
    scratch: Alloc<'s>,
    doc: &'d mut JDoc,
}

impl<'i, 's, 'd> JParser<'i, 's, 'd> {
    fn parse(input: &'i [u8], scratch: Alloc<'s>, doc: &'d mut JDoc) -> Result<u32, GlbReadError> {
        let text = core::str::from_utf8(input)
            .map_err(|e| GlbReadError::Json { offset: e.valid_up_to(), why: "invalid UTF-8" })?;
        let mut p = JParser { text, bytes: input, pos: 0, scratch, doc };
        p.skip_ws();
        let root = p.parse_value(0)?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(GlbReadError::Json { offset: p.pos, why: "trailing tokens after JSON root" });
        }
        Ok(root)
    }

    fn err(&self, why: &'static str) -> GlbReadError {
        GlbReadError::Json { offset: self.pos, why }
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn push_val(&mut self, v: JVal) -> Result<u32, GlbReadError> {
        let id = count32(self.doc.vals.len())?;
        with alloc = self.scratch { self.doc.vals.try_push(v) }.map_err(|r| r.why)?;
        Ok(id)
    }

    fn parse_value(&mut self, depth: u32) -> Result<u32, GlbReadError> {
        if depth > MAX_JSON_DEPTH {
            return Err(self.err("JSON nesting too deep"));
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'"') => {
                let (s, l) = self.parse_string_raw()?;
                self.push_val(JVal::Str(s, l))
            }
            Some(b't') => {
                self.expect_bytes(b"true")?;
                self.push_val(JVal::Bool(true))
            }
            Some(b'f') => {
                self.expect_bytes(b"false")?;
                self.push_val(JVal::Bool(false))
            }
            Some(b'n') => {
                self.expect_bytes(b"null")?;
                self.push_val(JVal::Null)
            }
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(_) => Err(self.err("unexpected character")),
            None => Err(self.err("unexpected end of JSON")),
        }
    }

    fn expect_bytes(&mut self, lit: &[u8]) -> Result<(), GlbReadError> {
        if !self.bytes.get(self.pos..).is_some_and(|tail| tail.starts_with(lit)) {
            return Err(self.err("invalid literal"));
        }
        self.pos += lit.len();
        Ok(())
    }

    fn sequence<T>(
        &mut self,
        local: &mut cap::Vec<T>,
        close: u8,
        why: &'static str,
        item: impl Fn(&mut Self) -> Result<T, GlbReadError>,
    ) -> Result<(), GlbReadError> {
        self.pos += 1;
        self.skip_ws();
        if self.peek() != Some(close) {
            // Every item consumes at least one byte, even before the separator.
            for _ in self.pos..self.bytes.len() {
                with alloc = self.scratch { local.try_push(item(self)?) }.map_err(|r| r.why)?;
                self.skip_ws();
                match self.peek() {
                    Some(b',') => self.pos += 1,
                    Some(b) if b == close => break,
                    Some(_) | None => return Err(self.err(why)),
                }
            }
        }
        if self.peek() != Some(close) {
            return Err(self.err(why));
        }
        self.pos += 1;
        Ok(())
    }

    fn parse_object(&mut self, depth: u32) -> Result<u32, GlbReadError> {
        let mut local = crate::work_vec(0, self.scratch)?;
        self.sequence(&mut local, b'}', "expected ',' or '}' in object", |p| {
            p.skip_ws();
            if p.peek() != Some(b'"') {
                return Err(p.err("expected string key in object"));
            }
            let (ks, kl) = p.parse_string_raw()?;
            p.skip_ws();
            if p.peek() != Some(b':') {
                return Err(p.err("expected ':' after object key"));
            }
            p.pos += 1;
            Ok((ks, kl, p.parse_value(depth)?))
        })?;
        let start = count32(self.doc.entries.len())?;
        with alloc = self.scratch { self.doc.entries.try_extend_from_slice(&local) }?;
        let end = count32(self.doc.entries.len())?;
        self.push_val(JVal::Obj(start, end))
    }

    fn parse_array(&mut self, depth: u32) -> Result<u32, GlbReadError> {
        let mut local = crate::work_vec(0, self.scratch)?;
        self.sequence(&mut local, b']', "expected ',' or ']' in array", |p| p.parse_value(depth))?;
        let start = count32(self.doc.items.len())?;
        with alloc = self.scratch { self.doc.items.try_extend_from_slice(&local) }?;
        let end = count32(self.doc.items.len())?;
        self.push_val(JVal::Arr(start, end))
    }

    fn parse_hex4(&mut self) -> Result<u16, GlbReadError> {
        let mut acc = 0u16;
        for _ in 0..4 {
            let b = self.peek().ok_or_else(|| self.err("truncated \\u escape"))?;
            self.pos += 1;
            let digit = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a' + 10),
                b'A'..=b'F' => u16::from(b - b'A' + 10),
                _ => return Err(self.err("invalid hex digit in \\u escape")),
            };
            acc = (acc << 4) | digit;
        }
        Ok(acc)
    }

    fn parse_string_raw(&mut self) -> Result<(u32, u32), GlbReadError> {
        self.pos += 1; // '"'
        let start = count32(self.doc.strings.len())?;
        while self.pos < self.bytes.len() {
            let run_start = self.pos;
            while let Some(b) = self.peek() {
                if b == b'"' || b == b'\\' || b < 0x20 {
                    break;
                }
                self.pos += 1;
            }
            if self.pos > run_start {
                let run = self.bytes.get(run_start..self.pos).ok_or_else(|| self.err("invalid string span"))?;
                with alloc = self.scratch { self.doc.strings.try_extend_from_slice(run) }?;
            }
            match self.peek().ok_or_else(|| self.err("unterminated string"))? {
                b'"' => {
                    self.pos += 1;
                    let end = count32(self.doc.strings.len())?;
                    return Ok((start, end - start));
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
                    self.pos += 1;
                    let ch = match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\x08',
                        b'f' => '\x0C',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                if !self.bytes.get(self.pos..).is_some_and(|tail| tail.starts_with(b"\\u")) {
                                    return Err(self.err("unpaired high surrogate"));
                                }
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(self.err("invalid low surrogate"));
                                }
                                let cp = 0x10000u32
                                    + (u32::from(code - 0xD800) << 10)
                                    + u32::from(low - 0xDC00);
                                char::from_u32(cp).ok_or_else(|| self.err("invalid unicode scalar"))?
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(self.err("unpaired low surrogate"));
                            } else {
                                char::from_u32(u32::from(code)).ok_or_else(|| self.err("invalid unicode scalar"))?
                            }
                        }
                        _ => return Err(self.err("unknown escape sequence")),
                    };
                    let mut buf = [0u8; 4];
                    with alloc = self.scratch {
                        self.doc.strings.try_extend_from_slice(ch.encode_utf8(&mut buf).as_bytes())
                    }?;
                }
                _ => return Err(self.err("unescaped control character in string")),
            }
        }
        Err(self.err("unterminated string"))
    }

    fn parse_number(&mut self) -> Result<u32, GlbReadError> {
        let start = self.pos;
        let mut has_sign = false;
        let mut is_float = false;
        if self.peek() == Some(b'-') {
            has_sign = true;
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    return Err(self.err("leading zero in number"));
                }
            }
            Some(b'1'..=b'9') => {
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            Some(_) | None => return Err(self.err("invalid number")),
        }
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err(self.err("expected digit after '.'"));
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err(self.err("expected digit in exponent"));
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        let slice = self.text.get(start..self.pos).ok_or_else(|| self.err("invalid number span"))?;
        if !has_sign && !is_float {
            if let Ok(n) = slice.parse::<u64>() {
                return self.push_val(JVal::Uint(n));
            }
        }
        let Ok(f) = slice.parse::<f64>() else {
            return Err(self.err("unparseable float"));
        };
        if !f.is_finite() {
            return Err(self.err("non-finite number"));
        }
        self.push_val(JVal::Float(f))
    }
}

// ---------------------------------------------------------------------------------------------
// glTF bufferViews, accessors, and meshes.

#[derive(Clone, Copy)]
struct RawView {
    offset: usize,
    length: usize,
    stride: Option<usize>,
}

#[derive(Clone, Copy)]
struct RawAcc {
    // Absolute BIN offset. The complete strided range is checked when parsed.
    offset: usize,
    component: u64,
    normalized: bool,
    count: u32,
    comps: u32,
    comp_size: usize,
    stride: usize,
}

fn component_size(component: u64) -> Option<usize> {
    match component {
        BYTE | UNSIGNED_BYTE => Some(1),
        SHORT | UNSIGNED_SHORT => Some(2),
        UNSIGNED_INT | FLOAT => Some(4),
        _ => None,
    }
}

fn type_comps(kind: &str) -> Option<u32> {
    match kind {
        "SCALAR" => Some(1),
        "VEC2" => Some(2),
        "VEC3" => Some(3),
        "VEC4" => Some(4),
        _ => None,
    }
}

fn read_component_norm(bin: &[u8], at: usize, acc: RawAcc) -> Result<f64, GlbReadError> {
    let raw = match acc.component {
        BYTE => f64::from(i8::from_le_bytes(read_bytes(bin, at)?)),
        UNSIGNED_BYTE => f64::from(u8::from_le_bytes(read_bytes(bin, at)?)),
        SHORT => f64::from(i16::from_le_bytes(read_bytes(bin, at)?)),
        UNSIGNED_SHORT => f64::from(u16::from_le_bytes(read_bytes(bin, at)?)),
        UNSIGNED_INT => f64::from(le32(bin, at)?),
        FLOAT => f64::from(f32::from_le_bytes(read_bytes(bin, at)?)),
        _ => return Err(GlbReadError::InvalidStructure { why: "unknown component type" }),
    };
    if !acc.normalized {
        return Ok(raw);
    }
    Ok(match acc.component {
        BYTE => (raw / 127.0).max(-1.0),
        UNSIGNED_BYTE => raw / 255.0,
        SHORT => (raw / 32767.0).max(-1.0),
        UNSIGNED_SHORT => raw / 65535.0,
        _ => raw,
    })
}

fn read_index_u32(bin: &[u8], at: usize, component: u64) -> Result<u32, GlbReadError> {
    match component {
        UNSIGNED_BYTE => Ok(u32::from(u8::from_le_bytes(read_bytes(bin, at)?))),
        UNSIGNED_SHORT => Ok(u32::from(u16::from_le_bytes(read_bytes(bin, at)?))),
        UNSIGNED_INT => le32(bin, at),
        _ => Err(GlbReadError::InvalidStructure { why: "invalid index component" }),
    }
}

fn record<T: Copy>(rows: &[T], i: usize, what: &'static str) -> Result<T, GlbReadError> {
    rows.get(i).copied().ok_or(GlbReadError::OutOfRange { what, index: i.widen_to(), len: rows.len() })
}

fn ref_index(index: u64, len: usize, what: &'static str) -> Result<usize, GlbReadError> {
    let Ok(i) = index.narrow::<usize>() else {
        return Err(GlbReadError::OutOfRange { what, index, len });
    };
    if i < len { Ok(i) } else { Err(GlbReadError::OutOfRange { what, index, len }) }
}

fn fixed_f64<const N: usize>(doc: &JDoc, obj: u32, key: &str, why: &'static str) -> Result<Option<[f64; N]>, GlbReadError> {
    let Some(id) = doc.get(obj, key) else {
        return Ok(None);
    };
    let Some(arr) = doc.as_arr(id) else {
        return Err(GlbReadError::InvalidStructure { why });
    };
    if arr.len() != N {
        return Err(GlbReadError::InvalidStructure { why });
    }
    let mut out = [0.0; N];
    for (dst, &item) in out.iter_mut().zip(arr) {
        let Some(v) = doc.as_f64(item) else {
            return Err(GlbReadError::InvalidStructure { why });
        };
        *dst = v;
    }
    Ok(Some(out))
}

#[derive(Clone, Copy)]
struct RawPrim {
    position: usize,
    normal: Option<usize>,
    texcoord: Option<usize>,
    tangent: Option<usize>,
    colour: Option<usize>,
    indices: Option<usize>,
    material: MaterialRole,
}

// Each mesh instance owns its decoded columns, even when accessors are reused.
struct MeshBudget {
    used: u64,
    most: u64,
}

impl MeshBudget {
    fn charge(&mut self, bytes: u64) -> Result<(), GlbReadError> {
        // Both prior use and each column count fit u32; each row is at most 48 bytes.
        self.used += bytes;
        if self.used > self.most {
            return Err(GlbReadError::TooLarge { bytes: self.used, most: self.most });
        }
        Ok(())
    }
}

struct ReadCtx<'b, 's> {
    bin: &'b [u8],
    accs: &'b [RawAcc],
    meshes: &'b [(u32, u32)],
    prims: &'b [RawPrim],
    up: Up,
    scratch: Alloc<'s>,
}

impl ReadCtx<'_, '_> {
    fn primitives(&self, mesh: usize) -> Result<&[RawPrim], GlbReadError> {
        let (start, end) = record(self.meshes, mesh, "mesh")?;
        self.prims.get(idx(start)..idx(end)).ok_or(GlbReadError::InvalidStructure { why: "bad primitive range" })
    }

    fn accessor(&self, id: usize) -> Result<RawAcc, GlbReadError> {
        record(self.accs, id, "accessor")
    }

    fn read_attribute<const N: usize>(
        &self,
        acc: RawAcc,
        shared: bool,
        out: &mut MeshColumnMut<'_, [f32; N]>,
        convert: impl Fn([f64; N]) -> Result<[f32; N], GlbReadError>,
    ) -> Result<(), GlbReadError> {
        if shared {
            out.try_reserve(idx(acc.count))?;
        }
        for v in 0..acc.count {
            let start = acc.offset + idx(v) * acc.stride;
            let mut values = [0.0; N];
            for (i, value) in values.iter_mut().enumerate() {
                *value = read_component_norm(self.bin, start + i * acc.comp_size, acc)?;
            }
            if values.iter().any(|v| !v.is_finite()) {
                return Err(GlbReadError::InvalidStructure { why: "non-finite vertex attribute" });
            }
            out.try_push(convert(values)?)?;
        }
        Ok(())
    }

    fn read_prim_triangles(
        &self,
        prim: RawPrim,
        base_vertex: u32,
        local_vertices: u32,
        part_id: PartId,
        mesh_id: u32,
        vecs: &mut MeshColumnsMut<'_>,
    ) -> Result<(), GlbReadError> {
        let role = prim.material;
        let bad = |why| GlbReadError::BadMesh { mesh: mesh_id, why };
        let indices = prim.indices.map(|i| self.accessor(i)).transpose()?;
        let count = indices.map_or(local_vertices, |acc| acc.count);
        if count % 3 != 0 {
            return Err(bad(if indices.is_some() {
                "index count not a multiple of 3"
            } else {
                "non-indexed vertex count not a multiple of 3"
            }));
        }
        for t in 0..count / 3 {
            let tri = if let Some(acc) = indices {
                let mut tri = [0u32; 3];
                for (c, corner) in (0..3u32).zip(&mut tri) {
                    let off = acc.offset + idx(3 * t + c) * acc.stride;
                    let v = read_index_u32(self.bin, off, acc.component)?;
                    if v >= local_vertices {
                        return Err(bad("triangle index past vertex count"));
                    }
                    *corner = base_vertex.checked_add(v).ok_or(bad("vertex index overflow"))?;
                }
                tri
            } else {
                let i0 = base_vertex + 3 * t;
                [i0, i0 + 1, i0 + 2]
            };
            vecs.triangles.try_push(tri)?;
            vecs.parts.try_push(part_id)?;
            vecs.roles.try_push(role)?;
        }
        Ok(())
    }

    fn build_mesh<'a>(
        &self,
        mesh_idx: usize,
        part_id: PartId,
        dequant: Option<([f64; 3], [f64; 3])>,
        alloc: Alloc<'a>,
        budget: &mut MeshBudget,
        materials: &mut cap::Vec<LoadedMaterial>,
    ) -> Result<Mesh<'a>, GlbReadError> {
        let mesh_id = count32(mesh_idx)?;
        let prims = self.primitives(mesh_idx)?;
        let empty = GlbReadError::BadMesh { mesh: mesh_id, why: "mesh has no primitives" };
        let first = prims.first().ok_or(empty)?;
        let shared = prims.iter().all(|p| {
            p.position == first.position
                && p.normal == first.normal
                && p.texcoord == first.texcoord
                && p.tangent == first.tangent
                && p.colour == first.colour
        });

        let mut columns = MeshVecs::new(alloc);
        let mut vecs = columns.columns_mut();

        let all_uv = prims.iter().all(|p| p.texcoord.is_some());
        let all_tan = prims.iter().all(|p| p.tangent.is_some());
        let has_colour = prims.iter().any(|p| p.colour.is_some());
        let all_norm = prims.iter().all(|p| p.normal.is_some());
        // Each group shares one vertex buffer. Mixed accessors require a fresh base per primitive.
        for group in prims.chunks(if shared { prims.len() } else { 1 }) {
            let prim = group.first().ok_or(empty)?;
            let base_vertex = count32(vecs.positions.as_slice().len())?;
            let pos = self.accessor(prim.position)?;
            let nv = pos.count;
            let vertex_bytes = 24 + if all_uv { 8 } else { 0 } + if all_tan { 16 } else { 0 }
                + if has_colour { 4 } else { 0 };
            budget.charge(u64::from(nv) * vertex_bytes)?;
            for p in group {
                let count = p.indices.map(|id| self.accessor(id)).transpose()?.map_or(nv, |acc| acc.count);
                // Triangle indices, part ID and material role.
                budget.charge(u64::from(count / 3) * 20)?;
                // Only a missing material can name the slot after the original palette.
                // Allocate it once, when actually drawn, so collider hulls do not add roles.
                if idx(p.material.0) == materials.len() {
                    push_loaded(materials, LoadedMaterial {
                        name: cap::String::new(),
                        base_colour: [1.0; 4],
                        metallic: 1.0,
                        roughness: 1.0,
                        emissive: [0.0; 3],
                        emissive_strength: None,
                        clearcoat: None,
                        double_sided: false,
                        textures: MaterialTextures::NONE,
                    }, alloc)?;
                }
            }
            // Mixed primitives append separate buffers, including for implicit triangle indices.
            if base_vertex.checked_add(nv).is_none() {
                return Err(GlbReadError::BadMesh { mesh: mesh_id, why: "vertex index overflow" });
            }
            let dequant = dequant.filter(|_| pos.component != FLOAT);
            if pos.component == FLOAT {
                if shared {
                    vecs.positions.try_reserve(idx(nv))?;
                }
                for v in 0..nv {
                    let start = pos.offset + idx(v) * pos.stride;
                    let mut p = [0.0_f32; 3];
                    for (i, value) in p.iter_mut().enumerate() {
                        *value = f32::from_le_bytes(read_bytes(self.bin, start + i * pos.comp_size)?);
                    }
                    if p.iter().any(|v| !v.is_finite()) {
                        return Err(GlbReadError::BadMesh { mesh: mesh_id, why: "non-finite position" });
                    }
                    vecs.positions.try_push(unturn_p3(p, self.up))?;
                }
            } else {
                let (offset, scale) = dequant.unwrap_or(([0.0; 3], [1.0; 3]));
                // Positions use f32, so reject scales that narrow to zero or infinity
                // before using their reciprocals for inverse-transpose normals.
                let scale = narrow(scale);
                let offset = narrow(offset);
                if scale.iter().any(|&v| !v.is_finite() || v <= 0.0) || offset.iter().any(|v| !v.is_finite()) {
                    return Err(GlbReadError::BadMesh { mesh: mesh_id, why: "invalid dequantization transform" });
                }
                self.read_attribute(pos, shared, &mut vecs.positions, |q| {
                    let [x, y, z] = narrow(q);
                    let [sx, sy, sz] = scale;
                    let [ox, oy, oz] = offset;
                    let p = [x * sx + ox, y * sy + oy, z * sz + oz];
                    if p.iter().any(|v| !v.is_finite()) {
                        return Err(GlbReadError::BadMesh { mesh: mesh_id, why: "dequantized position overflow" });
                    }
                    Ok(unturn_p3(p, self.up))
                })?;
            }
            if let Some(id) = prim.normal.filter(|_| all_norm) {
                self.read_attribute(self.accessor(id)?, shared, &mut vecs.normals, |n| {
                    let n = if let Some((_, scale)) = dequant {
                        let bad = |why| GlbReadError::BadMesh { mesh: mesh_id, why };
                        let [x, y, z] = n;
                        let [sx, sy, sz] = scale;
                        let scaled = [x / sx, y / sy, z / sz];
                        narrow(unit(scaled).ok_or(bad("zero quantized normal"))?)
                    } else {
                        narrow(n)
                    };
                    Ok(unturn_p3(n, self.up))
                })?;
            }
            if let Some(id) = prim.texcoord.filter(|_| all_uv) {
                self.read_attribute(self.accessor(id)?, shared, &mut vecs.uvs, |[u, v]| {
                    let [u, v, _] = narrow([u, v, 0.0]);
                    Ok([plus_zero(u), plus_zero(v)])
                })?;
            }
            if let Some(id) = prim.tangent.filter(|_| all_tan) {
                self.read_attribute(self.accessor(id)?, shared, &mut vecs.tangents, |[x, y, z, w]| {
                    if (w != 1.0 && w != -1.0) || [x, y, z] == [0.0; 3] {
                        return Err(GlbReadError::BadMesh { mesh: mesh_id, why: "invalid tangent direction or handedness" });
                    }
                    let xyz = if let Some((_, scale)) = dequant {
                        let [sx, sy, sz] = scale;
                        let scaled = [x * sx, y * sy, z * sz];
                        narrow(unit(scaled).ok_or(GlbReadError::BadMesh { mesh: mesh_id, why: "bad quantized tangent" })?)
                    } else {
                        narrow([x, y, z])
                    };
                    let [x, y, z] = unturn_p3(xyz, self.up);
                    Ok([x, y, z, if w > 0.0 { 1.0 } else { -1.0 }])
                })?;
            }
            if has_colour {
                // Missing colours multiply by white. RGB accessors have implicit opaque alpha.
                vecs.colours.try_reserve(idx(nv))?;
                for v in 0..nv {
                    let mut rgba = [255u8; 4];
                    if let Some(id) = prim.colour {
                        let acc = self.accessor(id)?;
                        let start = acc.offset + idx(v) * acc.stride;
                        for (i, channel) in rgba.iter_mut().take(idx(acc.comps)).enumerate() {
                            let x = read_component_norm(self.bin, start + i * acc.comp_size, acc)?;
                            if !x.is_finite() || !(0.0..=1.0).contains(&x) {
                                return Err(GlbReadError::BadMesh { mesh: mesh_id, why: "COLOR_0 outside [0,1]" });
                            }
                            let byte = exact_uint53(round_even(x * 255.0))
                                .ok_or(GlbReadError::BadMesh { mesh: mesh_id, why: "invalid colour" })?;
                            *channel = crate::checked_int(byte, GlbReadError::BadMesh {
                                mesh: mesh_id, why: "colour overflow",
                            })?;
                        }
                    }
                    vecs.colours.try_push(rgba)?;
                }
            }
            for &p in group {
                self.read_prim_triangles(p, base_vertex, nv, part_id, mesh_id, &mut vecs)?;
            }
        }
        if !all_norm {
            synthesize_normals(vecs.positions.as_slice(), vecs.triangles.as_slice(), self.scratch, &mut vecs.normals)?;
        }

        Mesh::new(columns).map_err(GlbReadError::Shape)
    }
}

/// Area-weighted vertex normals for external glTF primitives that omit `NORMAL` (glTF §3.7.2.1).
fn synthesize_normals(
    positions: &[P3],
    triangles: &[[u32; 3]],
    scratch: Alloc<'_>,
    out: &mut MeshColumnMut<'_, P3>,
) -> Result<(), GlbReadError> {
    let mut accum = crate::work_vec::<[f64; 3]>(positions.len(), scratch)?;
    for _ in 0..positions.len() {
        with alloc = scratch { accum.try_push([0.0; 3]) }.map_err(|r| r.why)?;
    }
    for &[i0, i1, i2] in triangles {
        let a = wide(record(positions, idx(i0), "triangle vertex")?);
        let b = wide(record(positions, idx(i1), "triangle vertex")?);
        let c = wide(record(positions, idx(i2), "triangle vertex")?);
        let n = cross(sub(b, a), sub(c, a));
        for v in [i0, i1, i2] {
            let vi = idx(v);
            let dst = accum.get_mut(vi).ok_or(GlbReadError::InvalidStructure { why: "missing vertex normal" })?;
            *dst = add(*dst, n);
        }
    }
    out.try_reserve(positions.len())?;
    for &n in accum.iter() {
        let dir = match unit(n) {
            Some(u) => plus_zeros(narrow(u)),
            None => [0.0, 0.0, 1.0],
        };
        out.try_push(dir)?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Raw node metadata extracted from glTF JSON.

#[derive(Clone, Copy)]
struct RawLod {
    mesh: usize,
    error: Length,
    switch_distance: Length,
}

#[derive(Clone, Copy)]
struct RawNode<'j> {
    name: &'j str,
    children: (u32, u32),
    mesh: Option<usize>,
    has_matrix: bool,
    matrix: Matrix,
    translation: [f64; 3],
    rotation: [f64; 4],
    scale: [f64; 3],
    has_rotation: bool,
    has_extras: bool,
    dequantize: Option<([f64; 3], [f64; 3])>,
    mass: Option<MassFacts>,
    lods: (u32, u32),
}

/// Read a binary glTF 2.0 (`.glb`) into owned parts, meshes, materials, and decoded PNG images.
/// Across instances and LODs, decoded mesh columns may occupy up to eight times
/// `most_glb_bytes` (at most u32::MAX bytes). Images share the `most_pixels` budget.
/// Release the scene and all nested buffers with `scene.drop_with(opts.alloc)`.
pub fn read_glb<'a>(bytes: &[u8], opts: GlbReadOpts<'a, '_>) -> Result<LoadedGlb<'a>, GlbReadError> {
    decode_glb(bytes, opts, None)
}

/// Like [`read_glb`], retaining anisotropy, sheen, transmission, IOR and volume factors.
/// Release the result with `drop_with(opts.alloc)` to free both the scene and the extra factors.
pub fn read_glb_with_materials<'a>(bytes: &[u8], opts: GlbReadOpts<'a, '_>) -> Result<GlbWithMaterials<'a>, GlbReadError> {
    let mut factors = cap::Vec::new();
    match decode_glb(bytes, opts, Some(&mut factors)) {
        Ok(scene) => Ok(GlbWithMaterials { scene, factors }),
        Err(error) => {
            factors.drop_with(opts.alloc);
            Err(error)
        }
    }
}

fn decode_glb<'a>(
    bytes: &[u8],
    opts: GlbReadOpts<'a, '_>,
    mut factors: Option<&mut cap::Vec<ExtraFactors>>,
) -> Result<LoadedGlb<'a>, GlbReadError> {
    let s = opts.scratch;
    let a = opts.alloc;

    // 1. Container header & chunks.
    let most = u64::from(opts.limits.most_glb_bytes);
    if bytes.len().widen_to::<u64>() > most {
        return Err(GlbReadError::TooLarge { bytes: bytes.len().widen_to(), most });
    }
    if bytes.len() < 20 {
        return Err(GlbReadError::TooShort { len: bytes.len() });
    }
    if !bytes.starts_with(b"glTF") {
        return Err(GlbReadError::BadMagic);
    }
    let version = le32(bytes, 4)?;
    if version != 2 {
        return Err(GlbReadError::UnsupportedVersion { version });
    }
    let declared = le32(bytes, 8)?;
    if idx(declared) != bytes.len() {
        return Err(GlbReadError::LengthMismatch { declared, actual: bytes.len() });
    }
    let json_len = idx(le32(bytes, 12)?);
    if read_bytes::<4>(bytes, 16)? != *b"JSON" {
        return Err(GlbReadError::BadChunk { why: "first chunk is not JSON" });
    }
    if json_len == 0 || json_len % 4 != 0 || json_len > bytes.len() - 20 {
        return Err(GlbReadError::BadChunk { why: "invalid JSON chunk length" });
    }
    let json_bytes = bytes.get(20..20 + json_len).ok_or(GlbReadError::BadChunk { why: "truncated JSON" })?;
    let mut at = 20 + json_len;
    let mut bin: &[u8] = &[];
    let mut seen_bin = false;
    while at < bytes.len() {
        if bytes.len() - at < 8 {
            return Err(GlbReadError::BadChunk { why: "truncated chunk header" });
        }
        let chunk_len = idx(le32(bytes, at)?);
        let chunk_type = read_bytes::<4>(bytes, at + 4)?;
        if chunk_len % 4 != 0 || bytes.len() - at - 8 < chunk_len {
            return Err(GlbReadError::BadChunk { why: "invalid chunk length" });
        }
        let payload = bytes.get(at + 8..at + 8 + chunk_len)
            .ok_or(GlbReadError::BadChunk { why: "truncated chunk" })?;
        if chunk_type == *b"BIN\0" {
            if seen_bin {
                return Err(GlbReadError::BadChunk { why: "duplicate BIN chunk" });
            }
            seen_bin = true;
            bin = payload;
        }
        at += 8 + chunk_len;
    }

    // 2. Parse JSON root and validate glTF 2.0 header.
    let mut doc = guard(JDoc::new(), s);
    let root = JParser::parse(json_bytes, s, &mut doc)?;
    if doc.as_obj(root).is_none() {
        return Err(GlbReadError::InvalidStructure { why: "JSON root is not an object" });
    }
    let asset = doc.get(root, "asset").ok_or(GlbReadError::InvalidStructure { why: "missing asset" })?;
    let ver_str = doc
        .get(asset, "version")
        .and_then(|v| doc.as_str(v))
        .ok_or(GlbReadError::InvalidStructure { why: "missing asset.version" })?;
    if ver_str != "2.0" {
        return Err(GlbReadError::InvalidStructure { why: "asset.version is not 2.0" });
    }
    // Optional extensions have core fallbacks. Required ones can change even the geometry.
    // These material extensions are supported only in their scalar form. Optional
    // texture slots may be skipped, but a required one must never silently disappear.
    let extended = factors.is_some();
    let mut scalar_extensions: [(&str, &[&str], bool, bool); 7] = [
        ("KHR_materials_clearcoat", &["clearcoatTexture", "clearcoatRoughnessTexture", "clearcoatNormalTexture"], true, false),
        ("KHR_materials_emissive_strength", &[], true, false),
        ("KHR_materials_anisotropy", &["anisotropyTexture"], extended, false),
        ("KHR_materials_sheen", &["sheenColorTexture", "sheenRoughnessTexture"], extended, false),
        ("KHR_materials_transmission", &["transmissionTexture"], extended, false),
        ("KHR_materials_volume", &["thicknessTexture"], extended, false),
        ("KHR_materials_ior", &[], extended, false),
    ];
    for &id in doc.list(root, "extensionsRequired")? {
        let name = doc.as_str(id);
        if name != Some("KHR_mesh_quantization") {
            let Some(entry) = scalar_extensions.iter_mut().find(|entry| entry.2 && Some(entry.0) == name) else {
                return Err(GlbReadError::InvalidStructure { why: "unsupported required glTF extension" });
            };
            entry.3 = true;
        }
    }

    // 3. Buffers and bufferViews.
    let buffers = doc.list(root, "buffers")?;
    let buffer_len = match buffers {
        [] => 0usize,
        [buffer] => {
            let bl = doc.uint(*buffer, "byteLength")
                .ok_or(GlbReadError::InvalidStructure { why: "buffers[0].byteLength missing" })?;
            let bl_usize: usize = crate::checked_int(bl, GlbReadError::InvalidStructure {
                why: "buffers[0].byteLength out of range",
            })?;
            if bl_usize > bin.len() {
                return Err(GlbReadError::InvalidStructure { why: "buffers[0].byteLength exceeds BIN chunk" });
            }
            bl_usize
        }
        [_, _, ..] => return Err(GlbReadError::InvalidStructure { why: "GLB supports at most one buffer" }),
    };

    let raw_views_json = doc.list(root, "bufferViews")?;
    let mut views = crate::work_vec::<RawView>(raw_views_json.len().min(MAX_INITIAL_ROWS), s)?;
    for &vj in raw_views_json {
        let buf = doc.uint(vj, "buffer")
            .ok_or(GlbReadError::InvalidStructure { why: "bufferView.buffer missing" })?;
        ref_index(buf, buffers.len(), "bufferView.buffer")?;
        let offset = match doc.get(vj, "byteOffset") {
            Some(v) => {
                let bad = GlbReadError::InvalidStructure { why: "bad bufferView.byteOffset" };
                crate::checked_int::<_, usize, _>(doc.as_u64(v).ok_or(bad)?, bad)?
            }
            None => 0,
        };
        let bad_length = GlbReadError::InvalidStructure { why: "bad bufferView.byteLength" };
        let length = crate::checked_int(doc.uint(vj, "byteLength").ok_or(bad_length)?, bad_length)?;
        let end = offset
            .checked_add(length)
            .ok_or(GlbReadError::InvalidStructure { why: "bufferView range overflow" })?;
        if length == 0 || end > buffer_len {
            return Err(GlbReadError::InvalidStructure { why: "bufferView past buffer" });
        }
        let stride = match doc.get(vj, "byteStride") {
            None => None,
            Some(v) => {
                let bad = GlbReadError::InvalidStructure { why: "bad bufferView.byteStride" };
                let st: usize = crate::checked_int(doc.as_u64(v).ok_or(bad)?, bad)?;
                if !(4..=252).contains(&st) || st % 4 != 0 {
                    return Err(GlbReadError::InvalidStructure { why: "bufferView.byteStride out of range" });
                }
                Some(st)
            }
        };
        with alloc = s { views.try_push(RawView { offset, length, stride }) }.map_err(|r| r.why)?;
    }

    // 4. Accessors.
    let raw_accs_json = doc.list(root, "accessors")?;
    let mut accs = crate::work_vec::<RawAcc>(raw_accs_json.len().min(MAX_INITIAL_ROWS), s)?;
    for (ai, &aj) in raw_accs_json.iter().enumerate() {
        let acc_id = count32(ai)?;
        let bad = |why| GlbReadError::BadAccessor { accessor: acc_id, why };
        if doc.get(aj, "sparse").is_some() {
            return Err(bad("sparse accessors are not supported"));
        }
        let view_u = doc.uint(aj, "bufferView").ok_or(bad("missing bufferView"))?;
        let view = ref_index(view_u, views.len(), "accessor.bufferView")?;
        let component = doc.uint(aj, "componentType").ok_or(bad("missing componentType"))?;
        let comp_size = component_size(component).ok_or(bad("unknown componentType"))?;
        let comps = doc
            .get(aj, "type")
            .and_then(|v| doc.as_str(v))
            .and_then(type_comps)
            .ok_or(bad("unknown accessor type"))?;
        let count_u = doc.uint(aj, "count").ok_or(bad("missing count"))?;
        let count: u32 = crate::checked_int(count_u, bad("count exceeds u32"))?;
        if count == 0 {
            return Err(bad("zero count"));
        }
        let offset = match doc.get(aj, "byteOffset") {
            Some(v) => crate::checked_int::<_, usize, _>(
                doc.as_u64(v).ok_or(bad("bad byteOffset"))?, bad("byteOffset exceeds usize"),
            )?,
            None => 0,
        };
        let normalized = match doc.get(aj, "normalized") {
            Some(v) => doc.as_bool(v).ok_or(bad("normalized not a bool"))?,
            None => false,
        };
        if normalized && matches!(component, FLOAT | UNSIGNED_INT) {
            return Err(bad("only byte and short components can be normalized"));
        }
        let vrec = record(&views, view, "accessor.bufferView")?;
        if offset % comp_size != 0 || vrec.offset % comp_size != 0 {
            return Err(bad("misaligned accessor"));
        }
        let elem_bytes = idx(comps) * comp_size;
        let stride = vrec.stride.unwrap_or(elem_bytes);
        if stride < elem_bytes {
            return Err(bad("stride smaller than element size"));
        }
        let need = idx(count - 1)
            .checked_mul(stride)
            .and_then(|n| n.checked_add(elem_bytes))
            .and_then(|n| n.checked_add(offset))
            .ok_or(bad("byte range overflow"))?;
        if need > vrec.length {
            return Err(bad("accessor exceeds bufferView"));
        }
        let offset = vrec.offset + offset;
        with alloc = s { accs.try_push(RawAcc { offset, component, normalized, count, comps, comp_size, stride }) }
            .map_err(|r| r.why)?;
    }

    // 5. Embedded PNG images, textures, and materials.
    let mut image_limits = opts.limits;
    let images_json = doc.list(root, "images")?;
    let mut scene = guard(
        LoadedGlb { parts: cap::Vec::new(), materials: cap::Vec::new(), images: cap::Vec::new() },
        a,
    );
    let LoadedGlb { parts, materials, images } = &mut *scene;
    with alloc = a { images.try_reserve(images_json.len().min(MAX_INITIAL_ROWS)) }?;
    for (ii, &ij) in images_json.iter().enumerate() {
        let img_id = count32(ii)?;
        if let Some(mime) = doc.get(ij, "mimeType") {
            let mime_str = doc.as_str(mime).ok_or(GlbReadError::InvalidStructure { why: "image.mimeType not a string" })?;
            if mime_str != "image/png" {
                return Err(GlbReadError::InvalidStructure { why: "only image/png embedded images are supported" });
            }
        }
        let bv_u = doc.uint(ij, "bufferView")
            .ok_or(GlbReadError::InvalidStructure { why: "image missing bufferView" })?;
        let bv = ref_index(bv_u, views.len(), "image.bufferView")?;
        let vrec = record(&views, bv, "image.bufferView")?;
        let img_bytes = bin.get(vrec.offset..vrec.offset + vrec.length)
            .ok_or(GlbReadError::BadChunk { why: "truncated image" })?;
        let decoded = decode_png(img_bytes, image_limits, a, s).map_err(|error| GlbReadError::Png { image: img_id, error })?;
        image_limits.most_pixels -= u64::from(decoded.width) * u64::from(decoded.height);
        push_loaded(images, loaded_image(decoded, a)?, a)?;
    }

    let textures_json = doc.list(root, "textures")?;
    let mut tex_to_image = crate::work_vec::<u32>(textures_json.len().min(MAX_INITIAL_ROWS), s)?;
    for &tj in textures_json {
        let src_u = doc.uint(tj, "source")
            .ok_or(GlbReadError::InvalidStructure { why: "texture missing source" })?;
        let src = ref_index(src_u, images.len(), "texture.source")?;
        with alloc = s { tex_to_image.try_push(count32(src)?) }.map_err(|r| r.why)?;
    }

    let resolve_tex = |obj: u32, key: &str| -> Result<Option<u32>, GlbReadError> {
        let Some(info) = doc.get(obj, key) else {
            return Ok(None);
        };
        let ti = doc.uint(info, "index")
            .ok_or(GlbReadError::InvalidStructure { why: "textureInfo missing index" })?;
        let idx_t = ref_index(ti, tex_to_image.len(), "textureInfo.index")?;
        Ok(Some(record(&tex_to_image, idx_t, "textureInfo.index")?))
    };

    let materials_json = doc.list(root, "materials")?;
    count32(materials_json.len())?;
    with alloc = a { materials.try_reserve(materials_json.len().min(MAX_INITIAL_ROWS)) }?;
    for &mj in materials_json {
        let name_str = doc.get(mj, "name").and_then(|v| doc.as_str(v)).unwrap_or("");
        let mut base_colour = [1.0; 4];
        let mut metallic = 1.0;
        let mut roughness = 1.0;
        let mut textures = MaterialTextures::NONE;
        if let Some(pbr) = doc.get(mj, "pbrMetallicRoughness") {
            base_colour = fixed_f64(&doc, pbr, "baseColorFactor", "bad baseColorFactor")?.unwrap_or(base_colour);
            metallic = doc.factor(pbr, "metallicFactor", metallic, "bad metallicFactor")?;
            roughness = doc.factor(pbr, "roughnessFactor", roughness, "bad roughnessFactor")?;
            textures.base_colour = resolve_tex(pbr, "baseColorTexture")?;
            textures.metallic_roughness = resolve_tex(pbr, "metallicRoughnessTexture")?;
        }
        if let Some(nt) = doc.get(mj, "normalTexture") {
            let ti = doc.uint(nt, "index")
                .ok_or(GlbReadError::InvalidStructure { why: "normalTexture missing index" })?;
            let idx_t = ref_index(ti, tex_to_image.len(), "normalTexture.index")?;
            textures.normal = Some(record(&tex_to_image, idx_t, "normalTexture.index")?);
            textures.normal_scale = doc.factor(nt, "scale", textures.normal_scale, "bad normalTexture.scale")?;
            if textures.normal_scale < 0.0 {
                return Err(GlbReadError::InvalidStructure { why: "negative normalTexture.scale" });
            }
        }
        let emissive = fixed_f64::<3>(&doc, mj, "emissiveFactor", "bad emissiveFactor")?.unwrap_or([0.0; 3]);
        let double_sided = match doc.get(mj, "doubleSided") {
            Some(v) => doc.as_bool(v).ok_or(GlbReadError::InvalidStructure { why: "bad doubleSided" })?,
            None => false,
        };
        let mut clearcoat = None;
        let mut emissive_strength = None;
        let mut extra = ExtraFactors { index: materials.len(), anisotropy: None, sheen: None, transmission: None };
        if let Some(ext) = doc.get(mj, "extensions") {
            if doc.as_obj(ext).is_none() {
                return Err(GlbReadError::InvalidStructure { why: "material extensions must be an object" });
            }
            for &(name, slots, _, mandatory) in &scalar_extensions {
                if let Some(value) = doc.get(ext, name) {
                    if doc.as_obj(value).is_none() {
                        return Err(GlbReadError::InvalidStructure { why: "material extension must be an object" });
                    }
                    if mandatory && slots.iter().any(|&key| doc.get(value, key).is_some()) {
                        return Err(GlbReadError::InvalidStructure { why: "unsupported required material texture" });
                    }
                }
            }
            if let Some(cc) = doc.get(ext, "KHR_materials_clearcoat") {
                clearcoat = Some(Clearcoat {
                    factor: doc.factor(cc, "clearcoatFactor", 0.0, "bad clearcoatFactor")?,
                    roughness: doc.factor(cc, "clearcoatRoughnessFactor", 0.0, "bad clearcoatRoughnessFactor")?,
                });
            }
            if let Some(es) = doc.get(ext, "KHR_materials_emissive_strength") {
                emissive_strength = Some(doc.factor(es, "emissiveStrength", 1.0, "bad emissiveStrength")?);
            }
            if let Some(an) = doc.get(ext, "KHR_materials_anisotropy") {
                extra.anisotropy = Some(Anisotropy {
                    strength: doc.factor(an, "anisotropyStrength", 0.0, "bad anisotropyStrength")?,
                    rotation: doc.factor(an, "anisotropyRotation", 0.0, "bad anisotropyRotation")?,
                });
            }
            if let Some(sh) = doc.get(ext, "KHR_materials_sheen") {
                extra.sheen = Some(Sheen {
                    colour: fixed_f64(&doc, sh, "sheenColorFactor", "bad sheenColorFactor")?.unwrap_or([0.0; 3]),
                    roughness: doc.factor(sh, "sheenRoughnessFactor", 0.0, "bad sheenRoughnessFactor")?,
                });
            }
            let transmission = doc.get(ext, "KHR_materials_transmission");
            let ior = doc.get(ext, "KHR_materials_ior");
            let volume = doc.get(ext, "KHR_materials_volume");
            if transmission.is_some() || ior.is_some() || volume.is_some() {
                let mut tr = Transmission { factor: 0.0, .. };
                if let Some(t) = transmission {
                    tr.factor = doc.factor(t, "transmissionFactor", 0.0, "bad transmissionFactor")?;
                }
                if let Some(i) = ior {
                    tr.ior = doc.factor(i, "ior", tr.ior, "bad ior")?;
                }
                if let Some(v) = volume {
                    tr.thickness = doc.factor(v, "thicknessFactor", tr.thickness, "bad thicknessFactor")?;
                    tr.attenuation_colour = fixed_f64(&doc, v, "attenuationColor", "bad attenuationColor")?
                        .unwrap_or(tr.attenuation_colour);
                    if let Some(distance) = doc.get(v, "attenuationDistance") {
                        // Only omission denotes infinite distance (stored internally as zero).
                        tr.attenuation_distance = doc.as_f64(distance).filter(|&d| d > 0.0)
                            .ok_or(GlbReadError::InvalidStructure { why: "bad attenuationDistance" })?;
                    }
                }
                extra.transmission = Some(tr);
            }
        }
        let material = LoadedMaterial {
            name: with alloc = a { cap::String::try_from_str(name_str) }?,
            base_colour,
            metallic,
            roughness,
            emissive,
            emissive_strength,
            clearcoat,
            double_sided,
            textures,
        };
        let material = guard(material, a);
        let mut scalar = material.as_material();
        extra.apply(&mut scalar);
        crate::glb::check_material(&scalar).map_err(|field| {
            let why = match field {
                MaterialField::BaseColour => "baseColorFactor out of range",
                MaterialField::Metallic => "metallicFactor out of range",
                MaterialField::Roughness => "roughnessFactor out of range",
                MaterialField::Emissive => "emissiveFactor out of range",
                MaterialField::EmissiveStrength => "emissiveStrength out of range",
                MaterialField::Clearcoat => "clearcoatFactor out of range",
                MaterialField::ClearcoatRoughness => "clearcoatRoughnessFactor out of range",
                MaterialField::NormalScale => "normalTexture.scale out of range",
                MaterialField::Anisotropy => "anisotropy out of range",
                MaterialField::Sheen => "sheen out of range",
                MaterialField::Transmission => "transmission out of range",
                MaterialField::OcclusionStrength => "occlusionTexture.strength out of range",
            };
            GlbReadError::InvalidStructure { why }
        })?;
        if extra.anisotropy.is_some() || extra.sheen.is_some() || extra.transmission.is_some() {
            if let Some(out) = factors.as_mut() {
                with alloc = a { out.try_push(extra) }.map_err(|r| r.why)?;
            }
        }
        push_loaded(materials, LinearGuard::dismiss(material), a)?;
    }

    // 6. Meshes and primitives metadata.
    let meshes_json = doc.list(root, "meshes")?;
    let mut meshes_meta = crate::work_vec::<(u32, u32)>(meshes_json.len().min(MAX_INITIAL_ROWS), s)?;
    let mut prims_meta = crate::work_vec::<RawPrim>(0, s)?;
    for (mi, &mj) in meshes_json.iter().enumerate() {
        let mesh_id = count32(mi)?;
        let bad = |why| GlbReadError::BadMesh { mesh: mesh_id, why };
        let prims_json = doc.list(mj, "primitives")?;
        if prims_json.is_empty() {
            return Err(bad("mesh has no primitives"));
        }
        let p_start = count32(prims_meta.len())?;
        for &pj in prims_json {
            if let Some(mode) = doc.get(pj, "mode") {
                let m = doc.as_u64(mode).ok_or(bad("bad primitive mode"))?;
                if m != 4 {
                    return Err(bad("only TRIANGLES (mode 4) primitives are supported"));
                }
            }
            let attrs = doc.get(pj, "attributes").ok_or(bad("primitive missing attributes"))?;
            let pos_u = doc.uint(attrs, "POSITION").ok_or(bad("primitive missing POSITION"))?;
            let position = ref_index(pos_u, accs.len(), "attributes.POSITION")?;
            let pos = record(&accs, position, "attributes.POSITION")?;
            if pos.comps != 3 {
                return Err(bad("POSITION accessor is not VEC3"));
            }
            let nv = pos.count;

            let attribute = |key: &str, comps, invalid, path, mismatch| {
                let Some(v) = doc.get(attrs, key) else {
                    return Ok(None);
                };
                let i = ref_index(doc.as_u64(v).ok_or(bad(invalid))?, accs.len(), path)?;
                let attr = record(&accs, i, path)?;
                if attr.comps != comps || attr.count != nv {
                    return Err(bad(mismatch));
                }
                Ok(Some(i))
            };
            let normal = attribute("NORMAL", 3, "bad NORMAL", "attributes.NORMAL", "NORMAL accessor mismatch")?;
            let texcoord = attribute(
                "TEXCOORD_0", 2, "bad TEXCOORD_0", "attributes.TEXCOORD_0", "TEXCOORD_0 accessor mismatch",
            )?;
            let tangent = attribute("TANGENT", 4, "bad TANGENT", "attributes.TANGENT", "TANGENT accessor mismatch")?;
            let colour = match doc.get(attrs, "COLOR_0") {
                Some(v) => {
                    let i = ref_index(doc.as_u64(v).ok_or(bad("bad COLOR_0"))?, accs.len(), "attributes.COLOR_0")?;
                    let c = record(&accs, i, "attributes.COLOR_0")?;
                    if c.count != nv || !matches!(c.comps, 3 | 4)
                        || !matches!((c.component, c.normalized), (FLOAT, false) | (UNSIGNED_BYTE | UNSIGNED_SHORT, true))
                    {
                        return Err(bad("COLOR_0 accessor mismatch"));
                    }
                    Some(i)
                }
                None => None,
            };
            let indices = match doc.get(pj, "indices") {
                Some(v) => {
                    let ii = ref_index(doc.as_u64(v).ok_or(bad("bad indices"))?, accs.len(), "primitive.indices")?;
                    let ia = record(&accs, ii, "primitive.indices")?;
                    if ia.comps != 1
                        || ia.normalized
                        || !matches!(ia.component, UNSIGNED_BYTE | UNSIGNED_SHORT | UNSIGNED_INT)
                    {
                        return Err(bad("indices accessor is not unsigned SCALAR"));
                    }
                    Some(ii)
                }
                None => None,
            };
            let material = match doc.get(pj, "material") {
                Some(v) => {
                    let mu = doc.as_u64(v).ok_or(bad("bad material"))?;
                    let m_idx = ref_index(mu, materials.len(), "primitive.material")?;
                    MaterialRole(count32(m_idx)?)
                }
                None => MaterialRole(count32(materials.len())?),
            };
            with alloc = s {
                prims_meta.try_push(RawPrim { position, normal, texcoord, tangent, colour, indices, material })
            }.map_err(|r| r.why)?;
        }
        let p_end = count32(prims_meta.len())?;
        with alloc = s { meshes_meta.try_push((p_start, p_end)) }.map_err(|r| r.why)?;
    }

    // 7. Nodes metadata.
    let nodes_json = doc.list(root, "nodes")?;
    // A part can have an extra dequantization node. Grow on demand for other scenes.
    let reserve = nodes_json.len().min(idx(opts.limits.most_parts).saturating_mul(2)).min(MAX_INITIAL_ROWS);
    let mut raw_nodes = crate::work_vec::<RawNode<'_>>(reserve, s)?;
    let mut node_children = crate::work_vec::<u32>(0, s)?;
    let mut raw_lods = crate::work_vec::<RawLod>(0, s)?;

    for &nj in nodes_json {
        let name = doc.get(nj, "name").and_then(|v| doc.as_str(v)).unwrap_or("");
        let c_start = count32(node_children.len())?;
        for &cj in doc.list(nj, "children")? {
            let cu = doc.as_u64(cj).ok_or(GlbReadError::InvalidStructure { why: "node child not an integer" })?;
            let ci = ref_index(cu, nodes_json.len(), "node.children")?;
            with alloc = s { node_children.try_push(count32(ci)?) }.map_err(|r| r.why)?;
        }
        let c_end = count32(node_children.len())?;

        let mesh = match doc.get(nj, "mesh") {
            Some(v) => {
                let mu = doc.as_u64(v).ok_or(GlbReadError::InvalidStructure { why: "node.mesh not an integer" })?;
                Some(ref_index(mu, meshes_meta.len(), "node.mesh")?)
            }
            None => None,
        };

        let mut has_matrix = false;
        let mut matrix = Matrix::IDENTITY;
        if let Some(m) = fixed_f64::<16>(&doc, nj, "matrix", "bad node.matrix")? {
            let [xx, yx, zx, wx, xy, yy, zy, wy, xz, yz, zz, wz, tx, ty, tz, w] = m;
            if [wx, wy, wz, w] != [0.0, 0.0, 0.0, 1.0]
                || ["translation", "rotation", "scale"].iter().any(|key| doc.get(nj, key).is_some())
            {
                return Err(GlbReadError::InvalidStructure { why: "non-affine matrix or mixed matrix and TRS" });
            }
            has_matrix = true;
            matrix = Matrix {
                linear: [[xx, xy, xz], [yx, yy, yz], [zx, zy, zz]],
                translation: [tx, ty, tz],
            };
        }
        let translation = fixed_f64::<3>(&doc, nj, "translation", "bad node.translation")?.unwrap_or([0.0; 3]);
        let rot_opt = fixed_f64::<4>(&doc, nj, "rotation", "bad node.rotation")?;
        let has_rotation = rot_opt.is_some();
        let rotation = rot_opt.unwrap_or([0.0, 0.0, 0.0, 1.0]);
        let norm2 = rotation.iter().fold(0.0, |sum, &x| sum + x * x);
        if (norm2 - 1.0).abs() > 2.1e-6 {
            return Err(GlbReadError::InvalidStructure { why: "node.rotation is not a unit quaternion" });
        }
        let scale = fixed_f64::<3>(&doc, nj, "scale", "bad node.scale")?.unwrap_or([1.0; 3]);

        let mut has_extras = false;
        let mut dequantize = None;
        let mut mass = None;
        let lod_start = count32(raw_lods.len())?;
        if let Some(ex) = doc.get(nj, "extras").filter(|&id| doc.as_obj(id).is_some()) {
            has_extras = true;
            if let Some(dq) = doc.get(ex, "dequantize") {
                let off = fixed_f64::<3>(&doc, dq, "translation", "bad extras.dequantize.translation")?.unwrap_or([0.0; 3]);
                let sc = fixed_f64::<3>(&doc, dq, "scale", "bad extras.dequantize.scale")?.unwrap_or([1.0; 3]);
                if sc.iter().any(|&x| x <= 0.0) {
                    return Err(GlbReadError::InvalidStructure { why: "non-positive extras.dequantize.scale" });
                }
                dequantize = Some((off, sc));
            }
            if let Some(m_val) = doc.get(ex, "mass").and_then(|v| doc.as_f64(v)) {
                let centre_gltf = fixed_f64::<3>(&doc, ex, "centre", "bad extras.centre")?.unwrap_or([0.0; 3]);
                let mut inertia_gltf = [[0.0; 3]; 3];
                if let Some(id) = doc.get(ex, "inertia") {
                    let in_arr = doc.as_arr(id).filter(|rows| rows.len() == 3)
                        .ok_or(GlbReadError::InvalidStructure { why: "bad extras.inertia" })?;
                    for (dst_row, &row_id) in inertia_gltf.iter_mut().zip(in_arr) {
                        let Some(row) = doc.as_arr(row_id) else {
                            return Err(GlbReadError::InvalidStructure { why: "bad extras.inertia row" });
                        };
                        if row.len() != 3 {
                            return Err(GlbReadError::InvalidStructure { why: "bad extras.inertia row length" });
                        }
                        for (dst, &cell) in dst_row.iter_mut().zip(row) {
                            *dst = doc
                                .as_f64(cell)
                                .ok_or(GlbReadError::InvalidStructure { why: "bad extras.inertia entry" })?;
                        }
                    }
                }
                mass = Some(MassFacts {
                    mass: m_val,
                    centre: unturn(centre_gltf, opts.up),
                    inertia: unturn_tensor(inertia_gltf, opts.up),
                });
            }
            for &lj in doc.list(ex, "lod")? {
                let lm_u = doc.uint(lj, "mesh")
                    .ok_or(GlbReadError::InvalidStructure { why: "extras.lod missing mesh" })?;
                let lm = ref_index(lm_u, meshes_meta.len(), "extras.lod.mesh")?;
                let error_m = doc
                    .get(lj, "error")
                    .and_then(|v| doc.as_f64(v))
                    .ok_or(GlbReadError::InvalidStructure { why: "extras.lod missing error" })?;
                let switch_m = doc
                    .get(lj, "switch_distance")
                    .and_then(|v| doc.as_f64(v))
                    .ok_or(GlbReadError::InvalidStructure { why: "extras.lod missing switch_distance" })?;
                // Check the strict nanometre grid bound before Length::m asserts it.
                let distance = |m: f64| {
                    if (0.0..9.223_372_036_854_775e18).contains(&(m * 1e9)) {
                        Ok(Length::m(m))
                    } else {
                        Err(GlbReadError::InvalidStructure { why: "LOD distance outside nanometre range" })
                    }
                };
                with alloc = s {
                    raw_lods.try_push(RawLod {
                        mesh: lm,
                        error: distance(error_m)?,
                        switch_distance: distance(switch_m)?,
                    })
                }.map_err(|r| r.why)?;
            }
        }
        let lod_end = count32(raw_lods.len())?;

        with alloc = s {
            raw_nodes.try_push(RawNode {
                name,
                children: (c_start, c_end),
                mesh,
                has_matrix,
                matrix,
                translation,
                rotation,
                scale,
                has_rotation,
                has_extras,
                dequantize,
                mass,
                lods: (lod_start, lod_end),
            })
        }.map_err(|r| r.why)?;
    }

    // 8. Reconstruct scene forest in parent-before-child DFS pre-order.
    let scenes_json = doc.list(root, "scenes")?;
    let mut roots = crate::work_vec::<u32>(0, s)?;
    if !scenes_json.is_empty() {
        let scene_idx_u = match doc.get(root, "scene") {
            Some(v) => doc.as_u64(v).ok_or(GlbReadError::InvalidStructure { why: "scene not an integer" })?,
            None => 0,
        };
        let scene_idx = ref_index(scene_idx_u, scenes_json.len(), "scene")?;
        let root_ids = doc.list(record(scenes_json, scene_idx, "scene")?, "nodes")?;
        if root_ids.len() > raw_nodes.len() {
            return Err(GlbReadError::InvalidStructure { why: "more scene roots than nodes" });
        }
        for &rj in root_ids {
            let ru = doc.as_u64(rj).ok_or(GlbReadError::InvalidStructure { why: "scenes.nodes item not an integer" })?;
            let ri = ref_index(ru, raw_nodes.len(), "scenes.nodes")?;
            with alloc = s { roots.try_push(count32(ri)?) }.map_err(|r| r.why)?;
        }
    } else if !raw_nodes.is_empty() {
        // Fallback when `scenes` is omitted: every node with no parent is a root.
        let mut has_parent = crate::work_vec::<bool>(raw_nodes.len(), s)?;
        for _ in 0..raw_nodes.len() {
            with alloc = s { has_parent.try_push(false) }.map_err(|r| r.why)?;
        }
        for &c in node_children.iter() {
            *has_parent.get_mut(idx(c)).ok_or(GlbReadError::InvalidStructure { why: "invalid child" })? = true;
        }
        for (i, &hp) in has_parent.iter().enumerate() {
            if !hp {
                with alloc = s { roots.try_push(count32(i)?) }.map_err(|r| r.why)?;
            }
        }
    }

    let ctx = ReadCtx { bin, accs: &accs, meshes: &meshes_meta, prims: &prims_meta, up: opts.up, scratch: s };
    let mut visited = crate::work_vec::<bool>(raw_nodes.len(), s)?;
    for _ in 0..raw_nodes.len() {
        with alloc = s { visited.try_push(false) }.map_err(|r| r.why)?;
    }
    let mut stack = crate::work_vec::<(u32, Option<u32>)>(roots.len(), s)?;
    for &r in roots.iter().rev() {
        with alloc = s { stack.try_push((r, None)) }.map_err(|r| r.why)?;
    }

    let mut budget = MeshBudget { used: 0, most: (most * 8).min(u64::from(u32::MAX)) };
    // world_matrix composes from leaf to root. Bound every contiguous suffix of
    // the ancestor path, including ones hidden by a small scale near the root.
    let mut bounds = crate::work_vec::<(f64, f64)>(0, s)?;
    while let Some((node_u, parent_part)) = stack.pop() {
        let ni = idx(node_u);
        let seen = visited.get_mut(ni).ok_or(GlbReadError::InvalidStructure { why: "invalid node" })?;
        if *seen {
            return Err(GlbReadError::InvalidStructure { why: "node graph is not a forest (cycle or shared child)" });
        }
        *seen = true;
        if parts.len() >= idx(opts.limits.most_parts) {
            return Err(GlbReadError::TooManyParts { parts: parts.len() + 1, most: opts.limits.most_parts });
        }
        let node = record(&raw_nodes, ni, "node")?;
        let kids = node_children.get(idx(node.children.0)..idx(node.children.1))
            .ok_or(GlbReadError::InvalidStructure { why: "invalid child range" })?;

        // Detect a quantized `.mesh` dequantization child node and fold it into this part.
        let mut collapsed_slot: Option<usize> = None;
        let mut main_mesh_idx = node.mesh;
        let mut main_dequant = node.dequantize;
        if main_mesh_idx.is_none() {
            for (slot, &kid_u) in kids.iter().enumerate() {
                let kid = record(&raw_nodes, idx(kid_u), "node child")?;
                let quantized = match kid.mesh {
                    Some(mi) => {
                        let mut all_quantized = true;
                        for prim in ctx.primitives(mi)? {
                            if ctx.accessor(prim.position)?.component == FLOAT {
                                all_quantized = false;
                                break;
                            }
                        }
                        all_quantized
                    }
                    None => false,
                };
                let is_mesh_child = quantized
                    && kid.children.0 == kid.children.1
                    && !kid.has_extras
                    && !kid.has_matrix
                    && !kid.has_rotation
                    // Keep reflections in the node transform, where consumers handle parity.
                    && kid.scale.iter().all(|&x| x > 0.0)
                    && kid.name.strip_suffix(".mesh") == Some(node.name);
                if is_mesh_child {
                    let seen = visited.get_mut(idx(kid_u))
                        .ok_or(GlbReadError::InvalidStructure { why: "invalid mesh child" })?;
                    if *seen {
                        return Err(GlbReadError::InvalidStructure { why: "shared mesh child" });
                    }
                    collapsed_slot = Some(slot);
                    *seen = true;
                    main_mesh_idx = kid.mesh;
                    main_dequant = Some((kid.translation, kid.scale));
                    break;
                }
            }
        }

        let part_idx_u = count32(parts.len())?;
        let part_id = PartId(part_idx_u);

        let transform = if node.has_matrix {
            Transform::Matrix(Matrix {
                linear: unturn_tensor(node.matrix.linear, opts.up),
                translation: unturn(node.matrix.translation, opts.up),
            })
        } else {
            Transform::Trs(Trs {
                translation: unturn(node.translation, opts.up),
                rotation: unturn_rotation(node.rotation, opts.up),
                scale: unturn_extent(node.scale, opts.up),
            })
        };

        let local = transform.to_matrix();
        let (linear, translation) = match parent_part {
            Some(p) => record(&bounds, idx(p), "parent transform")?,
            None => (1.0, 0.0),
        };
        let mut scale = 0.0_f64;
        for row in local.linear {
            for value in row {
                if !value.is_finite() {
                    return Err(GlbReadError::InvalidStructure { why: "local transform overflow" });
                }
                scale = scale.max(value.abs());
            }
        }
        // Bound the squared Euclidean operator norm by the largest absolute
        // row sum of A Aᵀ. Unlike multiplying row norms of A itself, this
        // stays at one for rotations, even in deep hierarchies.
        let mut gram_norm = 0.0_f64;
        if scale > 0.0 {
            let rows = local.linear.map(|row| row.map(|x| x / scale));
            for [a, b, c] in rows {
                let mut sum = 0.0;
                for [d, e, f] in rows {
                    sum += (a * d + b * e + c * f).abs();
                }
                gram_norm = gram_norm.max(sum);
            }
        }
        let norm = scale * blaze_cad_mesh::geom::sqrt(gram_norm);
        let [x, y, z] = local.translation;
        let offset = x.abs() + y.abs() + z.abs();
        let next_translation = translation + linear * offset;
        let next_linear = (linear * norm).max(1.0);
        // Leave a factor of two for roundoff during repeated composition.
        if next_linear > f64::MAX / 2.0 || next_translation > f64::MAX / 2.0 {
            return Err(GlbReadError::InvalidStructure { why: "world transform overflow" });
        }
        with alloc = s { bounds.try_push((next_linear, next_translation)) }.map_err(|r| r.why)?;
        let mesh = match main_mesh_idx {
            Some(mi) => Some(ctx.build_mesh(mi, part_id, main_dequant, a, &mut budget, materials)?),
            None => None,
        };

        let lod_slice = raw_lods.get(idx(node.lods.0)..idx(node.lods.1))
            .ok_or(GlbReadError::InvalidStructure { why: "invalid LOD range" })?;
        let mut lods = crate::work_vec(lod_slice.len().min(MAX_INITIAL_ROWS), a)?;
        for &lod in lod_slice {
            let lod_mesh = ctx.build_mesh(lod.mesh, part_id, node.dequantize, a, &mut budget, materials)?;
            let row = LoadedLod { mesh: lod_mesh, error: lod.error, switch_distance: lod.switch_distance };
            with alloc = a { lods.try_push(row) }.map_err(|r| r.why)?;
        }

        let name = with alloc = a { cap::String::try_from_str(node.name) }?;
        let part = LoadedPart {
            name,
            parent: parent_part,
            transform,
            mesh,
            lods: LinearGuard::dismiss(lods),
            mass: node.mass,
        };
        push_loaded(parts, part, a)?;

        // Push remaining children in reverse so DFS visits them in original scene order.
        // Every pending entry must name a distinct node outside the completed parts.
        let pending = kids.len() - usize::from(collapsed_slot.is_some());
        if parts.len().saturating_add(stack.len()).saturating_add(pending) > raw_nodes.len() {
            return Err(GlbReadError::InvalidStructure { why: "node graph is not a forest (cycle or shared child)" });
        }
        for (slot, &kid_u) in kids.iter().enumerate().rev() {
            if collapsed_slot != Some(slot) {
                with alloc = s { stack.try_push((kid_u, Some(part_idx_u))) }.map_err(|r| r.why)?;
            }
        }
    }

    if scenes_json.is_empty() && visited.iter().any(|&seen| !seen) {
        return Err(GlbReadError::InvalidStructure { why: "node cycle without a root" });
    }
    Ok(LinearGuard::dismiss(scene))
}
