//! Pure `#![no_std]` sans-IO binary glTF 2.0 (`.glb`) reader and deterministic skinned `.glb`
//! writer.
//!
//! - [`read_glb_skeleton_mesh`]: Reads a rigged binary glTF 2.0 character (`spacer.glb`) or rigid
//!   prop (`mag_boots.glb`, `wrist_unit.glb`), extracting positions, triangles, 57-joint skeleton
//!   hierarchy, `inverseBindMatrices`, and per-vertex `JOINTS_0` / `WEIGHTS_0` with zero external
//!   dependencies (uses `blaze-json`).
//! - [`write_skinned_glb`]: Emits a byte-for-byte deterministic skinned binary glTF 2.0 `.glb`
//!   carrying `POSITION`, `NORMAL`, `TEXCOORD_0`, `JOINTS_0`, `WEIGHTS_0`, semantic PBR materials
//!   (`mat_jacket`, `mat_trousers`, `mat_undershirt`, `mat_cordura`, `mat_leather`, `mat_metal`,
//!   `mat_dark`), and the full skeleton `skins[0]` + `nodes` hierarchy — directly consumable by
//!   ASTRA's `import_metahuman.py` with zero Blender in the loop!

#![blaze::sans_io]

use blaze_data::Value;
use blaze_int::Int;
use blaze_math::Vec3;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};
use blaze_text::Writes;

use crate::{BytePut, MAX_ELEMENTS, Scratch};
use crate::detail::{GarmentMesh, PanelKind};
use crate::fabric::Fabric;
use crate::{narrow_f32, push};

/// Errors returned by [`read_glb_skeleton_mesh`] or [`write_skinned_glb`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GltfIoError {
    Alloc(AllocFailure),
    BadHeader,
    MissingJsonChunk,
    MissingBinChunk,
    MissingMesh { index: usize },
    UnsupportedAccessor,
    OutOfBounds,
    Json(blaze_json::Error),
    InvalidJointName(core::str::Utf8Error),
}

impl From<AllocFailure> for GltfIoError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

impl From<core::num::TryFromIntError> for GltfIoError {
    fn from(_: core::num::TryFromIntError) -> Self {
        Self::OutOfBounds
    }
}

/// One joint in a glTF skeleton hierarchy.
pub struct JointDef<'a> {
    pub(crate) name: crate::Storage<'a, cap::Vec<u8>>,
    /// Index of parent joint inside `Skeleton::joints`, or `None` for root joints.
    pub parent: Option<u32>,
    pub translation: [f64; 3],
    pub rotation: [f64; 4],
    pub scale: [f64; 3],
    /// Column-major 4×4 `inverseBindMatrix` from glTF `skins[0].inverseBindMatrices`.
    pub inverse_bind: [f32; 16],
}

impl JointDef<'_> {
    pub fn name(&self) -> &[u8] {
        &self.name.0
    }
}

/// A parsed glTF mesh + optional skin skeleton.
pub struct LoadedGlb<'a>(pub(crate) crate::Storage<'a, GlbColumns<'a>>);

impl<'a> LoadedGlb<'a> {
    pub fn get(&self) -> &GlbColumns<'a> {
        &self.0.0
    }
}

/// Immutable geometry and joint columns in a loaded mesh.
#[blaze::linear]
pub struct GlbColumns<'a> {
    pub positions: cap::Vec<Vec3>,
    pub triangles: cap::Vec<[u32; 3]>,
    /// Per-vertex 4 joint indices (into `joints`); empty if the mesh has no skin.
    pub joints_0: cap::Vec<[u16; 4]>,
    /// Per-vertex 4 normalized joint weights; empty if the mesh has no skin.
    pub weights_0: cap::Vec<[f32; 4]>,
    /// Skeleton joints in `skins[0].joints` order.
    pub joints: cap::Vec<JointDef<'a>>,
}

impl DropWith<Alloc<'_>> for GlbColumns<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.positions.drop_with(alloc);
        self.triangles.drop_with(alloc);
        self.joints_0.drop_with(alloc);
        self.weights_0.drop_with(alloc);
        self.joints.drop_with(alloc);
    }
}

/// One named garment panel metadata entry decoded from a `.glb` file's `extras.blaze_panels`.
#[blaze::linear]
pub struct LoadedPanelEntry {
    pub id: u16,
    pub name: cap::Vec<u8>,
    pub kind: PanelKind,
    pub layer: u8,
    pub fabric_idx: u16,
    pub host_panel: Option<cap::Vec<u8>>,
}

impl<'a> DropWith<Alloc<'a>> for LoadedPanelEntry {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.host_panel.drop_with(alloc);
    }
}

impl LoadedPanelEntry {
    #[inline]
    pub fn name_str(&self) -> Result<&str, core::str::Utf8Error> {
        core::str::from_utf8(&self.name)
    }

    #[inline]
    pub fn host_panel_str(&self) -> Result<Option<&str>, core::str::Utf8Error> {
        self.host_panel.as_ref().map(|v| core::str::from_utf8(v)).transpose()
    }
}

/// Named panel table + per-triangle panel IDs decoded from an exported `.glb` file.
#[blaze::linear]
pub struct LoadedPanelMap {
    pub panels: cap::Vec<LoadedPanelEntry>,
    /// Per-triangle panel ID in primitive-emitted triangle order.
    pub tri_panel: cap::Vec<u16>,
}

impl<'a> DropWith<Alloc<'a>> for LoadedPanelMap {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.panels.drop_with_alloc_elems(alloc);
        self.tri_panel.drop_with(alloc);
    }
}

impl LoadedPanelMap {
    /// Look up the [`LoadedPanelEntry`] owning exported triangle `tri_idx`.
    pub fn panel_for_triangle(&self, tri_idx: usize) -> Option<&LoadedPanelEntry> {
        let pid = *self.tri_panel.get(tri_idx)?;
        self.panels.get(usize::from(pid)).filter(|p| p.id == pid)
    }
}

#[inline]
fn read_word<const N: usize>(bytes: &[u8], off: usize) -> Result<[u8; N], GltfIoError> {
    let end = off.checked_add(N).ok_or(GltfIoError::OutOfBounds)?;
    let mut word = [0u8; N];
    word.copy_from_slice(bytes.get(off..end).ok_or(GltfIoError::OutOfBounds)?);
    Ok(word)
}

#[inline]
fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, GltfIoError> {
    Ok(u32::from_le_bytes(read_word(bytes, off)?))
}

#[inline]
fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, GltfIoError> {
    Ok(u16::from_le_bytes(read_word(bytes, off)?))
}

#[inline]
fn read_f32_le(bytes: &[u8], off: usize) -> Result<f32, GltfIoError> {
    let f = f32::from_bits(read_u32_le(bytes, off)?);
    if f.is_finite() { Ok(f) } else { Err(GltfIoError::UnsupportedAccessor) }
}

fn index<A: core::alloc::Allocator>(v: &Value<A>) -> Result<usize, GltfIoError> {
    Ok(usize::try_from(v.as_u64().ok_or(GltfIoError::UnsupportedAccessor)?)?)
}

fn field<A: core::alloc::Allocator>(v: &Value<A>, key: &str) -> Result<usize, GltfIoError> {
    index(v.get(key).ok_or(GltfIoError::UnsupportedAccessor)?)
}

fn transform<A: core::alloc::Allocator, const N: usize>(
    node: &Value<A>, key: &str, mut values: [f64; N],
) -> Result<[f64; N], GltfIoError> {
    if let Some(value) = node.get(key) {
        let arr = value.as_list().ok_or(GltfIoError::UnsupportedAccessor)?;
        if arr.len() != N {
            return Err(GltfIoError::UnsupportedAccessor);
        }
        for (dst, src) in values.iter_mut().zip(arr) {
            *dst = src.as_f64().ok_or(GltfIoError::UnsupportedAccessor)?;
        }
    }
    Ok(values)
}

fn weights(mut values: [f32; 4]) -> Result<[f32; 4], GltfIoError> {
    let mut sum = 0.0_f64;
    for w in values {
        if !w.is_finite() || w < 0.0 {
            return Err(GltfIoError::UnsupportedAccessor);
        }
        sum += f64::from(w);
    }
    // Subnormal weight totals cannot describe a usable normalized skin.
    if sum < f64::from(f32::MIN_POSITIVE) {
        return Err(GltfIoError::UnsupportedAccessor);
    }
    for w in &mut values {
        *w = narrow_f32(f64::from(*w) / sum);
    }
    Ok(values)
}

// Mark each parent chain once, even when joints are listed in reverse order.
fn check_forest(parents: &[u32], scratch: Alloc<'_>) -> Result<(), GltfIoError> {
    let mut marks = Scratch::new(scratch);
    for &p in parents {
        if p != u32::MAX && blaze_int::idx(p) >= parents.len() {
            return Err(GltfIoError::OutOfBounds);
        }
        push(&mut marks, usize::MAX)?;
    }
    for start in 0..parents.len() {
        let mut node = start;
        loop {
            let mark = marks.as_mut_slice().get_mut(node).ok_or(GltfIoError::OutOfBounds)?;
            if *mark == start {
                return Err(GltfIoError::UnsupportedAccessor);
            }
            if *mark != usize::MAX {
                break;
            }
            *mark = start;
            let p = *parents.get(node).ok_or(GltfIoError::OutOfBounds)?;
            if p == u32::MAX {
                break;
            }
            node = blaze_int::idx(p);
        }
    }
    Ok(())
}

fn check_joint(joint: &JointDef<'_>) -> Result<(), GltfIoError> {
    let norm2 = joint.rotation.iter().fold(0.0, |s, &x| s + x * x);
    if !norm2.is_finite() || (norm2 - 1.0).abs() > 1e-3
        || joint.translation.iter().chain(joint.scale.iter()).any(|&v| !narrow_f32(v).is_finite())
        || joint.inverse_bind.iter().any(|v| !v.is_finite())
    {
        return Err(GltfIoError::UnsupportedAccessor);
    }
    Ok(())
}

struct AccessorSlice<'a> {
    data: &'a [u8],
    count: usize,
    stride: usize,
    component_type: u64,
    components: usize,
}

fn accessor_size(count: usize, stride: usize, element_bytes: usize) -> Result<usize, GltfIoError> {
    if stride < element_bytes || count == 0 {
        return Err(GltfIoError::UnsupportedAccessor);
    }
    (count - 1).checked_mul(stride).and_then(|offset| offset.checked_add(element_bytes))
        .ok_or(GltfIoError::OutOfBounds)
}

#[cfg(test)]
mod accessor_tests {
    use super::{accessor_size, GltfIoError};

    #[test]
    fn strided_extent_ends_after_the_last_element() {
        for count in 1..8 {
            for size in 1..17 {
                for padding in 0..4 {
                    let stride = size + padding;
                    let end = (0..count).map(|i| i * stride + size).max();
                    assert_eq!(accessor_size(count, stride, size).ok(), end);
                }
            }
        }
        assert_eq!(accessor_size(2, usize::MAX, 4), Err(GltfIoError::OutOfBounds));
        assert_eq!(accessor_size(3, 2, 4), Err(GltfIoError::UnsupportedAccessor));
    }
}

fn resolve_accessor<'a, A: core::alloc::Allocator>(
    root: &Value<A>,
    bin: &'a [u8],
    acc_idx: usize,
) -> Result<AccessorSlice<'a>, GltfIoError> {
    let accessors = root.get("accessors").and_then(Value::as_list).ok_or(GltfIoError::UnsupportedAccessor)?;
    let acc = accessors.get(acc_idx).ok_or(GltfIoError::OutOfBounds)?;
    let bv_idx = field(acc, "bufferView")?;
    let count = field(acc, "count")?;
    let component_type = acc.get("componentType").and_then(Value::as_u64).ok_or(GltfIoError::UnsupportedAccessor)?;
    let acc_off = acc.get("byteOffset").map(index).transpose()?.unwrap_or(0);
    let typ = acc.get("type").and_then(Value::as_str).ok_or(GltfIoError::UnsupportedAccessor)?;
    let components = match typ {
        "SCALAR" => 1,
        "VEC2" => 2,
        "VEC3" => 3,
        "VEC4" => 4,
        "MAT4" => 16,
        _ => return Err(GltfIoError::UnsupportedAccessor),
    };
    let comp_bytes = match component_type {
        5121 => 1, // UNSIGNED_BYTE
        5123 => 2, // UNSIGNED_SHORT
        5125 | 5126 => 4, // UNSIGNED_INT / FLOAT
        _ => return Err(GltfIoError::UnsupportedAccessor),
    };

    let bvs = root.get("bufferViews").and_then(Value::as_list).ok_or(GltfIoError::UnsupportedAccessor)?;
    let bv = bvs.get(bv_idx).ok_or(GltfIoError::OutOfBounds)?;
    let bv_off = bv.get("byteOffset").map(index).transpose()?.unwrap_or(0);
    let bv_len = field(bv, "byteLength")?;
    // glTF requires component alignment relative to both the view and the buffer.
    if acc_off % comp_bytes != 0 || bv_off % comp_bytes != 0 {
        return Err(GltfIoError::UnsupportedAccessor);
    }
    let stride = match bv.get("byteStride") {
        Some(value) => {
            let stride = index(value)?;
            if !(4..=252).contains(&stride) || stride % 4 != 0 {
                return Err(GltfIoError::UnsupportedAccessor);
            }
            stride
        }
        None => components * comp_bytes,
    };
    if field(bv, "buffer")? != 0 || acc.get("sparse").is_some() {
        return Err(GltfIoError::UnsupportedAccessor);
    }

    let buffer = root.get("buffers").and_then(Value::as_list).and_then(|b| b.first())
        .ok_or(GltfIoError::UnsupportedAccessor)?;
    // Only a URI-less buffer zero refers to this GLB's embedded BIN chunk.
    if buffer.get("uri").is_some() {
        return Err(GltfIoError::UnsupportedAccessor);
    }
    let declared = field(buffer, "byteLength")?;
    let bin = bin.get(..declared).ok_or(GltfIoError::OutOfBounds)?;
    let data = bin.get(bv_off..).and_then(|b| b.get(..bv_len)).and_then(|b| b.get(acc_off..))
        .ok_or(GltfIoError::OutOfBounds)?;
    let element_bytes = components * comp_bytes;
    let last_end = accessor_size(count, stride, element_bytes)?;
    if last_end > data.len() {
        return Err(GltfIoError::OutOfBounds);
    }
    Ok(AccessorSlice { data, count, stride, component_type, components })
}

fn parse_glb<'b, 's>(
    glb_bytes: &'b [u8],
    scratch: Alloc<'s>,
) -> Result<(Value<Alloc<'s>>, &'b [u8]), GltfIoError> {
    if glb_bytes.len() < 12 || !glb_bytes.starts_with(b"glTF") || read_u32_le(glb_bytes, 4)? != 2
        || blaze_int::idx(read_u32_le(glb_bytes, 8)?) != glb_bytes.len() {
        return Err(GltfIoError::BadHeader);
    }
    let mut off = 12usize;
    let mut json_chunk: Option<&[u8]> = None;
    let mut bin_chunk: Option<&[u8]> = None;
    while off < glb_bytes.len() {
        let len = blaze_int::idx(read_u32_le(glb_bytes, off)?);
        let header = glb_bytes.get(off..).and_then(|tail| tail.get(..8)).ok_or(GltfIoError::OutOfBounds)?;
        let typ = header.get(4..).ok_or(GltfIoError::OutOfBounds)?;
        off += header.len();
        let chunk = glb_bytes.get(off..).and_then(|tail| tail.get(..len)).ok_or(GltfIoError::OutOfBounds)?;
        if len % 4 != 0 || (json_chunk.is_none() && typ != b"JSON") {
            return Err(GltfIoError::BadHeader);
        }
        if typ == b"JSON" {
            if json_chunk.is_some() { return Err(GltfIoError::BadHeader); }
            json_chunk = Some(chunk);
        } else if typ == b"BIN\0" {
            if bin_chunk.is_some() { return Err(GltfIoError::BadHeader); }
            bin_chunk = Some(chunk);
        }
        off += len;
    }
    let json_bytes = json_chunk.ok_or(GltfIoError::MissingJsonChunk)?;
    let bin = bin_chunk.ok_or(GltfIoError::MissingBinChunk)?;
    // The container and the embedded glTF document carry independent versions.
    let root = blaze_json::read_in(json_bytes, blaze_json::Limits::SHIPPED, scratch)
        .map_err(GltfIoError::Json)?;
    let version = root.get("asset").and_then(|asset| asset.get("version")).and_then(Value::as_str);
    if version != Some("2.0") {
        return Err(GltfIoError::BadHeader);
    }
    Ok((root, bin))
}

type VertexKey = (usize, Option<usize>, Option<usize>);

fn vertex_key<A: core::alloc::Allocator>(prim: &Value<A>) -> Result<VertexKey, GltfIoError> {
    let attrs = prim.get("attributes").ok_or(GltfIoError::UnsupportedAccessor)?;
    let joints = attrs.get("JOINTS_0").map(index).transpose()?;
    let weights = attrs.get("WEIGHTS_0").map(index).transpose()?;
    if joints.is_some() != weights.is_some() {
        return Err(GltfIoError::UnsupportedAccessor);
    }
    Ok((field(attrs, "POSITION")?, joints, weights))
}

fn charge_geometry(remaining: &mut u64, current: usize, count: usize, bytes: usize) -> Result<(), GltfIoError> {
    if current.checked_add(count).ok_or(GltfIoError::OutOfBounds)? > MAX_ELEMENTS {
        return Err(GltfIoError::OutOfBounds);
    }
    let used = count.widen_to::<u64>().checked_mul(bytes.widen_to::<u64>()).ok_or(GltfIoError::OutOfBounds)?;
    *remaining = remaining.checked_sub(used).ok_or(GltfIoError::OutOfBounds)?;
    Ok(())
}

/// Parse a binary `.glb` file in memory, extracting mesh `mesh_index` (or all meshes if
/// `mesh_index == None`) along with `skins[0]` skeleton hierarchy & weights if present.
/// Limit decoded vertex, skin attribute and triangle payloads together to eight times
/// the BIN chunk size. Even byte indices grow only fourfold without aliasing. Excessive
/// reuse of overlapping views or index streams, or exceeding the per-stream element
/// limit, returns `OutOfBounds` before expansion.
pub fn read_glb_skeleton_mesh<'a>(
    glb_bytes: &[u8],
    mesh_index: Option<usize>,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<LoadedGlb<'a>, GltfIoError> {
    let (root, bin) = parse_glb(glb_bytes, scratch)?;

    let meshes = root.get("meshes").and_then(Value::as_list).ok_or(GltfIoError::MissingMesh { index: 0 })?;

    let mut positions = Scratch::new(alloc);
    let mut triangles = Scratch::new(alloc);
    let mut joints_0 = Scratch::new(alloc);
    let mut weights_0 = Scratch::new(alloc);

    let mesh_range = match mesh_index {
        Some(idx) => {
            if idx >= meshes.len() {
                return Err(GltfIoError::MissingMesh { index: idx });
            }
            idx..(idx + 1)
        }
        None => 0..meshes.len(),
    };

    // The GLB chunk length is a u32, so eight times its size fits in u64.
    let mut remaining = bin.len().widen_to::<u64>() * 8;
    let mut blocks: Scratch<'_, (VertexKey, Option<u32>)> = Scratch::new(scratch);
    for mi in mesh_range {
        let m = meshes.get(mi).ok_or(GltfIoError::MissingMesh { index: mi })?;
        let prims = m.get("primitives").and_then(Value::as_list).ok_or(GltfIoError::MissingMesh { index: mi })?;
        if prims.len() > MAX_ELEMENTS {
            return Err(GltfIoError::OutOfBounds);
        }
        // Index full stream identities, keeping first-use vertex and triangle order.
        // Equal keys always resolve to the same slot, including alternating skins.
        blocks.clear();
        for prim in prims {
            push(&mut blocks, (vertex_key(prim)?, None))?;
        }
        blocks.as_mut_slice().sort_unstable_by_key(|entry| entry.0);
        for prim in prims {
            if prim.get("mode").map(index).transpose()?.unwrap_or(4) != 4 {
                return Err(GltfIoError::UnsupportedAccessor);
            }
            let key = vertex_key(prim)?;
            let (pos_idx, joints_attribute, weights_attribute) = key;
            let pos_acc = resolve_accessor(&root, bin, pos_idx)?;
            if pos_acc.component_type != 5126 || pos_acc.components != 3 {
                return Err(GltfIoError::UnsupportedAccessor);
            }
            let vertex_count = u32::try_from(pos_acc.count)?;
            let slot = blocks.as_slice().partition_point(|entry| entry.0 < key);
            let block = blocks.as_mut_slice().get_mut(slot).ok_or(GltfIoError::OutOfBounds)?;
            let base_vert = if let Some(base) = block.1 {
                base
            } else {
                let mut width = core::mem::size_of::<Vec3>();
                if joints_attribute.is_some() {
                    width += core::mem::size_of::<[u16; 4]>() + core::mem::size_of::<[f32; 4]>();
                }
                charge_geometry(&mut remaining, positions.len(), pos_acc.count, width)?;
                let base_vert = u32::try_from(positions.len())?;
                base_vert.checked_add(vertex_count).ok_or(GltfIoError::OutOfBounds)?;
                for i in 0..pos_acc.count {
                    let o = i * pos_acc.stride;
                    let x = f64::from(read_f32_le(pos_acc.data, o)?);
                    let y = f64::from(read_f32_le(pos_acc.data, o + 4)?);
                    let z = f64::from(read_f32_le(pos_acc.data, o + 8)?);
                    push(&mut positions, Vec3::new(x, y, z))?;
                }

                if let (Some(j_idx), Some(w_idx)) = (joints_attribute, weights_attribute) {
                    let j_acc = resolve_accessor(&root, bin, j_idx)?;
                    let w_acc = resolve_accessor(&root, bin, w_idx)?;
                    if j_acc.components != 4 || w_acc.components != 4
                        || j_acc.count != pos_acc.count || w_acc.count != pos_acc.count {
                        return Err(GltfIoError::UnsupportedAccessor);
                    }
                    for i in 0..pos_acc.count {
                        let jo = i * j_acc.stride;
                        let jv = match j_acc.component_type {
                            5121 => read_u32_le(j_acc.data, jo)?.to_le_bytes().map(u16::from),
                            5123 => [
                                read_u16_le(j_acc.data, jo)?,
                                read_u16_le(j_acc.data, jo + 2)?,
                                read_u16_le(j_acc.data, jo + 4)?,
                                read_u16_le(j_acc.data, jo + 6)?,
                            ],
                            _ => return Err(GltfIoError::UnsupportedAccessor),
                        };
                        let wo = i * w_acc.stride;
                        let wv = match w_acc.component_type {
                            5126 => [
                                read_f32_le(w_acc.data, wo)?,
                                read_f32_le(w_acc.data, wo + 4)?,
                                read_f32_le(w_acc.data, wo + 8)?,
                                read_f32_le(w_acc.data, wo + 12)?,
                            ],
                            5121 => read_u32_le(w_acc.data, wo)?.to_le_bytes().map(|b| f32::from(b) / 255.0),
                            5123 => [
                                f32::from(read_u16_le(w_acc.data, wo)?) / 65535.0,
                                f32::from(read_u16_le(w_acc.data, wo + 2)?) / 65535.0,
                                f32::from(read_u16_le(w_acc.data, wo + 4)?) / 65535.0,
                                f32::from(read_u16_le(w_acc.data, wo + 6)?) / 65535.0,
                            ],
                            _ => return Err(GltfIoError::UnsupportedAccessor),
                        };
                        push(&mut joints_0, jv)?;
                        push(&mut weights_0, weights(wv)?)?;
                    }
                }
                block.1 = Some(base_vert);
                base_vert
            };

            if let Some(ind_idx) = prim.get("indices").map(index).transpose()? {
                let i_acc = resolve_accessor(&root, bin, ind_idx)?;
                if i_acc.components != 1 || i_acc.count % 3 != 0 {
                    return Err(GltfIoError::UnsupportedAccessor);
                }
                let n_tris = i_acc.count / 3;
                charge_geometry(&mut remaining, triangles.len(), n_tris, core::mem::size_of::<[u32; 3]>())?;
                for t in 0..n_tris {
                    let mut tri = [0u32; 3];
                    for (c, corner) in tri.iter_mut().enumerate() {
                        let o = (t * 3 + c) * i_acc.stride;
                        let idx = match i_acc.component_type {
                            5121 => u32::from(*i_acc.data.get(o).ok_or(GltfIoError::OutOfBounds)?),
                            5123 => u32::from(read_u16_le(i_acc.data, o)?),
                            5125 => read_u32_le(i_acc.data, o)?,
                            _ => return Err(GltfIoError::UnsupportedAccessor),
                        };
                        if idx >= vertex_count {
                            return Err(GltfIoError::OutOfBounds);
                        }
                        *corner = base_vert + idx;
                    }
                    push(&mut triangles, tri)?;
                }
            } else {
                if pos_acc.count % 3 != 0 {
                    return Err(GltfIoError::UnsupportedAccessor);
                }
                let n_tris = pos_acc.count / 3;
                charge_geometry(&mut remaining, triangles.len(), n_tris, core::mem::size_of::<[u32; 3]>())?;
                for t in 0..vertex_count / 3 {
                    let a = base_vert + t * 3;
                    push(&mut triangles, [a, a + 1, a + 2])?;
                }
            }
        }
    }

    // Parse skeleton `skins[0]` + `nodes` if present.
    let mut joints = Scratch::new(alloc);
    if positions.as_slice().is_empty() {
        return Err(GltfIoError::MissingMesh { index: mesh_index.unwrap_or(0) });
    }
    if let Some(skins) = root.get("skins") {
        let skin0 = skins.as_list().and_then(|a| a.first()).ok_or(GltfIoError::UnsupportedAccessor)?;
        let nodes = root.get("nodes").and_then(Value::as_list).ok_or(GltfIoError::UnsupportedAccessor)?;
        let joint_nodes = skin0.get("joints").and_then(Value::as_list).ok_or(GltfIoError::UnsupportedAccessor)?;
        if joint_nodes.is_empty() || joint_nodes.len() > 65536 || nodes.len() > MAX_ELEMENTS {
            return Err(GltfIoError::OutOfBounds);
        }
        // Build node_index -> joint_index map.
        let mut node_to_joint = Scratch::new(scratch);
        for _ in 0..nodes.len() {
            push(&mut node_to_joint, u32::MAX)?;
        }
        for (ji, jv) in joint_nodes.iter().enumerate() {
            let slot = node_to_joint.as_mut_slice().get_mut(index(jv)?).ok_or(GltfIoError::OutOfBounds)?;
            if *slot != u32::MAX {
                return Err(GltfIoError::UnsupportedAccessor);
            }
            *slot = u32::try_from(ji)?;
        }
        // Build child -> parent map from node.children arrays.
        let mut node_parent = Scratch::new(scratch);
        for _ in 0..nodes.len() {
            push(&mut node_parent, u32::MAX)?;
        }
        for (ni, node) in nodes.iter().enumerate() {
            if let Some(children) = node.get("children") {
                for ch in children.as_list().ok_or(GltfIoError::UnsupportedAccessor)? {
                    let slot = node_parent.as_mut_slice().get_mut(index(ch)?).ok_or(GltfIoError::OutOfBounds)?;
                    if *slot != u32::MAX {
                        return Err(GltfIoError::UnsupportedAccessor);
                    }
                    *slot = u32::try_from(ni)?;
                }
            }
        }
        check_forest(node_parent.as_slice(), scratch)?;
        // Parse inverseBindMatrices if present.
        let ibm_acc = skin0.get("inverseBindMatrices")
            .map(index).transpose()?
            .map(|idx| resolve_accessor(&root, bin, idx))
            .transpose()?;
        if let Some(acc) = &ibm_acc {
            if acc.components != 16 || acc.component_type != 5126 || acc.count < joint_nodes.len() {
                return Err(GltfIoError::UnsupportedAccessor);
            }
        }

        for (ji, jv) in joint_nodes.iter().enumerate() {
            let ni = index(jv)?;
            let node = nodes.get(ni).ok_or(GltfIoError::OutOfBounds)?;
            let name_str = match node.get("name") {
                Some(v) => v.as_str().ok_or(GltfIoError::UnsupportedAccessor)?,
                None => "joint",
            };
            let name = with alloc = alloc { cap::Vec::try_from_slice(name_str.as_bytes())? };
            let name = crate::owned(name, alloc);
            if node.as_map().is_none() || node.get("matrix").is_some() {
                return Err(GltfIoError::UnsupportedAccessor);
            }
            let translation = transform(node, "translation", [0.0; 3])?;
            let rotation = transform(node, "rotation", [0.0, 0.0, 0.0, 1.0])?;
            let scale = transform(node, "scale", [1.0; 3])?;
            let mut inverse_bind = [
                1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0,
            ];
            if let Some(ref acc) = ibm_acc {
                let o = ji * acc.stride;
                for (k, value) in inverse_bind.iter_mut().enumerate() {
                    *value = read_f32_le(acc.data, o + k * 4)?;
                }
            }
            let pnode = *node_parent.as_slice().get(ni).ok_or(GltfIoError::OutOfBounds)?;
            let parent = if pnode == u32::MAX {
                None
            } else {
                let id = *node_to_joint.as_slice().get(blaze_int::idx(pnode)).ok_or(GltfIoError::OutOfBounds)?;
                (id != u32::MAX).then_some(id)
            };
            let joint = JointDef { name, parent, translation, rotation, scale, inverse_bind };
            check_joint(&joint)?;
            push(&mut joints, joint)?;
        }
    }

    if !joints_0.as_slice().is_empty() && (joints_0.len() != positions.len()
        || joints_0.as_slice().iter().flatten().any(|joint| usize::from(*joint) >= joints.len())) {
        return Err(GltfIoError::OutOfBounds);
    }
    Ok(LoadedGlb(crate::owned(GlbColumns {
        positions: positions.into_vec(),
        triangles: triangles.into_vec(),
        joints_0: joints_0.into_vec(),
        weights_0: weights_0.into_vec(),
        joints: joints.into_vec(),
    }, alloc)))
}

/// Read the embedded named panel table (`meshes[0].extras.blaze_panels`) and packed per-triangle
/// panel IDs (`tri_panel_accessor`) from an exported `.glb` binary buffer so in-game inspectors
/// can map `clicked_triangle -> panel_id -> CAD pattern piece name` with 100% fidelity.
/// Release the returned table with `drop_with(alloc)`.
pub fn read_glb_panel_metadata(
    glb_bytes: &[u8],
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<LoadedPanelMap, GltfIoError> {
    let (root, bin) = parse_glb(glb_bytes, scratch)?;

    let mut table = LinearGuard::new(
        LoadedPanelMap { panels: cap::Vec::new(), tri_panel: cap::Vec::new() },
        |table| table.drop_with(alloc),
    );

    let meshes = root.get("meshes").and_then(Value::as_list).ok_or(GltfIoError::MissingMesh { index: 0 })?;
    let mesh0 = meshes.first().ok_or(GltfIoError::MissingMesh { index: 0 })?;
    let Some(extras) = mesh0.get("extras") else {
        return Ok(LinearGuard::dismiss(table));
    };
    let Some(bp) = extras.get("blaze_panels") else {
        return Ok(LinearGuard::dismiss(table));
    };

    {
        let panel_list = bp.get("panels").and_then(Value::as_list).ok_or(GltfIoError::UnsupportedAccessor)?;
        if panel_list.len() > usize::from(u16::MAX) + 1 {
            return Err(GltfIoError::OutOfBounds);
        }
        with alloc = alloc { table.panels.try_reserve_exact(panel_list.len())? };
        for entry in panel_list {
            let id = u16::try_from(field(entry, "id")?)?;
            let name_str = entry.get("name").and_then(Value::as_str).ok_or(GltfIoError::UnsupportedAccessor)?;
            if usize::from(id) != table.panels.len() {
                return Err(GltfIoError::OutOfBounds);
            }
            let kind_str = entry.get("kind").and_then(Value::as_str).ok_or(GltfIoError::UnsupportedAccessor)?;
            let kind = PanelKind::from_str(kind_str).ok_or(GltfIoError::UnsupportedAccessor)?;
            let layer = u8::try_from(field(entry, "layer")?)?;
            let fabric_idx = u16::try_from(field(entry, "material")?)?;

            let host_str = match entry.get("host_panel") {
                Some(value) => Some(value.as_str().ok_or(GltfIoError::UnsupportedAccessor)?),
                None => None,
            };
            let name = with alloc = alloc { cap::Vec::try_from_slice(name_str.as_bytes())? };
            let host_panel = host_str.map(|host| with alloc = alloc { cap::Vec::try_from_slice(host.as_bytes()) });
            let host_panel = match host_panel.transpose() {
                Ok(host) => host,
                Err(error) => {
                    name.drop_with(alloc);
                    return Err(GltfIoError::Alloc(error));
                }
            };
            let panel = LoadedPanelEntry { id, name, kind, layer, fabric_idx, host_panel };
            let inserted = with alloc = alloc { table.panels.try_push(panel) };
            if let Err(refused) = inserted {
                refused.value.drop_with(alloc);
                return Err(GltfIoError::Alloc(refused.why));
            }
        }
    }

    {
        let acc_idx = field(bp, "tri_panel_accessor")?;
        let mut expected = 0usize;
        let prims = mesh0.get("primitives").and_then(Value::as_list).ok_or(GltfIoError::UnsupportedAccessor)?;
        for prim in prims {
            let idx = match prim.get("indices") {
                Some(v) => index(v)?,
                None => field(prim.get("attributes").ok_or(GltfIoError::UnsupportedAccessor)?, "POSITION")?,
            };
            let count = resolve_accessor(&root, bin, idx)?.count;
            if count % 3 != 0 || prim.get("mode").map(index).transpose()?.unwrap_or(4) != 4 {
                return Err(GltfIoError::UnsupportedAccessor);
            }
            expected = expected.checked_add(count / 3).ok_or(GltfIoError::OutOfBounds)?;
        }
        let acc = resolve_accessor(&root, bin, acc_idx)?;
        if acc.count > MAX_ELEMENTS {
            return Err(GltfIoError::OutOfBounds);
        }
        if acc.count != expected || acc.components != 1 || acc.component_type != 5123 {
            return Err(GltfIoError::UnsupportedAccessor);
        }
        with alloc = alloc { table.tri_panel.try_reserve_exact(acc.count)? };
        for i in 0..acc.count {
            let o = i * acc.stride;
            let pid = read_u16_le(acc.data, o)?;
            if usize::from(pid) >= table.panels.len() {
                return Err(GltfIoError::OutOfBounds);
            }
            crate::push_in(&mut table.tri_panel, pid, alloc)?;
        }
    }

    Ok(LinearGuard::dismiss(table))
}

// ================================================================================================
// Deterministic Skinned Binary glTF 2.0 Writer
// ================================================================================================

impl BytePut<'_> {
    fn s(&mut self, text: &str) {
        self.push_str(text);
    }
    fn u(&mut self, v: impl blaze_text::Integer) {
        if self.failed.is_some() {
            return;
        }
        self.int(v);
    }
    fn f(&mut self, v: f64) {
        if self.failed.is_some() {
            return;
        }
        let clean = if v == 0.0 { 0.0 } else { v };
        self.float(clean);
    }
    fn components(&mut self, values: &[f64]) {
        for (i, &value) in values.iter().enumerate() {
            if i != 0 { self.s(","); }
            self.f(value);
        }
    }
    fn q(&mut self, text: &str) {
        self.s("\"");
        for ch in text.chars() {
            match ch {
                '"' => self.s("\\\""),
                '\\' => self.s("\\\\"),
                // Keep the writer's six-byte spelling even for tab and newline.
                '\0'..='\u{1f}' => {
                    self.s("\\u");
                    self.hex_fixed(u32::from(ch), 4);
                }
                _ => self.s(ch.encode_utf8(&mut [0; 4])),
            }
        }
        self.s("\"");
    }
}

fn push_components<const N: usize>(
    bin: &mut Scratch<'_, u8>,
    values: [f64; N],
    bounds: Option<(&mut [f64; N], &mut [f64; N])>,
) -> Result<(), GltfIoError> {
    let stored = values.map(narrow_f32);
    if !stored.iter().all(|v| v.is_finite()) {
        return Err(GltfIoError::UnsupportedAccessor);
    }
    if let Some((min, max)) = bounds {
        for ((lo, hi), v) in min.iter_mut().zip(max.iter_mut()).zip(stored.map(f64::from)) {
            if v < *lo { *lo = v; }
            if v > *hi { *hi = v; }
        }
    }
    for v in stored {
        push_bytes(bin, &v.to_le_bytes())?;
    }
    Ok(())
}

fn push_bytes(bin: &mut Scratch<'_, u8>, src: &[u8]) -> Result<(), GltfIoError> {
    bin.try_extend_from_slice(src)?;
    Ok(())
}

fn pad4(bin: &mut Scratch<'_, u8>, pad_byte: u8) -> Result<(), GltfIoError> {
    while (bin.len() & 3) != 0 {
        push(bin, pad_byte)?;
    }
    Ok(())
}

/// One named glTF 2.0 morph target carrying per-vertex position deltas in bind-pose metres
/// (used for multi-pose corrective PSD blendshapes like `"rifle_aim"` and `"crouch"`).
pub struct MorphTarget<'a> {
    pub name: &'static str,
    pub position_deltas: &'a [Vec3],
}

/// Write a deterministic, byte-identical skinned binary glTF 2.0 (`.glb`) containing the full
/// garment mesh, `POSITION`, `NORMAL`, `TEXCOORD_0`, `COLOR_0` (normalized RGBA8 cloth intelligence),
/// `JOINTS_0`, `WEIGHTS_0`, optional pose-space morph `targets` (`rifle_aim`, `crouch`), one
/// primitive per fabric material role, and the complete skeleton hierarchy + `inverseBindMatrices`.
pub fn write_skinned_glb_with_morphs<'a>(
    mesh: &GarmentMesh<'_>,
    fabrics: &[Fabric],
    joints: &[JointDef<'_>],
    skin_joints: &[[u16; 4]],
    skin_weights: &[[f32; 4]],
    morph_targets: &[MorphTarget<'_>],
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + use<'a>>, GltfIoError> {
    let mut out = Scratch::new(alloc);
    emit_skinned_glb(mesh, fabrics, joints, skin_joints, skin_weights, morph_targets, scratch, |chunk| {
        out.try_extend_from_slice(chunk)
    })?;
    Ok(out.into_guarded())
}

fn emit_skinned_glb(
    mesh: &GarmentMesh<'_>,
    fabrics: &[Fabric],
    joints: &[JointDef<'_>],
    skin_joints: &[[u16; 4]],
    skin_weights: &[[f32; 4]],
    morph_targets: &[MorphTarget<'_>],
    scratch: Alloc<'_>,
    mut emit: impl FnMut(&[u8]) -> Result<(), AllocFailure>,
) -> Result<(), GltfIoError> {
    let geometry = mesh.get();
    let n_verts = geometry.positions.len();
    let has_skin = !joints.is_empty() && skin_joints.len() == n_verts && skin_weights.len() == n_verts;
    let has_color = geometry.colors.len() == n_verts && n_verts > 0;
    let has_rest_pos = geometry.rest_pos_m.len() == n_verts && n_verts > 0;
    let has_panels = !geometry.panels.is_empty() && geometry.tri_panel.len() == geometry.triangles.len();

    if n_verts == 0 || n_verts > MAX_ELEMENTS || geometry.triangles.is_empty() || geometry.triangles.len() > MAX_ELEMENTS
        || fabrics.len() > 65536 || geometry.panels.len() > 65536 || morph_targets.len() > 65536
        || n_verts.checked_mul(morph_targets.len()).ok_or(GltfIoError::OutOfBounds)? > MAX_ELEMENTS
        || geometry.normals.len() != n_verts || geometry.uvs.len() != n_verts
        || (!geometry.colors.is_empty() && !has_color) || (!geometry.rest_pos_m.is_empty() && !has_rest_pos)
        || geometry.tri_fabric.len() != geometry.triangles.len()
        || (!has_panels && (!geometry.panels.is_empty() || !geometry.tri_panel.is_empty()))
        || geometry.panels.iter().enumerate().any(|(i, p)| usize::from(p.id) != i || usize::from(p.fabric_idx) >= fabrics.len())
        || geometry.tri_panel.iter().any(|&p| usize::from(p) >= geometry.panels.len())
        || geometry.triangles.iter().flatten().any(|&v| blaze_int::idx(v) >= n_verts)
        || (!has_skin && (!joints.is_empty() || !skin_joints.is_empty() || !skin_weights.is_empty()))
        || joints.len() > 65536
    {
        return Err(GltfIoError::OutOfBounds);
    }
    let mut parents = Scratch::new(scratch);
    let mut first_child = Scratch::new(scratch);
    let mut sibling = Scratch::new(scratch);
    for joint in joints {
        check_joint(joint)?;
        if joint.parent == Some(u32::MAX) {
            return Err(GltfIoError::OutOfBounds);
        }
        push(&mut parents, joint.parent.unwrap_or(u32::MAX))?;
        push(&mut first_child, None)?;
        push(&mut sibling, None)?;
    }
    check_forest(parents.as_slice(), scratch)?;
    for (i, joint) in joints.iter().enumerate().rev() {
        if let Some(p) = joint.parent {
            let first = first_child.as_mut_slice().get_mut(blaze_int::idx(p)).ok_or(GltfIoError::OutOfBounds)?;
            *sibling.as_mut_slice().get_mut(i).ok_or(GltfIoError::OutOfBounds)? = first.replace(i);
        }
    }
    let mut bin = Scratch::new(scratch);
    struct BvMeta {
        offset: usize,
        length: usize,
        target: Option<u64>,
    }
    struct AccMeta {
        bv: usize,
        component_type: u64,
        count: usize,
        typ: &'static str,
        normalized: bool,
        min: Option<[f64; 3]>,
        max: Option<[f64; 3]>,
    }
    let mut bvs = Scratch::new(scratch);
    let mut accs = Scratch::new(scratch);

    // 0: POSITION (f32 VEC3)
    let pos_off = bin.len();
    let mut pmin = [f64::INFINITY; 3];
    let mut pmax = [f64::NEG_INFINITY; 3];
    for &p in geometry.positions.iter() {
        push_components(&mut bin, [p.x, p.y, p.z], Some((&mut pmin, &mut pmax)))?;
    }

    let pos_len = bin.len() - pos_off;
    pad4(&mut bin, 0)?;
    let pos_bv = bvs.len();
    push(&mut bvs, BvMeta { offset: pos_off, length: pos_len, target: Some(34962) })?;
    let pos_acc = accs.len();
    push(&mut accs, AccMeta { bv: pos_bv, component_type: 5126, count: n_verts, typ: "VEC3", normalized: false, min: Some(pmin), max: Some(pmax) })?;

    // 1: NORMAL (f32 VEC3)
    let nrm_off = bin.len();
    for &n in geometry.normals.iter() {
        let u = n.normalized().ok_or(GltfIoError::UnsupportedAccessor)?;
        push_components(&mut bin, [u.x, u.y, u.z], None)?;
    }
    let nrm_len = bin.len() - nrm_off;
    pad4(&mut bin, 0)?;
    let nrm_bv = bvs.len();
    push(&mut bvs, BvMeta { offset: nrm_off, length: nrm_len, target: Some(34962) })?;
    let nrm_acc = accs.len();
    push(&mut accs, AccMeta { bv: nrm_bv, component_type: 5126, count: n_verts, typ: "VEC3", normalized: false, min: None, max: None })?;

    // 2: TEXCOORD_0 (f32 VEC2)
    let uv_off = bin.len();
    for &uv in geometry.uvs.iter() {
        push_components(&mut bin, [uv.x, uv.y], None)?;
    }
    let uv_len = bin.len() - uv_off;
    pad4(&mut bin, 0)?;
    let uv_bv = bvs.len();
    push(&mut bvs, BvMeta { offset: uv_off, length: uv_len, target: Some(34962) })?;
    let uv_acc = accs.len();
    push(&mut accs, AccMeta { bv: uv_bv, component_type: 5126, count: n_verts, typ: "VEC2", normalized: false, min: None, max: None })?;

    // Optional _REST_POS_M (f32 VEC2: physical metric grain-aligned (weft_m, warp_m) independent of TEXCOORD_0!)
    let mut rest_pos_acc = None;
    if has_rest_pos {
        let rp_off = bin.len();
        for &rp in geometry.rest_pos_m.iter() {
            push_components(&mut bin, [rp.x, rp.y], None)?;
        }
        let rp_len = bin.len() - rp_off;
        pad4(&mut bin, 0)?;
        let rp_bv = bvs.len();
        push(&mut bvs, BvMeta { offset: rp_off, length: rp_len, target: Some(34962) })?;
        rest_pos_acc = Some(accs.len());
        push(&mut accs, AccMeta { bv: rp_bv, component_type: 5126, count: n_verts, typ: "VEC2", normalized: false, min: None, max: None })?;
    }

    // Optional COLOR_0 (UNSIGNED_BYTE VEC4 normalized: [wear, micro_ao, topstitch, mobility])
    let mut color_acc = None;
    if has_color {
        let c_off = bin.len();
        for &c in geometry.colors.iter() {
            push_bytes(&mut bin, &c)?;
        }
        let c_len = bin.len() - c_off;
        pad4(&mut bin, 0)?;
        let c_bv = bvs.len();
        push(&mut bvs, BvMeta { offset: c_off, length: c_len, target: Some(34962) })?;
        color_acc = Some(accs.len());
        push(&mut accs, AccMeta { bv: c_bv, component_type: 5121, count: n_verts, typ: "VEC4", normalized: true, min: None, max: None })?;
    }

    // Optional Morph Target POSITION delta accessors (f32 VEC3 with exact min/max per glTF 2.0!)
    let mut morph_accs = Scratch::new(scratch);
    for mt in morph_targets.iter() {
        if mt.position_deltas.len() != n_verts {
            return Err(GltfIoError::OutOfBounds);
        }
        let m_off = bin.len();
        let mut mmin = [f64::INFINITY; 3];
        let mut mmax = [f64::NEG_INFINITY; 3];
        for &d in mt.position_deltas.iter() {
            push_components(&mut bin, [d.x, d.y, d.z], Some((&mut mmin, &mut mmax)))?;
        }
        let m_len = bin.len() - m_off;
        pad4(&mut bin, 0)?;
        let m_bv = bvs.len();
        push(&mut bvs, BvMeta { offset: m_off, length: m_len, target: Some(34962) })?;
        let m_acc = accs.len();
        push(&mut accs, AccMeta { bv: m_bv, component_type: 5126, count: n_verts, typ: "VEC3", normalized: false, min: Some(mmin), max: Some(mmax) })?;
        push(&mut morph_accs, (mt.name, m_acc))?;
    }

    // JOINTS_0 (u16 VEC4) & WEIGHTS_0 (f32 VEC4) + inverseBindMatrices (f32 MAT4)
    let mut joints_acc = None;
    let mut weights_acc = None;
    let mut ibm_acc = None;
    if has_skin {
        let j_off = bin.len();
        for (jv, wv) in skin_joints.iter().zip(skin_weights) {
            for (&joint, &weight) in jv.iter().zip(wv) {
                let idx = if weight == 0.0 { 0 } else { joint };
                if usize::from(idx) >= joints.len() {
                    return Err(GltfIoError::OutOfBounds);
                }
                push_bytes(&mut bin, &idx.to_le_bytes())?;
            }
        }
        let j_len = bin.len() - j_off;
        pad4(&mut bin, 0)?;
        let j_bv = bvs.len();
        push(&mut bvs, BvMeta { offset: j_off, length: j_len, target: Some(34962) })?;
        joints_acc = Some(accs.len());
        push(&mut accs, AccMeta { bv: j_bv, component_type: 5123, count: n_verts, typ: "VEC4", normalized: false, min: None, max: None })?;

        let w_off = bin.len();
        for &wv in skin_weights.iter() {
            for w in weights(wv)? {
                push_bytes(&mut bin, &w.to_le_bytes())?;
            }
        }
        let w_len = bin.len() - w_off;
        pad4(&mut bin, 0)?;
        let w_bv = bvs.len();
        push(&mut bvs, BvMeta { offset: w_off, length: w_len, target: Some(34962) })?;
        weights_acc = Some(accs.len());
        push(&mut accs, AccMeta { bv: w_bv, component_type: 5126, count: n_verts, typ: "VEC4", normalized: false, min: None, max: None })?;

        let ibm_off = bin.len();
        for j in joints.iter() {
            for &m in j.inverse_bind.iter() {
                push_bytes(&mut bin, &m.to_le_bytes())?;
            }
        }
        let ibm_len = bin.len() - ibm_off;
        pad4(&mut bin, 0)?;
        let ibm_bv = bvs.len();
        push(&mut bvs, BvMeta { offset: ibm_off, length: ibm_len, target: None })?;
        ibm_acc = Some(accs.len());
        push(&mut accs, AccMeta { bv: ibm_bv, component_type: 5126, count: joints.len(), typ: "MAT4", normalized: false, min: None, max: None })?;
    }

    // Group triangles deterministically by fabric material index -> one primitive per active fabric.
    struct PrimMeta {
        indices_acc: usize,
        material_idx: usize,
    }
    let mut prims = Scratch::new(scratch);
    let mut active_fabrics = Scratch::new(scratch);
    let mut emitted_tri_panels = Scratch::new(scratch);
    // Prepend in reverse so each material retains the original triangle order.
    let mut first_tri = Scratch::new(scratch);
    let mut next_tri = Scratch::new(scratch);
    for _ in fabrics {
        push(&mut first_tri, None)?;
    }
    for _ in geometry.triangles.iter() {
        push(&mut next_tri, None)?;
    }
    for (ti, &fi) in geometry.tri_fabric.iter().enumerate().rev() {
        let head = first_tri.as_mut_slice().get_mut(usize::from(fi)).ok_or(GltfIoError::OutOfBounds)?;
        *next_tri.as_mut_slice().get_mut(ti).ok_or(GltfIoError::OutOfBounds)? = *head;
        *head = Some(ti);
    }
    for (fi, &head) in first_tri.as_slice().iter().enumerate() {
        let Some(first) = head else { continue };
        let mut cursor = Some(first);
        let mut count = 0usize;
        let mat_idx = active_fabrics.len();
        push(&mut active_fabrics, fabrics.get(fi).ok_or(GltfIoError::OutOfBounds)?)?;
        let idx_off = bin.len();
        let use_u32 = n_verts >= 65535;
        while let Some(ti) = cursor {
            let triangle = geometry.triangles.get(ti).ok_or(GltfIoError::OutOfBounds)?;
            cursor = *next_tri.as_slice().get(ti).ok_or(GltfIoError::OutOfBounds)?;
            count += 1;
            for &vertex in triangle {
                if use_u32 {
                    push_bytes(&mut bin, &vertex.to_le_bytes())?;
                } else {
                    let short = u16::try_from(vertex)?;
                    push_bytes(&mut bin, &short.to_le_bytes())?;
                }
            }
            if has_panels {
                push(&mut emitted_tri_panels, *geometry.tri_panel.get(ti).ok_or(GltfIoError::OutOfBounds)?)?;
            }
        }
        let idx_len = bin.len() - idx_off;
        pad4(&mut bin, 0)?;
        let bv_i = bvs.len();
        push(&mut bvs, BvMeta { offset: idx_off, length: idx_len, target: Some(34963) })?;
        let acc_i = accs.len();
        push(
            &mut accs,
            AccMeta {
                bv: bv_i,
                component_type: if use_u32 { 5125 } else { 5123 },
                count: count.checked_mul(3).ok_or(GltfIoError::OutOfBounds)?,
                typ: "SCALAR",
                normalized: false,
                min: None,
                max: None,
            },
        )?;
        push(&mut prims, PrimMeta { indices_acc: acc_i, material_idx: mat_idx })?;
    }

    // Optional per-triangle panel ID scalar accessor (UNSIGNED_SHORT SCALAR in primitive-emitted order).
    let mut tri_panel_acc = None;
    if has_panels && !emitted_tri_panels.as_slice().is_empty() {
        let tp_off = bin.len();
        for &pid in emitted_tri_panels.as_slice().iter() {
            push_bytes(&mut bin, &pid.to_le_bytes())?;
        }
        let tp_len = bin.len() - tp_off;
        pad4(&mut bin, 0)?;
        let tp_bv = bvs.len();
        push(&mut bvs, BvMeta { offset: tp_off, length: tp_len, target: None })?;
        tri_panel_acc = Some(accs.len());
        push(
            &mut accs,
            AccMeta {
                bv: tp_bv,
                component_type: 5123,
                count: emitted_tri_panels.len(),
                typ: "SCALAR",
                normalized: false,
                min: None,
                max: None,
            },
        )?;
    }

    // The JSON repeats all target references for every active material.
    if prims.len().checked_mul(morph_accs.len()).ok_or(GltfIoError::OutOfBounds)? > MAX_ELEMENTS {
        return Err(GltfIoError::OutOfBounds);
    }
    // Names may alias the same long string. Charge each occurrence before escaping
    // (up to six bytes per input byte) so metadata cannot amplify without bound.
    let mut name_bytes = MAX_ELEMENTS;
    for len in joints.iter().map(|j| j.name().len())
        .chain(active_fabrics.as_slice().iter().map(|fab| fab.name.len()))
        .chain(morph_targets.iter().map(|mt| mt.name.len()))
        .chain(geometry.panels.iter().map(|p| p.name.len()))
        .chain(geometry.panels.iter().filter_map(|p| p.host_panel).map(str::len))
    {
        name_bytes = name_bytes.checked_sub(len).ok_or(GltfIoError::OutOfBounds)?;
    }

    // Build deterministic JSON chunk.
    let mut j = BytePut::new(scratch);
    j.s("{\"asset\":{\"version\":\"2.0\",\"generator\":\"blaze-cad-cloth 1\"}");

    // Scene & Nodes: node 0 = GarmentMesh; nodes 1..=J = skeleton joints.
    j.s(",\"scene\":0,\"scenes\":[{\"nodes\":[0");
    if has_skin {
        for (ji, jt) in joints.iter().enumerate() {
            if jt.parent.is_none() {
                j.s(",");
                j.u(ji + 1);
            }
        }
    }
    j.s("]}]");

    j.s(",\"nodes\":[{\"name\":\"BlazeGarment\",\"mesh\":0");
    if has_skin {
        j.s(",\"skin\":0");
    }
    j.s("}");
    if has_skin {
        for (ji, jt) in joints.iter().enumerate() {
            j.s(",{\"name\":");
            let name_s = core::str::from_utf8(jt.name()).map_err(GltfIoError::InvalidJointName)?;
            j.q(name_s);
            if let Some(first) = *first_child.as_slice().get(ji).ok_or(GltfIoError::OutOfBounds)? {
                j.s(",\"children\":[");
                let mut cursor = Some(first);
                while let Some(ci) = cursor {
                    if ci != first { j.s(","); }
                    j.u(ci + 1);
                    cursor = *sibling.as_slice().get(ci).ok_or(GltfIoError::OutOfBounds)?;
                }
                j.s("]");
            }
            j.s(",\"translation\":[");
            j.components(&jt.translation);
            j.s("],\"rotation\":[");
            j.components(&jt.rotation);
            j.s("],\"scale\":[");
            j.components(&jt.scale);
            j.s("]}");
        }
    }
    j.s("]");

    if has_skin {
        j.s(",\"skins\":[{\"name\":\"Armature\",\"inverseBindMatrices\":");
        j.u(ibm_acc.ok_or(GltfIoError::UnsupportedAccessor)?);
        j.s(",\"joints\":[");
        for ji in 0..joints.len() {
            if ji > 0 { j.s(","); }
            j.u(ji + 1);
        }
        j.s("]}]");
    }

    // Materials
    j.s(",\"materials\":[");
    for (mi, &fab) in active_fabrics.as_slice().iter().enumerate() {
        if mi > 0 { j.s(","); }
        if !fab.base_colour.iter().chain([&fab.roughness, &fab.metallic]).all(|v| (0.0..=1.0).contains(v)) {
            return Err(GltfIoError::UnsupportedAccessor);
        }
        j.s("{\"name\":");
        j.q(fab.name);
        j.s(",\"doubleSided\":true,\"pbrMetallicRoughness\":{\"baseColorFactor\":[");
        j.components(&fab.base_colour); j.s(",1]");
        j.s(",\"metallicFactor\":"); j.f(fab.metallic);
        j.s(",\"roughnessFactor\":"); j.f(fab.roughness);
        j.s("}}");
    }
    j.s("]");

    // Meshes (with optional morph targets + targetNames + blaze_panels extras!)
    j.s(",\"meshes\":[{\"name\":\"BlazeGarmentMesh\"");
    if !morph_accs.as_slice().is_empty() {
        j.s(",\"weights\":[");
        for k in 0..morph_accs.len() {
            if k > 0 { j.s(","); }
            j.s("0");
        }
        j.s("]");
    }
    if !morph_accs.as_slice().is_empty() || has_panels {
        j.s(",\"extras\":{");
        let mut need_comma = false;
        if !morph_accs.as_slice().is_empty() {
            j.s("\"targetNames\":[");
            for (k, &(nm, _)) in morph_accs.as_slice().iter().enumerate() {
                if k > 0 { j.s(","); }
                j.q(nm);
            }
            j.s("]");
            need_comma = true;
        }
        if has_panels {
            if need_comma {
                j.s(",");
            }
            j.s("\"blaze_panels\":{\"panels\":[");
            for (idx, pm) in geometry.panels.iter().enumerate() {
                if idx > 0 { j.s(","); }
                j.s("{\"id\":");
                j.u(pm.id);
                j.s(",\"name\":");
                j.q(pm.name);
                j.s(",\"kind\":");
                j.q(pm.kind.as_str());
                j.s(",\"layer\":");
                j.u(pm.layer);
                j.s(",\"material\":");
                j.u(pm.fabric_idx);
                if let Some(host) = pm.host_panel {
                    j.s(",\"host_panel\":");
                    j.q(host);
                }
                j.s("}");
            }
            j.s("]");
            if let Some(tpa) = tri_panel_acc {
                j.s(",\"tri_panel_accessor\":");
                j.u(tpa);
            }
            j.s("}");
        }
        j.s("}");
    }
    j.s(",\"primitives\":[");
    for (pi, p) in prims.as_slice().iter().enumerate() {
        if pi > 0 { j.s(","); }
        j.s("{\"attributes\":{\"POSITION\":");
        j.u(pos_acc);
        j.s(",\"NORMAL\":");
        j.u(nrm_acc);
        j.s(",\"TEXCOORD_0\":");
        j.u(uv_acc);
        if let Some(rpa) = rest_pos_acc {
            j.s(",\"_REST_POS_M\":");
            j.u(rpa);
        }
        if let Some(ca) = color_acc {
            j.s(",\"COLOR_0\":");
            j.u(ca);
        }
        if let (Some(ja), Some(wa)) = (joints_acc, weights_acc) {
            j.s(",\"JOINTS_0\":");
            j.u(ja);
            j.s(",\"WEIGHTS_0\":");
            j.u(wa);
        }
        j.s("},\"indices\":");
        j.u(p.indices_acc);
        j.s(",\"material\":");
        j.u(p.material_idx);
        if !morph_accs.as_slice().is_empty() {
            j.s(",\"targets\":[");
            for (k, &(_, ma)) in morph_accs.as_slice().iter().enumerate() {
                if k > 0 { j.s(","); }
                j.s("{\"POSITION\":");
                j.u(ma);
                j.s("}");
            }
            j.s("]");
        }
        j.s("}");
    }
    j.s("]}]");

    // Accessors
    j.s(",\"accessors\":[");
    for (ai, a) in accs.as_slice().iter().enumerate() {
        if ai > 0 { j.s(","); }
        j.s("{\"bufferView\":"); j.u(a.bv);
        j.s(",\"componentType\":"); j.u(a.component_type);
        if a.normalized {
            j.s(",\"normalized\":true");
        }
        j.s(",\"count\":"); j.u(a.count);
        j.s(",\"type\":"); j.q(a.typ);
        if let (Some(mn), Some(mx)) = (a.min, a.max) {
            j.s(",\"min\":["); j.components(&mn); j.s("]");
            j.s(",\"max\":["); j.components(&mx); j.s("]");
        }
        j.s("}");
    }
    j.s("]");

    // BufferViews & Buffers
    j.s(",\"bufferViews\":[");
    for (bi, bv) in bvs.as_slice().iter().enumerate() {
        if bi > 0 { j.s(","); }
        j.s("{\"buffer\":0,\"byteOffset\":"); j.u(bv.offset);
        j.s(",\"byteLength\":"); j.u(bv.length);
        if let Some(t) = bv.target {
            j.s(",\"target\":"); j.u(t);
        }
        j.s("}");
    }
    j.s("],\"buffers\":[{\"byteLength\":"); j.u(bin.len()); j.s("}]}");

    if let Some(err) = j.failed {
        return Err(GltfIoError::Alloc(err));
    }
    pad4(&mut j.buf, b' ')?;
    pad4(&mut bin, 0)?;

    let total_len = j.buf.len().checked_add(bin.len()).and_then(|n| n.checked_add(28))
        .ok_or(GltfIoError::OutOfBounds)?;
    let total_len = u32::try_from(total_len)?;
    emit(b"glTF")?;
    emit(&2u32.to_le_bytes())?;
    emit(&total_len.to_le_bytes())?;
    emit(&u32::try_from(j.buf.len())?.to_le_bytes())?;
    emit(b"JSON")?;
    emit(j.buf.as_slice())?;
    emit(&u32::try_from(bin.len())?.to_le_bytes())?;
    emit(b"BIN\0")?;
    emit(bin.as_slice())?;
    Ok(())
}

/// Write a deterministic skinned binary glTF 2.0 (`.glb`) without morph targets.
/// Release the returned bytes with `drop_with(alloc)`.
pub fn write_skinned_glb(
    mesh: &GarmentMesh<'_>,
    fabrics: &[Fabric],
    joints: &[JointDef<'_>],
    skin_joints: &[[u16; 4]],
    skin_weights: &[[f32; 4]],
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<cap::Vec<u8>, GltfIoError> {
    let out = write_skinned_glb_with_morphs(mesh, fabrics, joints, skin_joints, skin_weights, &[], alloc, scratch)?;
    Ok(LinearGuard::dismiss(out))
}
