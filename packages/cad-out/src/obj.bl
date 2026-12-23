//! Wavefront OBJ (`.obj`) deterministic writer and strict bounded reader.
//!
//! # Writer
//!
//! Emits canonical UTF-8 Wavefront OBJ via `blaze-text` (zero `core::fmt`, zero `as` casts):
//! vertices (`v`), optional texture coordinates (`vt`), vertex normals (`vn`), object/group
//! headers (`o`, `g`), material library (`mtllib`) and material groups (`usemtl`), and 1-based
//! triangle faces (`f v/vt/vn` or `f v//vn`).
//!
//! # Reader
//!
//! Strictly bounded parser supporting comments (`#`), CRLF/LF, `v` (3 or homogeneous 4 floats),
//! `vt`, `vn`, `o`, `g`, `usemtl`, and `f` with `v`, `v/vt`, `v//vn`, `v/vt/vn`, positive and
//! negative relative indices, and fan triangulation of convex polygons (`>= 3` corners). Returns
//! [`LoadedObj`] with [`LoadedObj::as_soup`] ready for [`blaze_cad_mesh::weld`] and
//! [`blaze_cad_mesh::check`], or fails loudly with exact 1-based line numbers on corrupt,
//! non-finite, out-of-range, or oversized input.

#![blaze::sans_io]

use blaze_cad_mesh::geom::{P3, narrow, plus_zero, plus_zeros, wide};
use blaze_cad_mesh::ids::{MaterialRole, PartId};
use blaze_cad_mesh::{MeshLimits, MeshView, Soup, Twins, Verified, WeldError, WeldOpts, Welded, weld};
use blaze_int::{Int, idx};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::{BTreeMap, Vec}};
use blaze_text::Writes;

use crate::sink::{Bytes, canon};
use crate::{Limits, MM_PER_INCH, MM_PER_M};

/// Coordinate length unit for Wavefront OBJ import and export.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjUnit {
    /// Metres (`m × 1`): native SI unit of `blaze-cad-mesh`.
    Meter,
    /// Millimetres (`m × 1000`): common CAD/slicer export unit.
    Millimeter,
    /// International inches (`m × 1000 / 25.4`).
    Inch,
}

impl ObjUnit {
    /// Multiplier converting metres to this unit.
    #[inline]
    pub const fn scale_from_metres(self) -> f64 {
        match self {
            Self::Millimeter => MM_PER_M,
            Self::Meter => 1.0,
            Self::Inch => MM_PER_M / MM_PER_INCH,
        }
    }

    #[inline]
    pub const fn scale_to_metres(self) -> f64 {
        match self {
            ObjUnit::Meter => 1.0,
            ObjUnit::Millimeter => 1.0 / MM_PER_M,
            ObjUnit::Inch => MM_PER_INCH / MM_PER_M,
        }
    }

    #[inline]
    const fn label(self) -> &'static str {
        match self {
            ObjUnit::Meter => "m",
            ObjUnit::Millimeter => "mm",
            ObjUnit::Inch => "in",
        }
    }
}

/// One named mesh group to export into a Wavefront OBJ file.
#[derive(Clone, Copy, Debug)]
pub struct ObjPart<'a> {
    pub name: &'a str,
    pub mesh: MeshView<'a>,
    /// Optional material names indexed by [`MaterialRole::0`].
    pub material_names: &'a [&'a str],
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ObjOpts<'a, 't> {
    /// Optional comment title written in the header.
    pub title: &'t str,
    /// Unit for emitted vertex coordinates.
    pub unit: ObjUnit,
    /// Optional `mtllib` filename (omitted when empty).
    pub mtllib: &'t str = "",
    pub limits: Limits,
    /// Maximum output size in bytes (default 256 MiB).
    pub max_bytes: u64 = 1 << 28,
    pub alloc: Alloc<'a>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjError {
    EmptyParts,
    TooManyParts { parts: usize, most: u32 },
    TooLarge { bytes: u64, most: u64 },
    NonFinite { part: usize, vertex: usize },
    IndexOverflow,
    Alloc(AllocFailure),
}

impl From<AllocFailure> for ObjError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// Export a single [`Verified`] mesh as deterministic Wavefront OBJ.
pub fn obj_verified<'a>(mesh: &Verified<'_>, opts: ObjOpts<'a, '_>) -> Result<Vec<u8>, ObjError> {
    let parts = [ObjPart {
        name: if opts.title.is_empty() { "part" } else { opts.title },
        mesh: mesh.view(),
        material_names: &[],
    }];
    obj(&parts, opts)
}

/// Export one or more [`ObjPart`]s as deterministic Wavefront OBJ.
pub fn obj<'a>(parts: &[ObjPart<'_>], opts: ObjOpts<'a, '_>) -> Result<Vec<u8>, ObjError> {
    if parts.is_empty() {
        return Err(ObjError::EmptyParts);
    }
    if parts.len() > idx(opts.limits.most_parts) {
        return Err(ObjError::TooManyParts { parts: parts.len(), most: opts.limits.most_parts });
    }

    let scale = opts.unit.scale_from_metres();
    let mut bytes = crate::work_vec(0, opts.alloc)?;
    let mut out = Bytes::new(&mut bytes, opts.alloc);
    out.str("# blaze-cad-out Wavefront OBJ (").str(opts.unit.label()).str(")\n");
    if !opts.title.is_empty() {
        out.str("# ");
        obj_sanitize(opts.title, &mut out);
        out.byte(b'\n');
    }
    if !opts.mtllib.is_empty() {
        out.str("mtllib ");
        obj_sanitize(opts.mtllib, &mut out);
        out.byte(b'\n');
    }

    let mut v_off: u64 = 1;
    let mut vt_off: u64 = 1;
    let mut vn_off: u64 = 1;

    // OBJ material state persists across o/g boundaries. Once the file uses
    // materials, even an unnamed role zero must select its own material.
    let emit_roles = parts.iter().any(|part| {
        !part.material_names.is_empty() || part.mesh.roles().iter().any(|role| role.0 != 0)
    });
    // Keep generated names distinct even when a supplied name sanitizes to
    // "mat_0". Sanitization never introduces the literal letters "mat".
    let mut prefix_repeats = 1;
    for part in parts {
        for &name in part.material_names {
            let rest = name.trim_start_matches("mat");
            let repeats = (name.len() - rest.len()) / 3;
            if repeats >= prefix_repeats && rest.as_bytes().first().is_some_and(|b| !b.is_ascii_alphanumeric()) {
                prefix_repeats = repeats + 1;
            }
        }
    }
    for (pi, part) in parts.iter().enumerate() {
        let view = part.mesh;
        let pname = if part.name.is_empty() { "part" } else { part.name };
        out.str("o ");
        obj_sanitize(pname, &mut out);
        out.byte(b'\n');
        out.str("g ");
        obj_sanitize(pname, &mut out);
        out.byte(b'\n');

        let positions = view.positions();
        for (vi, &pos) in positions.iter().enumerate() {
            let [sx, sy, sz] = wide(pos).map(|x| canon(x * scale));
            if !(sx.is_finite() && sy.is_finite() && sz.is_finite()) {
                return Err(ObjError::NonFinite { part: pi, vertex: vi });
            }
            out.str("v ").float(sx).byte(b' ').float(sy).byte(b' ').float(sz).byte(b'\n');
        }

        let uvs = view.uvs().unwrap_or(&[]);
        let has_uvs = !uvs.is_empty();
        for (vi, &uv) in uvs.iter().enumerate() {
            let [u, v] = uv.map(|x| canon(f64::from(x)));
            if !(u.is_finite() && v.is_finite()) {
                return Err(ObjError::NonFinite { part: pi, vertex: vi });
            }
            out.str("vt ").float(u).byte(b' ').float(v).byte(b'\n');
        }

        let normals = view.normals();
        for (vi, &n) in normals.iter().enumerate() {
            let [nx, ny, nz] = n.map(|x| canon(f64::from(x)));
            if !(nx.is_finite() && ny.is_finite() && nz.is_finite()) {
                return Err(ObjError::NonFinite { part: pi, vertex: vi });
            }
            out.str("vn ").float(nx).byte(b' ').float(ny).byte(b' ').float(nz).byte(b'\n');
        }

        let mut active_role: Option<MaterialRole> = None;

        for (&tri, &role) in view.triangles().iter().zip(view.roles()) {
            if emit_roles {
                if active_role != Some(role) {
                    active_role = Some(role);
                    out.str("usemtl ");
                    let name = part.material_names.get(idx(role.0)).copied().unwrap_or("");
                    if name.is_empty() {
                        for _ in 0..prefix_repeats {
                            out.str("mat");
                        }
                        out.byte(b'_').int(role.0);
                    } else {
                        obj_sanitize(name, &mut out);
                    }
                    out.byte(b'\n');
                }
            }
            out.byte(b'f');
            for &corner in &tri {
                let c_u64 = u64::from(corner);
                let vi = v_off.checked_add(c_u64).ok_or(ObjError::IndexOverflow)?;
                let ni = vn_off.checked_add(c_u64).ok_or(ObjError::IndexOverflow)?;
                out.byte(b' ').int(vi);
                if has_uvs {
                    let ti_idx = vt_off.checked_add(c_u64).ok_or(ObjError::IndexOverflow)?;
                    out.byte(b'/').int(ti_idx).byte(b'/').int(ni);
                } else {
                    out.str("//").int(ni);
                }
            }
            out.byte(b'\n');
        }

        v_off = v_off.checked_add(positions.len().widen_to::<u64>()).ok_or(ObjError::IndexOverflow)?;
        vt_off = vt_off.checked_add(uvs.len().widen_to::<u64>()).ok_or(ObjError::IndexOverflow)?;
        vn_off = vn_off.checked_add(normals.len().widen_to::<u64>()).ok_or(ObjError::IndexOverflow)?;
    }

    out.finish().map_err(ObjError::Alloc)?;
    let len_u64 = bytes.len().widen_to::<u64>();
    if len_u64 > opts.max_bytes {
        return Err(ObjError::TooLarge { bytes: len_u64, most: opts.max_bytes });
    }
    Ok(LinearGuard::dismiss(bytes))
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ObjReadOpts<'a, 's> {
    /// Unit of coordinates in the input OBJ (converted back into metres).
    pub unit: ObjUnit,
    pub limits: Limits,
    /// Maximum input byte length allowed (default 256 MiB).
    pub max_bytes: u64 = 1 << 28,
    /// Maximum `v` vertices allowed (default 2^24).
    pub max_vertices: u32 = 1 << 24,
    /// Maximum triangulated faces allowed (default 2^24).
    pub max_triangles: u32 = 1 << 24,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// Decoded Wavefront OBJ geometry in metres, ready to weld via [`LoadedObj::as_soup`].
#[derive(Debug)]
#[blaze::linear]
pub struct LoadedObj {
    /// Raw `v` table converted into metres.
    pub positions: Vec<P3>,
    /// Raw `vn` table.
    pub normals: Vec<P3>,
    /// Raw `vt` table.
    pub uvs: Vec<[f32; 2]>,
    /// Triangulated face corners in metres.
    pub corners: Vec<[P3; 3]>,
    /// Per-triangle vertex normals when all three corners referenced a `vn` entry.
    pub corner_normals: Vec<Option<[P3; 3]>>,
    /// Per-triangle UVs when all three corners referenced a `vt` entry.
    pub corner_uvs: Vec<Option<[[f32; 2]; 3]>>,
    /// Sequential part id per triangle (from `o`/`g` declarations).
    pub parts: Vec<PartId>,
    /// Sequential material role per triangle (from `usemtl` declarations).
    pub roles: Vec<MaterialRole>,
    /// Number of distinct `o`/`g` groups observed (at least 1 when non-empty).
    pub part_count: u32,
    /// Number of distinct `usemtl` material groups observed (at least 1 when non-empty).
    pub role_count: u32,
}

impl DropWith<Alloc<'_>> for LoadedObj {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.positions.drop_with(alloc);
        self.normals.drop_with(alloc);
        self.uvs.drop_with(alloc);
        self.corners.drop_with(alloc);
        self.corner_normals.drop_with(alloc);
        self.corner_uvs.drop_with(alloc);
        self.parts.drop_with(alloc);
        self.roles.drop_with(alloc);
    }
}

impl LoadedObj {
    /// Borrow the triangulated faces as a [`Soup`] for [`blaze_cad_mesh::weld`].
    #[inline]
    pub fn as_soup(&self) -> Soup<'_> {
        Soup { corners: &self.corners, parts: &self.parts, roles: &self.roles }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ObjReadError {
    TooLarge { bytes: u64, most: u64 },
    TooManyVertices { vertices: u32, most: u32 },
    TooManyTriangles { triangles: u32, most: u32 },
    Empty,
    Syntax { line: u32, expected: &'static str },
    BadFloat { line: u32 },
    NonFinite { line: u32 },
    ZeroWeight { line: u32 },
    ZeroIndex { line: u32 },
    IndexOutOfRange { line: u32, index: i64, len: usize },
    DegenerateFace { line: u32, corners: usize },
    Weld(WeldError),
    Alloc(AllocFailure),
    Utf8(core::str::Utf8Error),
}

impl From<AllocFailure> for ObjReadError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// Strictly parse a Wavefront OBJ byte buffer into [`LoadedObj`] (coordinates scaled into metres).
pub fn read_obj<'a>(bytes: &[u8], opts: ObjReadOpts<'a, '_>) -> Result<LoadedObj, ObjReadError> {
    let byte_len = bytes.len().widen_to::<u64>();
    if byte_len > opts.max_bytes {
        return Err(ObjReadError::TooLarge { bytes: byte_len, most: opts.max_bytes });
    }
    let text = core::str::from_utf8(bytes).map_err(ObjReadError::Utf8)?;
    let to_m = opts.unit.scale_to_metres();

    let mut positions = crate::work_vec::<P3>(0, opts.alloc)?;
    let mut normals = crate::work_vec::<P3>(0, opts.alloc)?;
    let mut uvs = crate::work_vec::<[f32; 2]>(0, opts.alloc)?;
    let mut corners = crate::work_vec::<[P3; 3]>(0, opts.alloc)?;
    let mut corner_normals = crate::work_vec::<Option<[P3; 3]>>(0, opts.alloc)?;
    let mut corner_uvs = crate::work_vec::<Option<[[f32; 2]; 3]>>(0, opts.alloc)?;
    let mut parts = crate::work_vec::<PartId>(0, opts.alloc)?;
    let mut roles = crate::work_vec::<MaterialRole>(0, opts.alloc)?;

    // Track distinct group and material slices (borrowed directly from `text`, zero string copies).
    let mut group_names = crate::guard(BTreeMap::new(), opts.scratch);
    let mut mat_names = crate::guard(BTreeMap::new(), opts.scratch);

    let mut current_part = PartId(0);
    let mut current_role = MaterialRole(0);

    for (line_idx, raw_line) in text.lines().enumerate() {
        let line_no = u32::try_from(line_idx.saturating_add(1)).unwrap_or(u32::MAX);
        let no_comment = match raw_line.split_once('#') {
            Some((head, _)) => head,
            None => raw_line,
        };
        let line = no_comment.trim();
        if line.is_empty() {
            continue;
        }
        let mut tokens = line.split_ascii_whitespace();
        let Some(keyword) = tokens.next() else {
            continue;
        };
        match keyword {
            "v" => {
                let count = u32::try_from(positions.len()).unwrap_or(u32::MAX);
                if count >= opts.max_vertices {
                    return Err(ObjReadError::TooManyVertices {
                        vertices: count.saturating_add(1),
                        most: opts.max_vertices,
                    });
                }
                let x = parse_next_f64(&mut tokens, line_no, "vertex x")?;
                let y = parse_next_f64(&mut tokens, line_no, "vertex y")?;
                let z = parse_next_f64(&mut tokens, line_no, "vertex z")?;
                let w = match tokens.next() {
                    Some(tok) => {
                        // Extended xyz rgb records would otherwise scale the
                        // position by the reciprocal of the red channel.
                        if tokens.next().is_some() {
                            return Err(ObjReadError::Syntax { line: line_no, expected: "v x y z [w]" });
                        }
                        let wv = parse_finite_f64(tok, line_no)?;
                        if wv == 0.0 {
                            return Err(ObjReadError::ZeroWeight { line: line_no });
                        }
                        // Tiny weights are valid for proportionally small coordinates.
                        // Bound the quotient before division, leaving rounding headroom
                        // for the final f32 conversion.
                        if wv.abs() < 1.0 {
                            let limit = (2.0 * f64::from(f32::MAX) / to_m) * wv.abs();
                            if x.abs().max(y.abs()).max(z.abs()) > limit {
                                return Err(ObjReadError::NonFinite { line: line_no });
                            }
                        }
                        wv
                    }
                    None => 1.0,
                };
                let p_m = narrow([(x / w) * to_m, (y / w) * to_m, (z / w) * to_m]);
                if !p_m.iter().all(|c| c.is_finite()) {
                    return Err(ObjReadError::NonFinite { line: line_no });
                }
                with alloc = opts.alloc { positions.try_push(plus_zeros(p_m)) }.map_err(|r| r.why)?;
            }
            "vn" => {
                let count = u32::try_from(normals.len()).unwrap_or(u32::MAX);
                if count >= opts.max_vertices {
                    return Err(ObjReadError::TooManyVertices {
                        vertices: count.saturating_add(1),
                        most: opts.max_vertices,
                    });
                }
                let x = parse_next_f64(&mut tokens, line_no, "normal x")?;
                let y = parse_next_f64(&mut tokens, line_no, "normal y")?;
                let z = parse_next_f64(&mut tokens, line_no, "normal z")?;
                let n = narrow([x, y, z]);
                if !n.iter().all(|c| c.is_finite()) {
                    return Err(ObjReadError::NonFinite { line: line_no });
                }
                with alloc = opts.alloc { normals.try_push(plus_zeros(n)) }.map_err(|r| r.why)?;
            }
            "vt" => {
                let count = u32::try_from(uvs.len()).unwrap_or(u32::MAX);
                if count >= opts.max_vertices {
                    return Err(ObjReadError::TooManyVertices {
                        vertices: count.saturating_add(1),
                        most: opts.max_vertices,
                    });
                }
                let u = parse_next_f64(&mut tokens, line_no, "texcoord u")?;
                let v = match tokens.next() {
                    Some(tok) => parse_finite_f64(tok, line_no)?,
                    None => 0.0,
                };
                let [u, v, _] = narrow([u, v, 0.0]);
                if !(u.is_finite() && v.is_finite()) {
                    return Err(ObjReadError::NonFinite { line: line_no });
                }
                with alloc = opts.alloc { uvs.try_push([plus_zero(u), plus_zero(v)]) }.map_err(|r| r.why)?;
            }
            "o" | "g" => {
                let name = tokens.next().unwrap_or("default");
                current_part = PartId(intern_name(&mut group_names, opts.scratch, name, opts.limits.most_parts, line_no)?);
            }
            "usemtl" => {
                let name = tokens.next().unwrap_or("default");
                current_role = MaterialRole(intern_name(&mut mat_names, opts.scratch, name, opts.limits.most_parts, line_no)?);
            }
            "f" => {
                // Reserve the implicit group only if a face actually uses it.
                if group_names.is_empty() {
                    current_part = PartId(intern_name(&mut group_names, opts.scratch, "", opts.limits.most_parts, line_no)?);
                }
                if mat_names.is_empty() {
                    current_role = MaterialRole(intern_name(&mut mat_names, opts.scratch, "", opts.limits.most_parts, line_no)?);
                }
                // Stream the fan. Even an oversized face only needs two retained corners.
                let parse = |tok: &str| parse_face_corner(tok, line_no, &positions, &uvs, &normals);
                let short = |corners| ObjReadError::DegenerateFace { line: line_no, corners };
                let c0 = parse(tokens.next().ok_or_else(|| short(0))?)?;
                let mut c1 = parse(tokens.next().ok_or_else(|| short(1))?)?;
                if tokens.clone().next().is_none() {
                    return Err(short(2));
                }
                for tok in tokens {
                    if corners.len() >= idx(opts.max_triangles) {
                        return Err(ObjReadError::TooManyTriangles {
                            triangles: opts.max_triangles.saturating_add(1),
                            most: opts.max_triangles,
                        });
                    }
                    let c2 = parse(tok)?;
                    with alloc = opts.alloc { corners.try_push([c0.v, c1.v, c2.v]) }.map_err(|r| r.why)?;
                    let tri_n = c0.vn.zip(c1.vn).zip(c2.vn).map(|((a, b), c)| [a, b, c]);
                    let tri_uv = c0.vt.zip(c1.vt).zip(c2.vt).map(|((a, b), c)| [a, b, c]);
                    with alloc = opts.alloc {
                        corner_normals.try_push(tri_n).map_err(|r| r.why)?;
                        corner_uvs.try_push(tri_uv).map_err(|r| r.why)?;
                        parts.try_push(current_part).map_err(|r| r.why)?;
                        roles.try_push(current_role).map_err(|r| r.why)?;
                    }
                    c1 = c2;
                }
            }
            // Standard non-geometry directives ignored cleanly.
            "mtllib" | "s" | "l" | "p" | "vp" | "cstype" | "deg" | "bmat" | "step" | "curv" | "curv2" | "surf"
            | "parm" | "trim" | "hole" | "scrv" | "sp" | "end" | "con" | "bevel" | "c_interp" | "d_interp" | "lod"
            | "shadow_obj" | "trace_obj" | "ctech" | "stech" => {}
            _ => {
                return Err(ObjReadError::Syntax { line: line_no, expected: "valid OBJ directive" });
            }
        }
    }

    if corners.is_empty() {
        return Err(ObjReadError::Empty);
    }

    let part_count: u32 = crate::checked_int(group_names.len(), ObjReadError::Syntax {
        line: u32::MAX, expected: "part count in u32",
    })?;
    let role_count: u32 = crate::checked_int(mat_names.len(), ObjReadError::Syntax {
        line: u32::MAX, expected: "material count in u32",
    })?;

    Ok(LoadedObj {
        positions: LinearGuard::dismiss(positions),
        normals: LinearGuard::dismiss(normals),
        uvs: LinearGuard::dismiss(uvs),
        corners: LinearGuard::dismiss(corners),
        corner_normals: LinearGuard::dismiss(corner_normals),
        corner_uvs: LinearGuard::dismiss(corner_uvs),
        parts: LinearGuard::dismiss(parts),
        roles: LinearGuard::dismiss(roles),
        part_count,
        role_count,
    })
}

/// Parse a Wavefront OBJ buffer and immediately weld its triangle soup into an indexed [`Welded`]
/// mesh in `opts.alloc`.
pub fn read_obj_welded<'a>(bytes: &[u8], opts: ObjReadOpts<'a, '_>) -> Result<Welded<'a>, ObjReadError> {
    let loaded = read_obj(
        bytes,
        ObjReadOpts {
            unit: opts.unit,
            limits: opts.limits,
            max_bytes: opts.max_bytes,
            max_vertices: opts.max_vertices,
            max_triangles: opts.max_triangles,
            alloc: opts.scratch,
            scratch: opts.scratch,
        },
    )?;
    let mut mlimits = MeshLimits::SHIPPED;
    mlimits.most_triangles = opts.max_triangles;
    mlimits.most_vertices = opts.max_vertices;
    let result = weld(
        loaded.as_soup(),
        WeldOpts { twins: Twins::Keep, limits: mlimits, alloc: opts.alloc, scratch: opts.scratch },
    );
    loaded.drop_with(opts.scratch);
    result.map_err(ObjReadError::Weld)
}

#[derive(Clone, Copy)]
struct FaceCorner {
    v: P3,
    vt: Option<[f32; 2]>,
    vn: Option<P3>,
}

fn parse_face_corner(
    tok: &str,
    line: u32,
    positions: &[P3],
    uvs: &[[f32; 2]],
    normals: &[P3],
) -> Result<FaceCorner, ObjReadError> {
    let mut parts = tok.split('/');
    let Some(v_str) = parts.next() else {
        return Err(ObjReadError::Syntax { line, expected: "vertex index" });
    };
    let v = resolve_obj_index(v_str, positions, line)?;
    let vt = match parts.next() {
        None | Some("") => None,
        Some(s) => Some(resolve_obj_index(s, uvs, line)?),
    };
    let vn = match parts.next() {
        None | Some("") => None,
        Some(s) => Some(resolve_obj_index(s, normals, line)?),
    };
    if parts.next().is_some() {
        return Err(ObjReadError::Syntax { line, expected: "at most v/vt/vn" });
    }
    Ok(FaceCorner { v, vt, vn })
}

fn resolve_obj_index<T: Copy>(tok: &str, values: &[T], line: u32) -> Result<T, ObjReadError> {
    let len = values.len();
    let Ok(raw) = tok.parse::<i64>() else {
        return Err(ObjReadError::Syntax { line, expected: "integer index" });
    };
    if raw == 0 {
        return Err(ObjReadError::ZeroIndex { line });
    }
    let resolved: i64 = if raw > 0 {
        raw - 1
    } else {
        let len_i64: i64 = crate::checked_int(len, ObjReadError::IndexOutOfRange { line, index: raw, len })?;
        len_i64.checked_add(raw).ok_or(ObjReadError::IndexOutOfRange { line, index: raw, len })?
    };
    let Ok(u) = usize::try_from(resolved) else {
        return Err(ObjReadError::IndexOutOfRange { line, index: raw, len });
    };
    values.get(u).copied().ok_or(ObjReadError::IndexOutOfRange { line, index: raw, len })
}

fn intern_name<'t>(
    table: &mut BTreeMap<&'t str, u32>,
    scratch: Alloc<'_>,
    name: &'t str,
    most: u32,
    line: u32,
) -> Result<u32, ObjReadError> {
    if let Some(&id) = table.get(name) {
        return Ok(id);
    }
    let id = u32::try_from(table.len()).unwrap_or(u32::MAX);
    if id >= most {
        return Err(ObjReadError::Syntax { line, expected: "group count within limits" });
    }
    let _previous = with alloc = scratch { table.try_insert(name, id) }.map_err(|r| r.why)?;
    Ok(id)
}

fn parse_next_f64<'a>(
    tokens: &mut impl Iterator<Item = &'a str>,
    line: u32,
    expected: &'static str,
) -> Result<f64, ObjReadError> {
    let Some(tok) = tokens.next() else {
        return Err(ObjReadError::Syntax { line, expected });
    };
    parse_finite_f64(tok, line)
}

fn parse_finite_f64(tok: &str, line: u32) -> Result<f64, ObjReadError> {
    if tok.is_empty()
        || !tok
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'+' | b'-' | b'.' | b'e' | b'E'))
    {
        return Err(ObjReadError::BadFloat { line });
    }
    let Ok(v) = tok.parse::<f64>() else {
        return Err(ObjReadError::BadFloat { line });
    };
    if !v.is_finite() {
        return Err(ObjReadError::NonFinite { line });
    }
    Ok(v)
}

fn obj_sanitize(text: &str, out: &mut Bytes<'_, '_>) {
    for b in text.bytes() {
        if (0x21..=0x7E).contains(&b) && b != b'#' && b != b'\\' {
            out.byte(b);
        } else {
            out.byte(b'_');
        }
    }
}
