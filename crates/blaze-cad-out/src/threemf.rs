//! Pure `#![no_std]` 3MF (3D Manufacturing Format, Core Spec 1.3 + Materials & Properties
//! Extension) exporter: deterministic OPC ZIP container with `[Content_Types].xml`, `_rels/.rels`,
//! and `3D/3dmodel.model`.
//!
//! # Features
//!
//! - **Deterministic OPC ZIP**: PKZIP 2.0 archive using `blaze-deflate` raw DEFLATE (method 8)
//!   or Stored (method 0), IEEE CRC-32 (`blaze_deflate::crc32`), and fixed DOS timestamp `0`
//!   (time `0x0000`, date `0x0000`) so output bytes are bit-for-bit identical everywhere.
//! - **Declared physical units**: `millimeter`, `centimeter`, `meter`, `inch`, `foot`, `micron`.
//! - **Multi-part assemblies**: multiple [`ThreeMfPart`]s with optional affine transforms on
//!   `<build><item .../></build>`.
//! - **Multi-color AMS plates**: `<m:colorgroup id="1">` (`xmlns:m="http://schemas.microsoft.com/3dmanufacturing/material/2015/02"`)
//!   with per-part colors (`pid`/`pindex` on `<object>`) and optional per-triangle role color tables
//!   (`pid`/`p1` on `<triangle>`).

#![blaze::sans_io]

use blaze_cad_mesh::Verified;
use blaze_cad_mesh::geom::wide;
use blaze_deflate::{DeflateError, Level, crc32, deflate};
use blaze_int::{Int, idx};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};
use blaze_text::Writes;

use crate::Limits;
use crate::scene::Matrix;
use crate::sink::{Bytes, canon, xml_escape};

const ZIP_LOCAL_FILE_HEADER_SIG: u32 = 0x0403_4b50;
const ZIP_CENTRAL_DIR_HEADER_SIG: u32 = 0x0201_4b50;
const ZIP_EOCD_SIG: u32 = 0x0605_4b50;
const ZIP_VERSION_20: u16 = 20;
const ZIP_METHOD_STORED: u16 = 0;
const ZIP_METHOD_DEFLATE: u16 = 8;

const CONTENT_TYPES_XML: &[u8] = b"<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n\
<Types xmlns=\"http://schemas.openxmlformats.org/package/2006/content-types\">\n\
  <Default Extension=\"rels\" ContentType=\"application/vnd.openxmlformats-package.relationships+xml\"/>\n\
  <Default Extension=\"model\" ContentType=\"application/vnd.ms-package.3dmanufacturing-3dmodel+xml\"/>\n\
</Types>\n";

const RELS_XML: &[u8] = b"<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n\
<Relationships xmlns=\"http://schemas.openxmlformats.org/package/2006/relationships\">\n\
  <Relationship Target=\"/3D/3dmodel.model\" Id=\"rel0\" Type=\"http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel\"/>\n\
</Relationships>\n";

/// Length unit declared on `<model unit="...">` in `3D/3dmodel.model`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ThreeMfUnit {
    Micron,
    Millimeter,
    Centimeter,
    Meter,
    Inch,
    Foot,
}

impl ThreeMfUnit {
    /// 3MF specification attribute spelling.
    #[inline]
    pub const fn xml_name(self) -> &'static str {
        match self {
            ThreeMfUnit::Micron => "micron",
            ThreeMfUnit::Millimeter => "millimeter",
            ThreeMfUnit::Centimeter => "centimeter",
            ThreeMfUnit::Meter => "meter",
            ThreeMfUnit::Inch => "inch",
            ThreeMfUnit::Foot => "foot",
        }
    }

    /// Multiplier converting metres to this unit.
    #[inline]
    pub const fn scale_from_metres(self) -> f64 {
        match self {
            ThreeMfUnit::Micron => 1_000_000.0,
            ThreeMfUnit::Millimeter => 1000.0,
            ThreeMfUnit::Centimeter => 100.0,
            ThreeMfUnit::Meter => 1.0,
            ThreeMfUnit::Inch => 1000.0 / 25.4,
            ThreeMfUnit::Foot => 1000.0 / 304.8,
        }
    }
}

/// ZIP compression method used for entries in the 3MF OPC archive.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ThreeMfCompression {
    /// Uncompressed ZIP entries (method 0, fastest, zero deflate scratch).
    Stored,
    /// Raw DEFLATE via `blaze-deflate` (method 8, standard 3MF compression).
    Deflate(Level),
}

/// One solid part inside a 3MF multi-part assembly.
#[derive(Clone, Copy, Debug)]
pub struct ThreeMfPart<'a> {
    /// Human-readable object name (XML-escaped).
    pub name: &'a str,
    /// Verified closed manifold mesh (coordinates in metres, scaled to [`ThreeMfUnit`]).
    pub mesh: &'a Verified<'a>,
    /// Optional sRGB RGBA color (`[r, g, b, a]`) for multi-color AMS plates.
    pub color: Option<[u8; 4]>,
    /// Optional per-`MaterialRole` sRGB RGBA palette: if non-empty and a triangle's role index
    /// is in range, that triangle receives its own color entry in `<m:colorgroup>`.
    pub role_colors: &'a [[u8; 4]],
    /// Optional affine placement matrix in metres (translation scaled into [`ThreeMfUnit`]).
    pub transform: Option<Matrix>,
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ThreeMfOpts<'a, 's, 't> {
    /// Optional `<metadata name="Title">` value.
    pub title: &'t str,
    /// Declared unit for all vertices and item translations.
    pub unit: ThreeMfUnit,
    /// ZIP entry compression mode (default: `Deflate(Level::Fast)`).
    pub compression: ThreeMfCompression = ThreeMfCompression::Deflate(Level::Fast),
    /// Caps from [`Limits`].
    pub limits: Limits,
    /// Maximum compressed 3MF archive size in bytes (must fit ZIP32 `u32::MAX`).
    pub max_bytes: u32 = u32::MAX,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ThreeMfError {
    /// Zero parts were supplied.
    EmptyParts,
    /// Part count exceeded `limits.most_parts` or `u16::MAX` ZIP limits.
    TooManyParts { parts: usize, most: u32 },
    /// A vertex or transform entry was non-finite after scaling into `unit`.
    NonFinite { part: usize },
    /// A transform matrix was singular (zero determinant).
    SingularTransform { part: usize },
    /// Archive or entry size exceeded `opts.max_bytes` or ZIP32 `u32::MAX`.
    TooLarge { bytes: u64, most: u64 },
    /// Compression failed inside `blaze-deflate`.
    Deflate(DeflateError),
    Alloc(AllocFailure),
}

impl From<AllocFailure> for ThreeMfError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// Export a single [`Verified`] mesh as a 3MF OPC ZIP archive.
pub fn threemf_mesh<'a>(
    mesh: &Verified<'_>,
    opts: ThreeMfOpts<'a, '_, '_>,
) -> Result<Vec<u8>, ThreeMfError> {
    let parts = [ThreeMfPart {
        name: if opts.title.is_empty() { "part" } else { opts.title },
        mesh,
        color: None,
        role_colors: &[],
        transform: None,
    }];
    threemf(&parts, opts)
}

/// Export a multi-part assembly as a deterministic 3MF OPC ZIP archive.
pub fn threemf<'a>(
    parts: &[ThreeMfPart<'_>],
    opts: ThreeMfOpts<'a, '_, '_>,
) -> Result<Vec<u8>, ThreeMfError> {
    if parts.is_empty() {
        return Err(ThreeMfError::EmptyParts);
    }
    if parts.len() > idx(opts.limits.most_parts) {
        return Err(ThreeMfError::TooManyParts { parts: parts.len(), most: opts.limits.most_parts });
    }

    let mut model_xml = Vec::new();
    if let Err(error) = build_model_xml(parts, opts.title, opts.unit, opts.scratch, &mut model_xml) {
        model_xml.drop_with(opts.scratch);
        return Err(error);
    }

    let entries: [(&[u8], &[u8]); 3] = [
        (b"[Content_Types].xml", CONTENT_TYPES_XML),
        (b"_rels/.rels", RELS_XML),
        (b"3D/3dmodel.model", model_xml.as_slice()),
    ];

    let archive = write_deterministic_zip(&entries, opts.compression, opts.max_bytes, opts.alloc, opts.scratch);
    model_xml.drop_with(opts.scratch);
    archive
}

fn build_model_xml(
    parts: &[ThreeMfPart<'_>],
    title: &str,
    unit: ThreeMfUnit,
    scratch: Alloc<'_>,
    xml: &mut blaze_own::cap::Vec<u8>,
) -> Result<(), ThreeMfError> {
    // 1. Collect deterministic deduplicated palette for `<m:colorgroup id="1">`.
    let mut palette = crate::work_vec::<[u8; 4]>(0, scratch)?;
    with alloc = scratch {
        for part in parts {
            if let Some(color) = part.color {
                palette.try_push(color).map_err(|r| r.why)?;
            }
            palette.try_extend_from_slice(part.role_colors)?;
        }
    }
    palette.sort_unstable();
    palette.dedup();
    // Every query below comes from these same immutable tables. Its lower
    // bound is its exact index among at most 2^32 distinct RGBA values.
    let color_index = |rgba: [u8; 4]| palette.partition_point(|c| *c < rgba);

    let has_colors = !palette.is_empty();
    let scale = unit.scale_from_metres();
    let mut out = Bytes::new(xml, scratch);

    out.str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
    out.str("<model unit=\"");
    out.str(unit.xml_name());
    out.str("\" xml:lang=\"en-US\" xmlns=\"http://schemas.microsoft.com/3dmanufacturing/core/2015/02\"");
    if has_colors {
        out.str(" xmlns:m=\"http://schemas.microsoft.com/3dmanufacturing/material/2015/02\"");
    }
    out.str(">\n");

    if !title.is_empty() {
        out.str("  <metadata name=\"Title\">");
        xml_escape(title, &mut out);
        out.str("</metadata>\n");
    }
    out.str("  <metadata name=\"Application\">blaze-cad-out</metadata>\n");

    out.str("  <resources>\n");

    // Color group id="1" when any color is present.
    let first_object_id: u32 = if has_colors {
        out.str("    <m:colorgroup id=\"1\">\n");
        for &[r, g, b, a] in palette.iter() {
            out.str("      <m:color color=\"#");
            put_hex_byte(&mut out, r);
            put_hex_byte(&mut out, g);
            put_hex_byte(&mut out, b);
            if a != 255 {
                put_hex_byte(&mut out, a);
            }
            out.str("\"/>\n");
        }
        out.str("    </m:colorgroup>\n");
        2
    } else {
        1
    };

    let object_id = |pi: usize| -> Result<u32, ThreeMfError> {
        let limit = ThreeMfError::TooManyParts {
            parts: parts.len(),
            most: if has_colors { u32::MAX - 1 } else { u32::MAX },
        };
        let offset: u32 = crate::checked_int(pi, limit)?;
        first_object_id.checked_add(offset).ok_or(limit)
    };

    // Emit each part as a mesh `<object>`.
    for (pi, part) in parts.iter().enumerate() {
        let obj_id = object_id(pi)?;

        out.str("    <object id=\"").int(obj_id).str("\" type=\"model\"");
        if !part.name.is_empty() {
            out.str(" name=\"");
            xml_escape(part.name, &mut out);
            out.byte(b'"');
        }
        if let Some(color) = part.color {
            out.str(" pid=\"1\" pindex=\"").int(color_index(color)).byte(b'"');
        }
        out.str(">\n      <mesh>\n        <vertices>\n");

        let view = part.mesh.view();
        // The verified solid is closed by position. Separate shading vertices
        // at a UV or normal seam must share one 3MF vertex index.
        let spots = crate::guard(part.mesh.spots(scratch)?, scratch);
        for &vertex in spots.first.iter() {
            let pos = mesh_entry(view.positions(), vertex)?;
            let [sx, sy, sz] = wide(pos).map(|x| canon(x * scale));
            if !(sx.is_finite() && sy.is_finite() && sz.is_finite()) {
                return Err(ThreeMfError::NonFinite { part: pi });
            }
            out.str("          <vertex x=\"")
                .float(sx)
                .str("\" y=\"")
                .float(sy)
                .str("\" z=\"")
                .float(sz)
                .str("\"/>\n");
        }
        out.str("        </vertices>\n        <triangles>\n");

        for (&vertices, role) in view.triangles().iter().zip(view.roles()) {
            let [a, b, c] = vertices.map(|v| mesh_entry(&spots.of_vertex, v));
            out.str("          <triangle v1=\"")
                .int(a?)
                .str("\" v2=\"")
                .int(b?)
                .str("\" v3=\"")
                .int(c?)
                .byte(b'"');
            let role_idx = idx(role.0);
            if let Some(&rgba) = part.role_colors.get(role_idx) {
                out.str(" pid=\"1\" p1=\"").int(color_index(rgba)).byte(b'"');
            }
            out.str("/>\n");
        }

        out.str("        </triangles>\n      </mesh>\n    </object>\n");
    }

    out.str("  </resources>\n  <build>\n");

    for (pi, part) in parts.iter().enumerate() {
        let obj_id = object_id(pi)?;
        out.str("    <item objectid=\"").int(obj_id).byte(b'"');
        if let Some(m) = part.transform {
            if !m.linear.iter().flatten().chain(m.translation.iter()).all(|x| x.is_finite()) {
                return Err(ThreeMfError::NonFinite { part: pi });
            }
            let det = m.det();
            if !det.is_finite() {
                return Err(ThreeMfError::NonFinite { part: pi });
            }
            if det == 0.0 {
                return Err(ThreeMfError::SingularTransform { part: pi });
            }
            let [tx, ty, tz] = m.translation.map(|x| canon(x * scale));
            if !(tx.is_finite() && ty.is_finite() && tz.is_finite()) {
                return Err(ThreeMfError::NonFinite { part: pi });
            }
            // 3MF uses row-vector 4x3 matrix: m00 m10 m20 m01 m11 m21 m02 m12 m22 tx ty tz.
            let [[a, b, c], [d, e, f], [g, h, i]] = m.linear;
            let vals = [a, d, g, b, e, h, c, f, i, tx, ty, tz].map(canon);
            out.str(" transform=\"");
            for (k, &v) in vals.iter().enumerate() {
                if k > 0 {
                    out.byte(b' ');
                }
                out.float(v);
            }
            out.byte(b'"');
        }
        out.str("/>\n");
    }

    out.str("  </build>\n</model>\n");
    out.finish().map_err(ThreeMfError::Alloc)
}

fn mesh_entry<T: Copy>(column: &[T], vertex: u32) -> Result<T, AllocFailure> {
    let index = idx(vertex);
    column.get(index).copied().ok_or_else(|| AllocFailure::CapacityOverflow {
        what: "3MF mesh column",
        len: column.len(),
        additional: index.saturating_sub(column.len()).saturating_add(1),
    })
}

struct ZipEntryMeta<'a> {
    name_len: u16,
    name: &'a [u8],
    method: u16,
    crc: u32,
    comp_len: u32,
    uncomp_len: u32,
    local_offset: u32,
}

fn write_deterministic_zip<'a>(
    entries: &[(&[u8], &[u8]); 3],
    compression: ThreeMfCompression,
    max_bytes: u32,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<Vec<u8>, ThreeMfError> {
    let mut out = crate::work_vec(0, alloc)?;
    let mut metas = crate::work_vec::<ZipEntryMeta<'_>>(entries.len(), scratch)?;
    let mut comp_buf = blaze_own::Vec::new_in(scratch);

    for &(name, data) in entries {
        let local_offset = to_zip_u32(out.len(), max_bytes)?;
        let uncomp_len = to_zip_u32(data.len(), max_bytes)?;
        let name_len: u16 = crate::checked_int(name.len(), ThreeMfError::TooLarge {
            bytes: name.len().widen_to::<u64>(),
            most: u64::from(u16::MAX),
        })?;
        let crc = crc32(data);

        let (method, payload): (u16, &[u8]) = match compression {
            ThreeMfCompression::Stored => (ZIP_METHOD_STORED, data),
            ThreeMfCompression::Deflate(level) => {
                comp_buf.clear();
                deflate(data, level, scratch, &mut comp_buf).map_err(ThreeMfError::Deflate)?;
                (ZIP_METHOD_DEFLATE, comp_buf.as_slice())
            }
        };
        let comp_len = to_zip_u32(payload.len(), max_bytes)?;

        // Local File Header (30 bytes + name + payload).
        with alloc = alloc {
            out.try_extend_from_slice(&ZIP_LOCAL_FILE_HEADER_SIG.to_le_bytes())?;
            out.try_extend_from_slice(&ZIP_VERSION_20.to_le_bytes())?;
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // flags
            out.try_extend_from_slice(&method.to_le_bytes())?;
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // DOS mod time = 0 (deterministic)
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // DOS mod date = 0 (deterministic)
            out.try_extend_from_slice(&crc.to_le_bytes())?;
            out.try_extend_from_slice(&comp_len.to_le_bytes())?;
            out.try_extend_from_slice(&uncomp_len.to_le_bytes())?;
            out.try_extend_from_slice(&name_len.to_le_bytes())?;
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // extra len
            out.try_extend_from_slice(name)?;
            out.try_extend_from_slice(payload)?;
        }

        check_cap(out.len(), max_bytes)?;
        let meta = ZipEntryMeta { name, name_len, method, crc, comp_len, uncomp_len, local_offset };
        with alloc = scratch { metas.try_push(meta) }.map_err(|r| r.why)?;
    }

    let cd_offset = to_zip_u32(out.len(), max_bytes)?;

    // Central Directory Headers (46 bytes + name each).
    for meta in metas.iter() {
        let name_len = meta.name_len;
        with alloc = alloc {
            out.try_extend_from_slice(&ZIP_CENTRAL_DIR_HEADER_SIG.to_le_bytes())?;
            out.try_extend_from_slice(&ZIP_VERSION_20.to_le_bytes())?; // version made by
            out.try_extend_from_slice(&ZIP_VERSION_20.to_le_bytes())?; // version needed
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // flags
            out.try_extend_from_slice(&meta.method.to_le_bytes())?;
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // DOS mod time = 0
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // DOS mod date = 0
            out.try_extend_from_slice(&meta.crc.to_le_bytes())?;
            out.try_extend_from_slice(&meta.comp_len.to_le_bytes())?;
            out.try_extend_from_slice(&meta.uncomp_len.to_le_bytes())?;
            out.try_extend_from_slice(&name_len.to_le_bytes())?;
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // extra len
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // comment len
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // disk start
            out.try_extend_from_slice(&0u16.to_le_bytes())?; // internal attrs
            out.try_extend_from_slice(&0u32.to_le_bytes())?; // external attrs
            out.try_extend_from_slice(&meta.local_offset.to_le_bytes())?;
            out.try_extend_from_slice(meta.name)?;
        }
        check_cap(out.len(), max_bytes)?;
    }

    let cd_end = to_zip_u32(out.len(), max_bytes)?;
    let cd_size = cd_end - cd_offset;
    let entry_count: u16 = crate::checked_int(metas.len(), ThreeMfError::TooLarge {
        bytes: metas.len().widen_to::<u64>(),
        most: u64::from(u16::MAX),
    })?;

    // End of Central Directory Record (22 bytes).
    with alloc = alloc {
        out.try_extend_from_slice(&ZIP_EOCD_SIG.to_le_bytes())?;
        out.try_extend_from_slice(&0u16.to_le_bytes())?; // disk number
        out.try_extend_from_slice(&0u16.to_le_bytes())?; // start disk
        out.try_extend_from_slice(&entry_count.to_le_bytes())?;
        out.try_extend_from_slice(&entry_count.to_le_bytes())?;
        out.try_extend_from_slice(&cd_size.to_le_bytes())?;
        out.try_extend_from_slice(&cd_offset.to_le_bytes())?;
        out.try_extend_from_slice(&0u16.to_le_bytes())?; // comment len
    }

    check_cap(out.len(), max_bytes)?;
    Ok(LinearGuard::dismiss(out))
}

#[inline]
fn to_zip_u32(len: usize, max_bytes: u32) -> Result<u32, ThreeMfError> {
    let u = len.widen_to::<u64>();
    let cap = u64::from(max_bytes);
    if u > cap {
        return Err(ThreeMfError::TooLarge { bytes: u, most: cap });
    }
    crate::checked_int(len, ThreeMfError::TooLarge { bytes: u, most: cap })
}

#[inline]
fn check_cap(len: usize, max_bytes: u32) -> Result<(), ThreeMfError> {
    let u = len.widen_to::<u64>();
    let cap = u64::from(max_bytes);
    if u > cap {
        return Err(ThreeMfError::TooLarge { bytes: u, most: cap });
    }
    Ok(())
}

fn put_hex_byte(out: &mut Bytes<'_, '_>, b: u8) {
    for digit in [b >> 4, b & 0x0F] {
        out.byte(if digit < 10 { b'0' + digit } else { b'A' + (digit - 10) });
    }
}
