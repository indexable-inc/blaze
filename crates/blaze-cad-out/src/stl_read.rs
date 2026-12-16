//! Strict bounded Binary and ASCII STL reader.
//!
//! Reads either binary STL (80-byte header + `u32` triangle count + `N × 50`-byte facets) or
//! ASCII STL (`solid ... facet normal ... outer loop ... vertex ... endloop ... endfacet ...
//! endsolid`), scales coordinates from [`StlUnit`] back into metres, validates finiteness and
//! strict bounds, and returns [`LoadedStl`] with [`LoadedStl::as_soup`] ready for
//! [`blaze_cad_mesh::weld`] and [`blaze_cad_mesh::check`].

#![blaze::sans_io]

use blaze_cad_mesh::geom::{P3, narrow, plus_zeros};
use blaze_cad_mesh::ids::{MaterialRole, PartId};
use blaze_cad_mesh::{MeshLimits, Soup, Twins, WeldError, WeldOpts, Welded, weld};
use blaze_int::{Int, idx};
use blaze_own::{Alloc, AllocFailure, Vec};

use crate::Limits;
use crate::stl::{FACET_BYTES, HEADER_BYTES, StlUnit};

/// Container variant detected or selected when reading an STL byte buffer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StlFormat {
    Binary,
    Ascii,
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct StlReadOpts<'a> {
    /// Coordinate unit stored in the STL file (converted back into metres).
    pub unit: StlUnit,
    pub limits: Limits,
    /// Maximum facets accepted (default 2^24).
    pub max_triangles: u32 = 1 << 24,
    pub alloc: Alloc<'a>,
}

/// Decoded STL triangle soup in metres.
#[derive(Debug)]
pub struct LoadedStl<'a> {
    pub format: StlFormat,
    /// Triangle vertices converted into metres.
    pub corners: Vec<[P3; 3], Alloc<'a>>,
    /// Stored facet normals as read from the file.
    pub normals: Vec<P3, Alloc<'a>>,
    /// Per-triangle part id (all `PartId(0)`).
    pub parts: Vec<PartId, Alloc<'a>>,
    /// Per-triangle material role (all `MaterialRole(0)`).
    pub roles: Vec<MaterialRole, Alloc<'a>>,
}

impl LoadedStl<'_> {
    /// Borrow the triangles as a [`Soup`] for [`blaze_cad_mesh::weld`].
    #[inline]
    pub fn as_soup(&self) -> Soup<'_> {
        Soup { corners: &self.corners, parts: &self.parts, roles: &self.roles }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum StlReadError {
    TooLarge { bytes: u64, most: u64 },
    TooManyTriangles { triangles: u32, most: u32 },
    Truncated { want: usize, got: usize },
    LengthMismatch { declared: u32, actual_bytes: usize },
    Empty,
    NonFinite { triangle: u32, slot: u8 },
    InvalidUtf8,
    Syntax { line: u32, expected: &'static str },
    BadFloat { line: u32 },
    Weld(WeldError),
    Alloc(AllocFailure),
}

alloc_error!(StlReadError);

/// Auto-detect Binary vs ASCII STL and strictly parse `bytes` into [`LoadedStl`].
pub fn read_stl<'a>(bytes: &[u8], opts: StlReadOpts<'a>) -> Result<LoadedStl<'a>, StlReadError> {
    check_byte_limit(bytes, opts.limits)?;
    if looks_like_ascii_stl(bytes) {
        read_stl_ascii(bytes, opts)
    } else {
        read_stl_binary(bytes, opts)
    }
}

/// Parse `bytes` strictly as a standard binary STL file.
pub fn read_stl_binary<'a>(bytes: &[u8], opts: StlReadOpts<'a>) -> Result<LoadedStl<'a>, StlReadError> {
    check_byte_limit(bytes, opts.limits)?;
    let min_len = HEADER_BYTES + 4;
    if bytes.len() < min_len {
        return Err(StlReadError::Truncated { want: min_len, got: bytes.len() });
    }
    let count = u32::from_le_bytes([bytes[80], bytes[81], bytes[82], bytes[83]]);
    if count == 0 {
        return Err(StlReadError::Empty);
    }
    if count > opts.max_triangles {
        return Err(StlReadError::TooManyTriangles { triangles: count, most: opts.max_triangles });
    }
    let want_u64 = (min_len.widen_to::<u64>()) + u64::from(count) * (FACET_BYTES.widen_to::<u64>());
    if bytes.len().widen_to::<u64>() != want_u64 {
        return Err(StlReadError::LengthMismatch { declared: count, actual_bytes: bytes.len() });
    }

    let n = idx(count);
    let mut corners: Vec<[P3; 3], Alloc<'a>> = Vec::try_with_capacity_in(n, opts.alloc)?;
    let mut normals: Vec<P3, Alloc<'a>> = Vec::try_with_capacity_in(n, opts.alloc)?;
    let mut parts: Vec<PartId, Alloc<'a>> = Vec::try_with_capacity_in(n, opts.alloc)?;
    let mut roles: Vec<MaterialRole, Alloc<'a>> = Vec::try_with_capacity_in(n, opts.alloc)?;

    let to_m = 1.0 / opts.unit.scale();
    for t in 0..count {
        let base = min_len + idx(t) * FACET_BYTES;
        let mut floats = [0.0f32; 12];
        for k in 0..12 {
            let off = base + k * 4;
            let val = f32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
            if !val.is_finite() {
                let slot = u8::try_from(k).unwrap_or(11);
                return Err(StlReadError::NonFinite { triangle: t, slot });
            }
            floats[k] = val;
        }
        let normal = plus_zeros([floats[0], floats[1], floats[2]]);
        let mut tri = [[0.0f32; 3]; 3];
        for c in 0..3 {
            let idx0 = 3 + c * 3;
            let scaled = match opts.unit {
                StlUnit::Metres => plus_zeros([floats[idx0], floats[idx0 + 1], floats[idx0 + 2]]),
                StlUnit::Millimetres => {
                    let s = narrow([
                        f64::from(floats[idx0]) * to_m,
                        f64::from(floats[idx0 + 1]) * to_m,
                        f64::from(floats[idx0 + 2]) * to_m,
                    ]);
                    if !s.iter().all(|v| v.is_finite()) {
                        let slot = u8::try_from(idx0).unwrap_or(3);
                        return Err(StlReadError::NonFinite { triangle: t, slot });
                    }
                    plus_zeros(s)
                }
            };
            tri[c] = scaled;
        }
        normals.try_push(normal).map_err(|r| r.why)?;
        corners.try_push(tri).map_err(|r| r.why)?;
        parts.try_push(PartId(0)).map_err(|r| r.why)?;
        roles.try_push(MaterialRole(0)).map_err(|r| r.why)?;
    }

    Ok(LoadedStl { format: StlFormat::Binary, corners, normals, parts, roles })
}

/// Parse `bytes` strictly as an ASCII STL file.
pub fn read_stl_ascii<'a>(bytes: &[u8], opts: StlReadOpts<'a>) -> Result<LoadedStl<'a>, StlReadError> {
    check_byte_limit(bytes, opts.limits)?;
    let text = core::str::from_utf8(bytes).map_err(|_| StlReadError::InvalidUtf8)?;
    let to_m = 1.0 / opts.unit.scale();

    let mut corners: Vec<[P3; 3], Alloc<'a>> = Vec::new_in(opts.alloc);
    let mut normals: Vec<P3, Alloc<'a>> = Vec::new_in(opts.alloc);
    let mut parts: Vec<PartId, Alloc<'a>> = Vec::new_in(opts.alloc);
    let mut roles: Vec<MaterialRole, Alloc<'a>> = Vec::new_in(opts.alloc);

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        BeforeSolid,
        InSolid,
        InFacet,
        InLoop { got: u8 },
        AfterLoop,
        Done,
    }

    let mut state = State::BeforeSolid;
    let mut cur_normal = [0.0f32; 3];
    let mut cur_verts = [[0.0f32; 3]; 3];

    for (line_idx, raw_line) in text.lines().enumerate() {
        let line_no = u32::try_from(line_idx.saturating_add(1)).unwrap_or(u32::MAX);
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        let mut tokens = line.split_ascii_whitespace();
        let Some(kw) = tokens.next() else {
            continue;
        };
        match state {
            State::BeforeSolid => {
                if !kw.eq_ignore_ascii_case("solid") {
                    return Err(StlReadError::Syntax { line: line_no, expected: "solid" });
                }
                state = State::InSolid;
            }
            State::InSolid => {
                if kw.eq_ignore_ascii_case("endsolid") {
                    state = State::Done;
                } else if kw.eq_ignore_ascii_case("facet") {
                    let count = u32::try_from(corners.len()).unwrap_or(u32::MAX);
                    if count >= opts.max_triangles {
                        return Err(StlReadError::TooManyTriangles {
                            triangles: count.saturating_add(1),
                            most: opts.max_triangles,
                        });
                    }
                    let Some(norm_kw) = tokens.next() else {
                        return Err(StlReadError::Syntax { line: line_no, expected: "normal" });
                    };
                    if !norm_kw.eq_ignore_ascii_case("normal") {
                        return Err(StlReadError::Syntax { line: line_no, expected: "normal" });
                    }
                    let n = parse_vec3(&mut tokens, line_no)?;
                    if tokens.next().is_some() {
                        return Err(StlReadError::Syntax { line: line_no, expected: "end of facet normal" });
                    }
                    let nf = narrow(n);
                    if !nf.iter().all(|v| v.is_finite()) {
                        return Err(StlReadError::NonFinite { triangle: count, slot: 0 });
                    }
                    cur_normal = plus_zeros(nf);
                    state = State::InFacet;
                } else {
                    return Err(StlReadError::Syntax { line: line_no, expected: "facet or endsolid" });
                }
            }
            State::InFacet => {
                if !kw.eq_ignore_ascii_case("outer") {
                    return Err(StlReadError::Syntax { line: line_no, expected: "outer loop" });
                }
                let Some(loop_kw) = tokens.next() else {
                    return Err(StlReadError::Syntax { line: line_no, expected: "loop" });
                };
                if !loop_kw.eq_ignore_ascii_case("loop") || tokens.next().is_some() {
                    return Err(StlReadError::Syntax { line: line_no, expected: "outer loop" });
                }
                state = State::InLoop { got: 0 };
            }
            State::InLoop { got } => {
                if got < 3 {
                    if !kw.eq_ignore_ascii_case("vertex") {
                        return Err(StlReadError::Syntax { line: line_no, expected: "vertex" });
                    }
                    let v = parse_vec3(&mut tokens, line_no)?;
                    if tokens.next().is_some() {
                        return Err(StlReadError::Syntax { line: line_no, expected: "end of vertex" });
                    }
                    let vf = narrow([v[0] * to_m, v[1] * to_m, v[2] * to_m]);
                    if !vf.iter().all(|x| x.is_finite()) {
                        let tri_i = u32::try_from(corners.len()).unwrap_or(u32::MAX);
                        return Err(StlReadError::NonFinite { triangle: tri_i, slot: 3 + got * 3 });
                    }
                    cur_verts[idx(u32::from(got))] = plus_zeros(vf);
                    state = State::InLoop { got: got + 1 };
                } else {
                    if !kw.eq_ignore_ascii_case("endloop") || tokens.next().is_some() {
                        return Err(StlReadError::Syntax { line: line_no, expected: "endloop" });
                    }
                    state = State::AfterLoop;
                }
            }
            State::AfterLoop => {
                if !kw.eq_ignore_ascii_case("endfacet") || tokens.next().is_some() {
                    return Err(StlReadError::Syntax { line: line_no, expected: "endfacet" });
                }
                normals.try_push(cur_normal).map_err(|r| r.why)?;
                corners.try_push(cur_verts).map_err(|r| r.why)?;
                parts.try_push(PartId(0)).map_err(|r| r.why)?;
                roles.try_push(MaterialRole(0)).map_err(|r| r.why)?;
                state = State::InSolid;
            }
            State::Done => {
                return Err(StlReadError::Syntax { line: line_no, expected: "end of file after endsolid" });
            }
        }
    }

    if state != State::Done {
        return Err(StlReadError::Syntax { line: 0, expected: "endsolid" });
    }
    if corners.is_empty() {
        return Err(StlReadError::Empty);
    }
    Ok(LoadedStl { format: StlFormat::Ascii, corners, normals, parts, roles })
}

/// Auto-detect and parse an STL file, immediately welding its triangle soup into an indexed
/// [`Welded`] mesh.
pub fn read_stl_welded<'a>(
    bytes: &[u8],
    opts: StlReadOpts<'a>,
    scratch: Alloc<'_>,
) -> Result<Welded<'a>, StlReadError> {
    let loaded = read_stl(
        bytes,
        StlReadOpts { unit: opts.unit, limits: opts.limits, max_triangles: opts.max_triangles, alloc: scratch },
    )?;
    let mut mlimits = MeshLimits::SHIPPED;
    mlimits.most_triangles = opts.max_triangles;
    weld(
        loaded.as_soup(),
        WeldOpts { twins: Twins::Keep, limits: mlimits, alloc: opts.alloc, scratch },
    )
    .map_err(StlReadError::Weld)
}

fn check_byte_limit(bytes: &[u8], limits: Limits) -> Result<(), StlReadError> {
    let len_u64 = bytes.len().widen_to::<u64>();
    if len_u64 > limits.most_stl_bytes {
        return Err(StlReadError::TooLarge { bytes: len_u64, most: limits.most_stl_bytes });
    }
    Ok(())
}

/// Distinguish ASCII STL from binary STL safely, even when a binary header starts with `"solid"`.
fn looks_like_ascii_stl(bytes: &[u8]) -> bool {
    let min_bin = HEADER_BYTES + 4;
    let matches_binary_len = if bytes.len() >= min_bin {
        let count = u32::from_le_bytes([bytes[80], bytes[81], bytes[82], bytes[83]]);
        let want = min_bin.widen_to::<u64>() + u64::from(count) * FACET_BYTES.widen_to::<u64>();
        bytes.len().widen_to::<u64>() == want
    } else {
        false
    };

    // A binary header may contain every ASCII keyword, and zero-valued
    // floats are valid UTF-8. A NUL cannot appear in an ASCII STL.
    if matches_binary_len && bytes.contains(&0) {
        return false;
    }
    let Ok(text) = core::str::from_utf8(bytes) else {
        return false;
    };
    let trimmed = text.trim_start();
    let starts_solid = trimmed
        .split_ascii_whitespace()
        .next()
        .is_some_and(|w| w.eq_ignore_ascii_case("solid"));
    if !starts_solid {
        return false;
    }
    if !matches_binary_len {
        return true;
    }
    // Both lengths match AND it starts with "solid": confirm ASCII keywords appear.
    let mut has_facet = false;
    let mut has_endsolid = false;
    for line in trimmed.lines() {
        let first = line.trim_start().split_ascii_whitespace().next().unwrap_or("");
        if first.eq_ignore_ascii_case("facet") {
            has_facet = true;
        } else if first.eq_ignore_ascii_case("endsolid") {
            has_endsolid = true;
        }
    }
    has_facet && has_endsolid
}

fn parse_vec3<'a>(tokens: &mut impl Iterator<Item = &'a str>, line: u32) -> Result<[f64; 3], StlReadError> {
    let mut out = [0.0f64; 3];
    for slot in &mut out {
        let Some(tok) = tokens.next() else {
            return Err(StlReadError::Syntax { line, expected: "3 floats" });
        };
        if tok.is_empty()
            || !tok
                .bytes()
                .all(|b| b.is_ascii_digit() || matches!(b, b'+' | b'-' | b'.' | b'e' | b'E'))
        {
            return Err(StlReadError::BadFloat { line });
        }
        let v = tok.parse::<f64>().map_err(|_| StlReadError::BadFloat { line })?;
        if !v.is_finite() {
            return Err(StlReadError::BadFloat { line });
        }
        *slot = v;
    }
    Ok(out)
}
