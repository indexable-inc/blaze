//! den's voxel text format (`.voxels`) and the mesh made from it.
//!
//! A character is a few rigid parts, each a set of unit cells in its own space, hung on a parent at a pivot. The file
//! says it in lines a review can read, built from shapes rather than cell by cell:
//!
//! ```text
//! voxels 1
//! ink body #8ea2ff                         // a named colour; the scene's `MascotInk` of that name replaces it
//! part body parent root at 0 1 0           // pivot in the parent's cells; `root` is the point between the feet
//!   rest 0 0 4                             // rest rotation, degrees, X then Y then Z
//!   fill ellipsoid 0 4.5 0  4.6 4.9 3.8 body
//!   paint box -2 2 2  1 4 3 belly          // recolours cells already there
//!   cut box -3 6 1  -2 7 2                 // takes cells out
//!   cell 0 9 0 tip
//! ```
//!
//! Cell (x, y, z) of a part spans x..x+1 (and so on) from its pivot; a shape takes the cells whose centres it holds, a
//! box its cells inclusive. x is right, y up, z toward the viewer. `//` starts a comment.
//!
//! The mesh is every face of a cell that has no neighbour in its own part, with each corner's ambient occlusion from the
//! three cells in front of it (Lysenko's voxel AO, fed1eb428d:docs/research/mascot.md): two triangles per face, split along the
//! brighter diagonal so the shade stays in the corners. Faces are not merged (greedy meshing would merge faces whose
//! corners shade differently, and a character is a couple of thousand triangles anyway).
use blaze_own::FixedVec;
use blaze_text::{Put, Show, Writes};
// Not yet on blaze-own: `Model` is held in a process static (`Character::kip`) with no allocator to name; it moves with
// that static (the harness-bstd report).
use std::collections::BTreeMap;

/// The most inks and parts a character has: what the shader's tables hold.
pub const MAX_INKS: usize = 16;
pub const MAX_PARTS: usize = 24;

/// One rigid part: its cells, its pivot in its parent and its rest rotation.
#[derive(Clone, PartialEq)]
pub struct Part {
    pub name: String,
    /// None: hung on the root (the ground point between the feet).
    pub parent: Option<usize>,
    /// The pivot, in the parent's cells.
    pub at: [f32; 3],
    /// Rest rotation, radians, about X then Y then Z.
    pub rest: [f32; 3],
    /// Filled cells and their ink.
    pub cells: BTreeMap<[i32; 3], u8>,
}

#[derive(Clone, PartialEq)]
pub struct Model {
    /// Each ink's name and its colour as the file gives it (sRGB, 0 to 1).
    pub inks: Vec<(String, [f32; 3])>,
    /// Parents come before their children.
    pub parts: Vec<Part>,
}

/// One corner of a face: `pos` the corner in its part's space and the part (`w`), `info` its normal (0 +x, 1 -x, 2 +y,
/// 3 -y, 4 +z, 5 -z), its ink, its occlusion (0 darkest to 3 open) and which corner of the face it is (0 to 3).
/// Byte for byte `MascotVertex` in harness-native-shaders' `mascot`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Vertex {
    pub pos: [f32; 4],
    pub info: [u32; 4],
}

blaze_own::impl_pod!(Vertex {
    pos: [f32; 4],
    info: [u32; 4],
});

/// Each face direction: its normal, then the two axes across it (u x v = n, both positive).
const FACES: [([i32; 3], [i32; 3], [i32; 3]); 6] = [
    ([1, 0, 0], [0, 1, 0], [0, 0, 1]),
    ([-1, 0, 0], [0, 0, 1], [0, 1, 0]),
    ([0, 1, 0], [0, 0, 1], [1, 0, 0]),
    ([0, -1, 0], [1, 0, 0], [0, 0, 1]),
    ([0, 0, 1], [1, 0, 0], [0, 1, 0]),
    ([0, 0, -1], [0, 1, 0], [1, 0, 0]),
];

fn add([x, y, z]: [i32; 3], [dx, dy, dz]: [i32; 3]) -> Option<[i32; 3]> {
    Some([x.checked_add(dx)?, y.checked_add(dy)?, z.checked_add(dz)?])
}

fn neg(a: [i32; 3]) -> [i32; 3] {
    a.map(i32::saturating_neg)
}

/// The high signed half and low unsigned half are both exactly representable.
/// Their sum rounds once, including at the ends of the coordinate domain.
pub(super) fn coordinate(value: i32) -> f32 {
    let [a, b, c, d] = value.to_le_bytes();
    f32::from(i16::from_le_bytes([c, d])) * 65_536.0 + f32::from(u16::from_le_bytes([a, b]))
}

fn bound(value: f32) -> i32 {
    i32::from_le_bytes(super::whole_bytes(value, f64::from(i32::MIN), f64::from(i32::MAX)))
}

/// A shape of the file, in a part's cells.
enum Shape {
    Ellipsoid([f32; 3], [f32; 3]),
    Box([i32; 3], [i32; 3]),
}

// Bound both decoding work and mesh size. Even if every cell is isolated,
// 65,536 cells × 6 faces × 6 vertices × 32 bytes is 72 MiB of vertex data.
const MAX_CELL_VISITS: i64 = 65_536;

impl Shape {
    /// Charge the full bounding box before iterating, including cuts, paints and rejected corners.
    fn cells(self, remaining: &mut i64) -> Option<impl Iterator<Item = [i32; 3]>> {
        let axes = match self {
            Shape::Ellipsoid([x, y, z], [rx, ry, rz]) => [(x, rx), (y, ry), (z, rz)]
                .map(|(c, r)| bound((c - r - 1.0).floor())..=bound((c + r + 1.0).ceil())),
            Shape::Box([x, y, z], [u, v, w]) => [(x, u), (y, v), (z, w)].map(|(a, b)| a.min(b)..=a.max(b)),
        };
        let mut visits = 1i64;
        for axis in &axes {
            let span = i64::from(*axis.end()) - i64::from(*axis.start()) + 1;
            // Charge at least one per axis even for an empty inner range.
            visits = visits.checked_mul(span.max(1))?;
            if visits > *remaining {
                return None;
            }
        }
        *remaining -= visits;
        let [xs, ys, zs] = axes;
        let candidates = xs.flat_map(move |x| {
            let zs = zs.clone();
            ys.clone().flat_map(move |y| zs.clone().map(move |z| [x, y, z]))
        });
        Some(candidates.filter(move |p| match self {
            Shape::Box(..) => true,
            Shape::Ellipsoid(c, r) => p.iter().zip(c).zip(r)
                .map(|((&value, center), radius)| ((coordinate(value) + 0.5 - center) / radius.max(1e-3)).powi(2))
                .sum::<f32>() <= 1.0 + 1e-4,
        }))
    }
}

/// What [`Model::parse`] refused, and on which line (1-based; 0 for the file as a whole). The words it names are
/// borrowed from the text.
#[derive(Clone, Copy, PartialEq)]
pub struct VoxelsError<'a> {
    pub line: usize,
    pub what: VoxelsWhat<'a>,
}

/// The ways a `.voxels` file is wrong.
#[derive(Clone, Copy, PartialEq)]
pub enum VoxelsWhat<'a> {
    /// The first line is not `voxels 1`.
    NoHeader,
    /// `op` ran out of numbers.
    NeedsNumbers { op: &'a str },
    NotANumber { word: &'a str },
    NotWholeCells { word: &'a str, cause: core::num::IntErrorKind },
    NoSuchInk { name: &'a str },
    /// `ink` without a name and a colour.
    InkLine,
    NotAColour { word: &'a str },
    TwoInks { name: &'a str },
    TooManyInks,
    PartNeedsName,
    TwoParts { name: &'a str },
    TooManyParts,
    ParentNeedsPart,
    NotAPartAbove { name: &'a str },
    /// A word a `part` line does not take.
    PartLine { word: &'a str },
    /// `rest` before any part.
    RestOutsidePart,
    /// `op` with a shape other than `ellipsoid` or `box`.
    ShapeWord { op: &'a str },
    NeedsInk { op: &'a str },
    OutsidePart { op: &'a str },
    NotALine { word: &'a str },
    /// The first word past the most a line has.
    TooManyWords { word: &'a str },
    TooManyCellVisits,
    NoCells,
}

impl Show for VoxelsError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        if self.line > 0 {
            out.str("line ").int(self.line).str(": ");
        }
        match self.what {
            VoxelsWhat::NoHeader => out.str("a voxels file starts with `voxels 1`"),
            VoxelsWhat::NeedsNumbers { op } => out.byte(b'`').str(op).str("` needs more numbers"),
            VoxelsWhat::NotANumber { word } => out.byte(b'`').str(word).str("` is not a number"),
            VoxelsWhat::NotWholeCells { word, cause } => {
                use core::num::IntErrorKind;
                let reason = if matches!(cause, IntErrorKind::PosOverflow | IntErrorKind::NegOverflow) {
                    "` is outside the i32 cell range"
                } else {
                    "` is not a whole number of cells"
                };
                out.byte(b'`').str(word).str(reason)
            }
            VoxelsWhat::NoSuchInk { name } => out.str("no ink is called `").str(name).byte(b'`'),
            VoxelsWhat::InkLine => out.str("`ink` is a name and a #rrggbb colour"),
            VoxelsWhat::NotAColour { word } => out.byte(b'`').str(word).str("` is not a #rrggbb colour"),
            VoxelsWhat::TwoInks { name } => out.str("two inks are called `").str(name).byte(b'`'),
            VoxelsWhat::TooManyInks => out.str("a character has at most ").int(MAX_INKS).str(" inks"),
            VoxelsWhat::PartNeedsName => out.str("`part` needs a name"),
            VoxelsWhat::TwoParts { name } => out.str("two parts are called `").str(name).byte(b'`'),
            VoxelsWhat::TooManyParts => out.str("a character has at most ").int(MAX_PARTS).str(" parts"),
            VoxelsWhat::ParentNeedsPart => out.str("`parent` needs a part"),
            VoxelsWhat::NotAPartAbove { name } => out.byte(b'`').str(name).str("` is not a part above this one"),
            VoxelsWhat::PartLine { word } => out.byte(b'`').str(word).str("`: a part line is `part <name> parent <part> at <x> <y> <z>`"),
            VoxelsWhat::RestOutsidePart => out.str("`rest` belongs to a part"),
            VoxelsWhat::ShapeWord { op } => out.byte(b'`').str(op).str("` takes `ellipsoid` or `box`"),
            VoxelsWhat::NeedsInk { op } => out.byte(b'`').str(op).str("` needs an ink"),
            VoxelsWhat::OutsidePart { op } => out.byte(b'`').str(op).str("` belongs to a part"),
            VoxelsWhat::NotALine { word } => out.byte(b'`').str(word).str("` is not a line of a voxels file (ink, part, rest, fill, paint, cut, cell)"),
            VoxelsWhat::TooManyWords { word } => out.byte(b'`').str(word).str("`: a line has at most ").int(MAX_WORDS).str(" words"),
            VoxelsWhat::TooManyCellVisits => out.str("the character exceeds ").int(MAX_CELL_VISITS).str(" candidate cells across all shapes"),
            VoxelsWhat::NoCells => out.str("the character has no cells"),
        };
    }
}

/// The most words a `.voxels` line has (`fill ellipsoid` with six numbers and an ink is nine; a `part` line seven).
const MAX_WORDS: usize = 16;

impl Model {
    /// Read a `.voxels` file. The error names the line and what is wrong with it.
    pub fn parse<'a>(text: &'a str) -> Result<Self, VoxelsError<'a>> {
        let mut inks: Vec<(String, [f32; 3])> = Vec::new();
        let mut parts: Vec<Part> = Vec::new();
        let mut header = false;
        let mut remaining = MAX_CELL_VISITS;
        for (n, raw) in text.lines().enumerate() {
            let line = raw.split("//").next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            let at = |what: VoxelsWhat<'a>| VoxelsError { line: n + 1, what };
            // The words a line's grammar reads; a word past MAX_WORDS is one no line takes, so it is refused by name.
            let mut words: FixedVec<&'a str, MAX_WORDS> = FixedVec::new();
            for w in line.split_whitespace() {
                if let Err(full) = words.push(w) {
                    return Err(at(VoxelsWhat::TooManyWords { word: full.value }));
                }
            }
            let Some(&op) = words.first() else { continue };
            let num = |i: usize| -> Result<f32, VoxelsError<'a>> {
                let &w = words.get(i).ok_or_else(|| at(VoxelsWhat::NeedsNumbers { op }))?;
                match w.parse::<f32>() {
                    Ok(v) if v.is_finite() => Ok(v),
                    Ok(_) | Err(_) => Err(at(VoxelsWhat::NotANumber { word: w })),
                }
            };
            let int = |i: usize| -> Result<i32, VoxelsError<'a>> {
                let &w = words.get(i).ok_or_else(|| at(VoxelsWhat::NeedsNumbers { op }))?;
                w.parse::<i32>().map_err(|e| at(VoxelsWhat::NotWholeCells { word: w, cause: *e.kind() }))
            };
            if !header {
                if words.as_slice() != ["voxels", "1"] {
                    return Err(at(VoxelsWhat::NoHeader));
                }
                header = true;
                continue;
            }
            let ink_of = |name: &str, inks: &[(String, [f32; 3])]| (0u8..).zip(inks).find_map(|(i, (ink, _))| (ink == name).then_some(i));
            match op {
                "ink" => {
                    let (Some(&name), Some(&hex)) = (words.get(1), words.get(2)) else { return Err(at(VoxelsWhat::InkLine)) };
                    let rgb = hex_colour(hex).ok_or_else(|| at(VoxelsWhat::NotAColour { word: hex }))?;
                    if inks.iter().any(|(i, _)| i == name) {
                        return Err(at(VoxelsWhat::TwoInks { name }));
                    }
                    if inks.len() == MAX_INKS {
                        return Err(at(VoxelsWhat::TooManyInks));
                    }
                    inks.push((name.to_owned(), rgb));
                }
                "part" => {
                    let &name = words.get(1).ok_or_else(|| at(VoxelsWhat::PartNeedsName))?;
                    if parts.iter().any(|p| p.name == name) || name == "root" {
                        return Err(at(VoxelsWhat::TwoParts { name }));
                    }
                    if parts.len() == MAX_PARTS {
                        return Err(at(VoxelsWhat::TooManyParts));
                    }
                    let (mut parent, mut pivot, mut i) = (None, [0.0; 3], 2);
                    while let Some(&word) = words.get(i) {
                        match word {
                            "parent" => {
                                let &p = words.get(i + 1).ok_or_else(|| at(VoxelsWhat::ParentNeedsPart))?;
                                parent = if p == "root" { None } else { Some(parts.iter().position(|q| q.name == p).ok_or_else(|| at(VoxelsWhat::NotAPartAbove { name: p }))?) };
                                i += 2;
                            }
                            "at" => {
                                pivot = [num(i + 1)?, num(i + 2)?, num(i + 3)?];
                                i += 4;
                            }
                            word => return Err(at(VoxelsWhat::PartLine { word })),
                        }
                    }
                    parts.push(Part { name: name.to_owned(), parent, at: pivot, rest: [0.0; 3], cells: BTreeMap::new() });
                }
                "rest" => {
                    let p = parts.last_mut().ok_or_else(|| at(VoxelsWhat::RestOutsidePart))?;
                    p.rest = [num(1)?.to_radians(), num(2)?.to_radians(), num(3)?.to_radians()];
                }
                op @ ("fill" | "paint" | "cut" | "cell") => {
                    let (shape, ink_word) = if op == "cell" {
                        let c = [int(1)?, int(2)?, int(3)?];
                        (Shape::Box(c, c), words.get(4).copied())
                    } else {
                        match words.get(1).copied() {
                            Some("ellipsoid") => (Shape::Ellipsoid([num(2)?, num(3)?, num(4)?], [num(5)?, num(6)?, num(7)?]), words.get(8).copied()),
                            Some("box") => (Shape::Box([int(2)?, int(3)?, int(4)?], [int(5)?, int(6)?, int(7)?]), words.get(8).copied()),
                            Some(_) | None => return Err(at(VoxelsWhat::ShapeWord { op })),
                        }
                    };
                    let ink = match (op, ink_word) {
                        ("cut", _) => None,
                        (_, Some(name)) => Some(ink_of(name, &inks).ok_or_else(|| at(VoxelsWhat::NoSuchInk { name }))?),
                        (_, None) => return Err(at(VoxelsWhat::NeedsInk { op })),
                    };
                    let part = parts.last_mut().ok_or_else(|| at(VoxelsWhat::OutsidePart { op }))?;
                    let cells = shape.cells(&mut remaining).ok_or_else(|| at(VoxelsWhat::TooManyCellVisits))?;
                    for c in cells {
                        match (op, ink) {
                            ("cut", _) => {
                                part.cells.remove(&c);
                            }
                            ("paint", Some(i)) => {
                                if let Some(v) = part.cells.get_mut(&c) {
                                    *v = i;
                                }
                            }
                            (_, Some(i)) => {
                                part.cells.insert(c, i);
                            }
                            (_, None) => {}
                        }
                    }
                }
                word => return Err(at(VoxelsWhat::NotALine { word })),
            }
        }
        if !header {
            return Err(VoxelsError { line: 0, what: VoxelsWhat::NoHeader });
        }
        if parts.iter().all(|p| p.cells.is_empty()) {
            return Err(VoxelsError { line: 0, what: VoxelsWhat::NoCells });
        }
        Ok(Self { inks, parts })
    }

    /// How many cells it has.
    #[must_use]
    pub fn cell_count(&self) -> usize {
        self.parts.iter().map(|p| p.cells.len()).sum()
    }

    /// Every visible face of every part, as two triangles each (six corners, a triangle list).
    #[must_use]
    pub fn mesh(&self) -> Vec<Vertex> {
        let mut out = Vec::new();
        for (pi, part) in (0u8..).zip(self.parts.iter().take(MAX_PARTS)) {
            // A neighbour outside the coordinate domain is empty. Never wrap onto the opposite face.
            let filled = |cell: Option<[i32; 3]>| cell.is_some_and(|c| part.cells.contains_key(&c));
            for (&c, &ink) in &part.cells {
                for (dir, &(n, u, v)) in (0u32..).zip(&FACES) {
                    let front = add(c, n);
                    if filled(front) {
                        continue;
                    }
                    let corner = |a: i32, b: i32, which: u32| -> Vertex {
                        let su = if a == 1 { u } else { neg(u) };
                        let sv = if b == 1 { v } else { neg(v) };
                        let side = front.and_then(|f| add(f, su));
                        let (s1, s2, k) = (filled(side), filled(front.and_then(|f| add(f, sv))), filled(side.and_then(|s| add(s, sv))));
                        let ao = if s1 && s2 { 0 } else { 3 - u32::from(s1) - u32::from(s2) - u32::from(k) };
                        let [x, y, z] = c;
                        let [nx, ny, nz] = n;
                        let [ux, uy, uz] = u;
                        let [vx, vy, vz] = v;
                        // At i32::MAX the next unit rounds to the same f32.
                        let p = |cell: i32, normal: i32, du: i32, dv: i32| coordinate(cell.saturating_add(normal.max(0) + du * a + dv * b));
                        let pos = [p(x, nx, ux, vx), p(y, ny, uy, vy), p(z, nz, uz, vz), f32::from(pi)];
                        Vertex { pos, info: [dir, u32::from(ink), ao, which] }
                    };
                    let [a, b, c0, d] = [corner(0, 0, 0), corner(1, 0, 1), corner(1, 1, 2), corner(0, 1, 3)];
                    let ao = |Vertex { info: [_, _, shade, _], .. }| shade;
                    // Split along the brighter diagonal, so a dark corner stays a corner.
                    out.extend(if ao(a) + ao(c0) >= ao(b) + ao(d) { [a, b, c0, a, c0, d] } else { [b, c0, d, b, d, a] });
                }
            }
        }
        out
    }
}

/// `#rrggbb` as sRGB 0 to 1.
pub fn hex_colour(s: &str) -> Option<[f32; 3]> {
    match bstd::hex::decode_array::<3>(s.strip_prefix('#')?.as_bytes()) {
        Ok(rgb) => Some(rgb.map(|b| f32::from(b) / 255.0)),
        Err(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{Model, VoxelsError, VoxelsWhat};

    #[test]
    fn hex_colour_requires_six_digits_after_the_hash() {
        assert_eq!(super::hex_colour("#00aAFf"), Some([0.0, 170.0 / 255.0, 1.0]));
        for bad in ["00aAFf", "#0af", "#00aaffff", "#+100ff", "#00éff", "#00000g"] {
            assert_eq!(super::hex_colour(bad), None, "{bad}");
        }
    }

    fn assert_said(e: VoxelsError<'_>, expected: &str) {
        let mut out = blaze_own::FixedString::<128>::new();
        blaze_text::Writes::show(&mut out, &e);
        assert!(!out.is_refused());
        assert_eq!(out.as_str(), expected);
    }

    /// The refusal names the line and the word, with the text the String form had.
    #[test]
    fn a_refusal_names_its_line_and_word() -> Result<(), &'static str> {
        let e = Model::parse("voxels 1\nink body #8ea2ff\npart body parent root at 0 1 0\n  fill ellipsoid 0 4.5 0  4.6 4.9 3.8 belly\n")
            .err().ok_or("an unknown ink parsed")?;
        assert!(e == VoxelsError { line: 4, what: VoxelsWhat::NoSuchInk { name: "belly" } });
        assert_said(e, "line 4: no ink is called `belly`");
        let e = Model::parse("voxels 2\n").err().ok_or("a second version parsed")?;
        assert_said(e, "line 1: a voxels file starts with `voxels 1`");
        let e = Model::parse("// nothing\n").err().ok_or("an empty file parsed")?;
        assert!(e == VoxelsError { line: 0, what: VoxelsWhat::NoHeader });
        let e = Model::parse("voxels 1\npart body at x 0 0\n").err().ok_or("a word for a number parsed")?;
        assert_said(e, "line 2: `x` is not a number");
        Ok(())
    }

    #[test]
    fn cell_errors_preserve_the_integer_parse_failure() -> Result<(), &'static str> {
        use core::num::IntErrorKind;
        for (text, word, cause) in [
            ("voxels 1\ncell 0.5 0 0 body", "0.5", IntErrorKind::InvalidDigit),
            ("voxels 1\ncell 2147483648 0 0 body", "2147483648", IntErrorKind::PosOverflow),
            ("voxels 1\ncell -2147483649 0 0 body", "-2147483649", IntErrorKind::NegOverflow),
        ] {
            let e = Model::parse(text).err().ok_or("invalid cell coordinate parsed")?;
            assert!(e == VoxelsError { line: 2, what: VoxelsWhat::NotWholeCells { word, cause } });
        }
        Ok(())
    }

    #[test]
    fn cell_coordinates_and_pixel_sizes_saturate_at_their_own_limits() {
        for v in [-65_537, -1, 0, 65_535, 16_777_216, i32::MIN, i32::MAX] {
            assert_eq!(super::bound(super::coordinate(v)), v);
        }
        assert_eq!(super::bound(f32::NEG_INFINITY), i32::MIN);
        assert_eq!(super::bound(f32::INFINITY), i32::MAX);
        let pixels = |v| u32::from_le_bytes(crate::whole_bytes(v, 1.0, f64::from(u32::MAX)));
        assert_eq!(pixels(f32::NAN), 1);
        assert_eq!(pixels(2_147_483_648.0), 1 << 31);
        assert_eq!(pixels(f32::INFINITY), u32::MAX);
    }

    #[test]
    fn kip_parses() {
        assert!(Model::parse(crate::KIP).is_ok_and(|m| m.cell_count() > 0));
    }
}
