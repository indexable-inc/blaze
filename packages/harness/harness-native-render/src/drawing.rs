//! Multi-colour vector drawings: an SVG read once into layers, each a shape (vector.rs's segments) with its own fill and
//! stroke, drawn in its own colours by the path pass (a `PathInst` a fill, `LineInst`s a stroke) in document order, so a
//! drawing is as crisp at every zoom as a `Vector` and keeps the colours it was drawn in. The vendored set is the file
//! icons (icons/files: IntelliJ's New UI icons, see its NOTICE), named by file stem; a `ui.Art` node names one by its
//! `Drawing {name}`, and a file chip's icon is one (paint.rs). A dark appearance takes `<name>_dark` where there is one.
//! Which file kind is drawn with which is harness-native-ui-inline's files.rs.
//!
//! The reader takes the SVG these icons are written in and refuses the rest, naming it: `<svg viewBox>` with a `fill`
//! its shapes inherit; `<path d>`, `<rect x y width height rx ry>`, `<circle cx cy r>`, `<ellipse cx cy rx ry>`, `<line
//! x1 y1 x2 y2>`, `<polyline points>`, `<polygon points>`; paint `fill`, `stroke` (`#rgb`, `#rrggbb`, `none`, `white`,
//! `black`), `stroke-width`, `fill-rule`, `opacity`, `fill-opacity`, `stroke-opacity`. Every stroke the path pass draws is
//! round at its ends and bends, so `stroke-linecap`, `stroke-linejoin` and `stroke-miterlimit` are read past (at these
//! icons' one-unit strokes a mitred corner and a round one differ by a fraction of a pixel); `clip-rule` matters only to
//! a clip. Groups, transforms, clips, masks, gradients and text are refused: none of the set uses them, and a file that
//! did would draw wrong, not merely plainer.
//!
//! A sans-IO core: [`Drawings::new`] reads the set into its owner's allocator (the painter's); [`Art::emit`] flattens
//! into a scratch allocator for the frame.
use blaze_own::Alloc;
pub use harness_native_kip::model::hex_colour;

use crate::draw::Draw;
use crate::numeric::to_f32;
use crate::pack::{LineInst, PathInst};
use crate::vector::{Scratch, Seg};

/// The most points one drawing flattens to (an icon takes a few hundred); past it the paint fails, named.
const MAX_POINTS: usize = 20_000;

/// A cubic's control distance for a quarter circle of radius 1.
const KAPPA: f64 = 0.552_284_749_830_793_4;

/// The most attributes one tag may carry (the set's busiest has nine).
const MAX_ATTRS: usize = 32;

/// One shape of a drawing and its paint: `fill` with its rule (`even_odd`), then `stroke` (its ink, and its width in
/// user units) over it. Inks are straight sRGB with their opacity folded in.
#[derive(Clone, PartialEq)]
pub struct Layer<'a> {
    pub segs: Scratch<'a, Seg>,
    pub fill: Option<[f32; 4]>,
    pub even_odd: bool,
    pub stroke: Option<([f32; 4], f64)>,
}

/// A drawing: its view box (x, y, w, h, user units) and its layers, back to front.
#[derive(Clone, PartialEq)]
pub struct Art<'a> {
    pub view: [f64; 4],
    pub layers: Scratch<'a, Layer<'a>>,
}

/// The vendored drawings by name (the file's stem): `<name>_dark` is a name's dark-appearance variant, where it has one.
const SOURCES: &[(&str, &str)] = &[
    ("archive", include_str!("../icons/files/archive.svg")),
    ("archive_dark", include_str!("../icons/files/archive_dark.svg")),
    ("binaryData", include_str!("../icons/files/binaryData.svg")),
    ("binaryData_dark", include_str!("../icons/files/binaryData_dark.svg")),
    ("c", include_str!("../icons/files/c.svg")),
    ("c_dark", include_str!("../icons/files/c_dark.svg")),
    ("config", include_str!("../icons/files/config.svg")),
    ("config_dark", include_str!("../icons/files/config_dark.svg")),
    ("cpp", include_str!("../icons/files/cpp.svg")),
    ("cpp_dark", include_str!("../icons/files/cpp_dark.svg")),
    ("css", include_str!("../icons/files/css.svg")),
    ("css_dark", include_str!("../icons/files/css_dark.svg")),
    ("csv", include_str!("../icons/files/csv.svg")),
    ("csv_dark", include_str!("../icons/files/csv_dark.svg")),
    ("docker", include_str!("../icons/files/docker.svg")),
    ("docker_dark", include_str!("../icons/files/docker_dark.svg")),
    ("editorConfig", include_str!("../icons/files/editorConfig.svg")),
    ("editorConfig_dark", include_str!("../icons/files/editorConfig_dark.svg")),
    ("folder", include_str!("../icons/files/folder.svg")),
    ("folder_dark", include_str!("../icons/files/folder_dark.svg")),
    ("folderGithub", include_str!("../icons/files/folderGithub.svg")),
    ("folderGithub_dark", include_str!("../icons/files/folderGithub_dark.svg")),
    ("folderOpen", include_str!("../icons/files/folderOpen.svg")),
    ("folderOpen_dark", include_str!("../icons/files/folderOpen_dark.svg")),
    ("font", include_str!("../icons/files/font.svg")),
    ("font_dark", include_str!("../icons/files/font_dark.svg")),
    ("gitignore", include_str!("../icons/files/gitignore.svg")),
    ("go", include_str!("../icons/files/go.svg")),
    ("go_dark", include_str!("../icons/files/go_dark.svg")),
    ("graphql", include_str!("../icons/files/graphql.svg")),
    ("graphql_dark", include_str!("../icons/files/graphql_dark.svg")),
    ("h", include_str!("../icons/files/h.svg")),
    ("h_dark", include_str!("../icons/files/h_dark.svg")),
    ("html", include_str!("../icons/files/html.svg")),
    ("html_dark", include_str!("../icons/files/html_dark.svg")),
    ("image", include_str!("../icons/files/image.svg")),
    ("image_dark", include_str!("../icons/files/image_dark.svg")),
    ("java", include_str!("../icons/files/java.svg")),
    ("java_dark", include_str!("../icons/files/java_dark.svg")),
    ("javaScript", include_str!("../icons/files/javaScript.svg")),
    ("javaScript_dark", include_str!("../icons/files/javaScript_dark.svg")),
    ("json", include_str!("../icons/files/json.svg")),
    ("json_dark", include_str!("../icons/files/json_dark.svg")),
    ("kotlin", include_str!("../icons/files/kotlin.svg")),
    ("kotlin_dark", include_str!("../icons/files/kotlin_dark.svg")),
    ("lockFile", include_str!("../icons/files/lockFile.svg")),
    ("lockFile_dark", include_str!("../icons/files/lockFile_dark.svg")),
    ("markdown", include_str!("../icons/files/markdown.svg")),
    ("markdown_dark", include_str!("../icons/files/markdown_dark.svg")),
    ("nix", include_str!("../icons/files/nix.svg")),
    ("nix_dark", include_str!("../icons/files/nix_dark.svg")),
    ("python", include_str!("../icons/files/python.svg")),
    ("python_dark", include_str!("../icons/files/python_dark.svg")),
    ("ruby", include_str!("../icons/files/ruby.svg")),
    ("ruby_dark", include_str!("../icons/files/ruby_dark.svg")),
    ("rust", include_str!("../icons/files/rust.svg")),
    ("rust_dark", include_str!("../icons/files/rust_dark.svg")),
    ("shell", include_str!("../icons/files/shell.svg")),
    ("shell_dark", include_str!("../icons/files/shell_dark.svg")),
    ("sql", include_str!("../icons/files/sql.svg")),
    ("sql_dark", include_str!("../icons/files/sql_dark.svg")),
    ("swiftLang", include_str!("../icons/files/swiftLang.svg")),
    ("swiftLang_dark", include_str!("../icons/files/swiftLang_dark.svg")),
    ("terraform", include_str!("../icons/files/terraform.svg")),
    ("terraform_dark", include_str!("../icons/files/terraform_dark.svg")),
    ("text", include_str!("../icons/files/text.svg")),
    ("text_dark", include_str!("../icons/files/text_dark.svg")),
    ("toml", include_str!("../icons/files/toml.svg")),
    ("toml_dark", include_str!("../icons/files/toml_dark.svg")),
    ("typeScript", include_str!("../icons/files/typeScript.svg")),
    ("typeScript_dark", include_str!("../icons/files/typeScript_dark.svg")),
    ("xml", include_str!("../icons/files/xml.svg")),
    ("xml_dark", include_str!("../icons/files/xml_dark.svg")),
    ("yaml", include_str!("../icons/files/yaml.svg")),
    ("yaml_dark", include_str!("../icons/files/yaml_dark.svg")),
];

/// Every vendored drawing, read once into its owner's allocator, in [`SOURCES`]' order.
pub struct Drawings<'a> {
    arts: Scratch<'a, Result<Art<'a>, String>>,
}

impl<'a> Drawings<'a> {
    /// Read each file independently so one malformed icon only fails its own lookup.
    #[must_use]
    pub fn new(alloc: Alloc<'a>) -> Self {
        let mut arts = Scratch::with_capacity(SOURCES.len(), alloc);
        for &(name, svg) in SOURCES {
            arts.push(parse(svg, alloc).map_err(|e| format!("icons/files/{name}.svg: {e}")));
        }
        Self { arts }
    }

    /// The drawing if available. Use [`Self::lookup`] to distinguish malformed files from missing names.
    #[must_use]
    pub fn get(&self, name: &str, dark: bool) -> Option<&Art<'a>> {
        self.lookup(name, dark).unwrap_or(None)
    }

    /// Select the dark variant when available. A malformed file retains its name and parse error.
    pub fn lookup(&self, name: &str, dark: bool) -> Result<Option<&Art<'a>>, &str> {
        let Some(own) = SOURCES.iter().position(|(k, _)| *k == name) else { return Ok(None) };
        let index = if dark {
            SOURCES.iter().position(|(k, _)| k.strip_suffix("_dark") == Some(name)).unwrap_or(own)
        } else {
            own
        };
        self.arts.as_slice().get(index).ok_or("missing drawing for known name")?.as_ref().map(Some).map_err(String::as_str)
    }
}

/// The names the set has, without their dark variants (an error lists them).
pub fn names() -> impl Iterator<Item = &'static str> {
    SOURCES.iter().map(|(n, _)| *n).filter(|n| !n.ends_with("_dark"))
}

impl Art<'_> {
    /// Draw it into `rect` (points: x, y, w, h), its view box fitted and centred (SVG's `xMidYMid meet`), at `alpha`,
    /// curves cut a quarter of a device pixel (`sc` pixels a point) off true at most, each layer flattened in `scratch`
    /// and dropped once drawn. Err when it flattens to more points than [`MAX_POINTS`].
    pub fn emit(&self, d: &mut Draw, rect: [f32; 4], alpha: f32, sc: f32, scratch: Alloc<'_>) -> Result<(), String> {
        let [vx, vy, vw, vh] = self.view;
        let [x, y, w, h] = rect;
        let (bw, bh) = (f64::from(w.max(0.0)), f64::from(h.max(0.0)));
        let s = (bw / vw).min(bh / vh);
        let ox = f64::from(x) + (bw - vw * s) * 0.5 - vx * s;
        let oy = f64::from(y) + (bh - vh * s) * 0.5 - vy * s;
        let to = |[x, y]: [f64; 2]| [to_f32(ox + x * s), to_f32(oy + y * s)];
        let tol = 0.25 / sc.max(0.1);
        let mut budget = MAX_POINTS;
        for layer in self.layers.iter() {
            let (rings, cut) = crate::vector::flatten(layer.segs.as_slice(), to, tol, budget, scratch);
            if cut {
                return Err(format!("a drawing flattens to more than {MAX_POINTS} points"));
            }
            budget -= rings.iter().map(|r| r.pts.len()).sum::<usize>();
            if let Some(inst) = layer.fill.and_then(|ink| {
                PathInst::fill(rings.as_slice(), layer.even_odd, (ink, ink), alpha, &mut d.edges)
            }) {
                d.path(inst);
            }
            if let Some((ink, w)) = layer.stroke {
                let w = to_f32(w * s);
                for r in rings.iter() {
                    LineInst::stroke(r.pts.as_slice(), r.closed, w, (ink, ink), alpha, |l| d.line(l));
                }
            }
        }
        Ok(())
    }
}

/// Read `svg` (the subset the module doc lists) into a drawing in `alloc`. Err names the element or attribute it
/// refuses.
pub fn parse<'a>(svg: &str, alloc: Alloc<'a>) -> Result<Art<'a>, String> {
    let mut view = None;
    // The fill a shape that says none inherits from the `<svg>` (SVG's initial fill is black).
    let mut root_fill = Some([0.0, 0.0, 0.0, 1.0]);
    let mut layers = Scratch::new(alloc);
    let mut attrs: [(&str, &str); MAX_ATTRS] = [("", ""); MAX_ATTRS];
    let mut rest = svg;
    while let Some(at) = rest.find('<') {
        rest = rest.get(at..).ok_or("invalid tag offset")?;
        // A comment, a declaration or a closing tag: past it.
        if let Some((open, close)) = [("<!--", "-->"), ("<?", "?>"), ("</", ">")].into_iter().find(|(o, _)| rest.starts_with(o)) {
            rest = rest.split_once(close).ok_or_else(|| format!("unclosed {open}"))?.1;
            continue;
        }
        let end = tag_end(rest).ok_or("an unclosed tag")?;
        let tag = rest.get(1..end).ok_or("invalid tag")?;
        rest = rest.get(end + 1..).ok_or("invalid tag end")?;
        let tag = tag.strip_suffix('/').unwrap_or(tag);
        let (name, fields) = tag.split_once(|c: char| c.is_ascii_whitespace()).unwrap_or((tag, ""));
        let n_attrs = attributes(fields, &mut attrs)?;
        let attrs = attrs.get(..n_attrs).ok_or("invalid attribute count")?;
        let attr = |k: &str| attrs.iter().find(|(n, _)| *n == k).map(|(_, v)| *v);
        let num = |k: &str| -> Result<f64, String> {
            attr(k).map_or(Ok(0.0), |v| v.trim().parse::<f64>().map_err(|error| format!("<{name}> {k}=\"{v}\" is not a number: {error}")))
        };
        if name == "title" {
            // A title's words are not drawn: past them to its close.
            rest = rest.split_once("</title>").ok_or("<title> is not closed")?.1;
            continue;
        }
        for (k, v) in attrs {
            if !KNOWN.contains(k) {
                return Err(format!("<{name}> {k}=\"{v}\": the drawing reader does not read {k}"));
            }
        }
        if name == "svg" {
            let mut v = [0.0f64; 4];
            let mut n = 0usize;
            for t in attr("viewBox").ok_or("<svg> has no viewBox")?.split(|c: char| c.is_ascii_whitespace() || c == ',').filter(|t| !t.is_empty()) {
                let x = t.parse::<f64>().map_err(|error| format!("<svg> viewBox has {t:?}, not a number: {error}"))?;
                if let Some(slot) = v.get_mut(n) {
                    *slot = x;
                }
                n += 1;
            }
            if n != 4 {
                return Err(format!("<svg> viewBox has {n} numbers, not 4"));
            }
            let [x, y, w, h] = v;
            if w <= 0.0 || h <= 0.0 {
                return Err(format!("<svg> viewBox is {w} by {h}"));
            }
            view = Some([x, y, w, h]);
            if let Some(f) = attr("fill") {
                root_fill = colour(f)?;
            }
            continue;
        }
        let mut segs = Scratch::new(alloc);
        match name {
            "path" => {
                segs = crate::vector::segments(attr("d").ok_or("<path> has no d")?, alloc)
                    .map_err(|e| format!("<path> d: {e}"))?;
            }
            "rect" => {
                let (rx, ry) = (attr("rx").map(|_| num("rx")).transpose()?, attr("ry").map(|_| num("ry")).transpose()?);
                let (w, h) = (num("width")?, num("height")?);
                if !w.is_finite() || !h.is_finite() || w < 0.0 || h < 0.0 {
                    return Err(format!("<rect> invalid dimensions {w} by {h}"));
                }
                rect(num("x")?, num("y")?, w, h, rx.or(ry).unwrap_or(0.0), ry.or(rx).unwrap_or(0.0), &mut segs);
            }
            "circle" | "ellipse" => {
                let (rx, ry) = if name == "circle" { (num("r")?, num("r")?) } else { (num("rx")?, num("ry")?) };
                segs.extend_from_slice(&ellipse(num("cx")?, num("cy")?, rx, ry));
            }
            "line" => segs.extend_from_slice(&[Seg::Move([num("x1")?, num("y1")?]), Seg::Line([num("x2")?, num("y2")?])]),
            "polyline" | "polygon" => {
                // The points two at a time; a lone last number is read past, as before.
                let mut pending = None;
                for t in attr("points").unwrap_or("").split(|c: char| c.is_ascii_whitespace() || c == ',').filter(|t| !t.is_empty()) {
                    let v = t.parse::<f64>().map_err(|error| format!("<{name}> points has {t:?}, not a number: {error}"))?;
                    match pending.take() {
                        None => pending = Some(v),
                        Some(x) => segs.push(if segs.is_empty() { Seg::Move([x, v]) } else { Seg::Line([x, v]) }),
                    }
                }
                if name == "polygon" {
                    segs.push(Seg::Close);
                }
            }
            other => return Err(format!("<{other}>: the drawing reader draws path, rect, circle, ellipse, line, polyline and polygon only")),
        };
        let opacity = attr("opacity").map(|_| num("opacity")).transpose()?.unwrap_or(1.0);
        let faded = |ink: Option<[f32; 4]>, k: &str| -> Result<Option<[f32; 4]>, String> {
            let a = attr(k).map(|_| num(k)).transpose()?.unwrap_or(1.0) * opacity;
            Ok(ink.map(|[r, g, b, alpha]| [r, g, b, alpha * to_f32(a)]).filter(|[_, _, _, alpha]| *alpha > 0.0))
        };
        let fill = match attr("fill") {
            Some(f) => colour(f)?,
            None => root_fill,
        };
        let stroke = attr("stroke").map(colour).transpose()?.flatten();
        let width = attr("stroke-width").map(|_| num("stroke-width")).transpose()?.unwrap_or(1.0);
        let even_odd = match attr("fill-rule") {
            None | Some("nonzero") => false,
            Some("evenodd") => true,
            Some(r) => return Err(format!("<{name}> fill-rule=\"{r}\" is neither nonzero nor evenodd")),
        };
        let stroke = faded(stroke, "stroke-opacity")?.filter(|_| width > 0.0).map(|c| (c, width));
        layers.push(Layer { segs, fill: faded(fill, "fill-opacity")?, even_odd, stroke });
    }
    Ok(Art { view: view.ok_or("no <svg> element")?, layers })
}

/// The attributes the reader reads, or reads past (the module doc says why).
const KNOWN: &[&str] = &[
    "xmlns", "width", "height", "viewBox", "role", "d", "x", "y", "rx", "ry", "cx", "cy", "r", "x1", "y1", "x2", "y2",
    "points", "fill", "stroke", "stroke-width", "fill-rule", "opacity", "fill-opacity", "stroke-opacity", "clip-rule",
    "stroke-linecap", "stroke-linejoin", "stroke-miterlimit", "color-fill-key",
];

/// Where the tag starting `s` (at its `<`) ends: its `>` outside any quoted value.
fn tag_end(s: &str) -> Option<usize> {
    let mut quote = None;
    for (i, c) in s.char_indices() {
        match quote {
            Some(q) if c == q => quote = None,
            None if matches!(c, '"' | '\'') => quote = Some(c),
            None if c == '>' => return Some(i),
            Some(_) | None => {}
        }
    }
    None
}

/// A tag's `name="value"` pairs (either quote), written into `out` in order; how many there are.
fn attributes<'s>(mut s: &'s str, out: &mut [(&'s str, &'s str); MAX_ATTRS]) -> Result<usize, String> {
    let mut n = 0;
    loop {
        s = s.trim_start();
        if s.is_empty() {
            return Ok(n);
        }
        let (name, v) = s.split_once('=').ok_or_else(|| format!("attribute {s:?} has no value"))?;
        let name = name.trim();
        let v = v.trim_start();
        let q = v.chars().next().filter(|c| matches!(c, '"' | '\'')).ok_or_else(|| format!("attribute {name} is not quoted"))?;
        let (value, rest) = v.strip_prefix(q).and_then(|v| v.split_once(q)).ok_or_else(|| format!("attribute {name} is not closed"))?;
        let slot = out.get_mut(n).ok_or_else(|| format!("a tag has more than {MAX_ATTRS} attributes"))?;
        *slot = (name, value);
        n += 1;
        s = rest;
    }
}

/// A paint: an ink (straight sRGB), or None for `none`.
fn colour(v: &str) -> Result<Option<[f32; 4]>, String> {
    let v = v.trim();
    // One hex digit `c` doubled (`#rgb`'s `c` is `cc`).
    let digit = |c: u8| -> Result<f32, String> {
        let d = char::from(c).to_digit(16).ok_or_else(|| format!("colour {v:?} is not hex"))?;
        Ok(to_f32(d * 17) / 255.0)
    };
    Ok(Some(match v {
        "none" | "transparent" => return Ok(None),
        "white" => [1.0, 1.0, 1.0, 1.0],
        "black" => [0.0, 0.0, 0.0, 1.0],
        _ => match v.strip_prefix('#') {
            Some(h) if h.len() == 6 && h.is_ascii() => {
                let [r, g, b] = hex_colour(v).ok_or_else(|| format!("colour {v:?} is not hex"))?;
                [r, g, b, 1.0]
            }
            Some(h) if h.len() == 3 && h.is_ascii() => {
                let [r, g, b] = h.as_bytes() else { return Err(format!("invalid short colour {v:?}")) };
                [digit(*r)?, digit(*g)?, digit(*b)?, 1.0]
            }
            Some(_) | None => return Err(format!("colour {v:?}: the drawing reader reads #rgb, #rrggbb, none, white and black")),
        },
    }))
}

/// A rectangle with corners of radii `rx` by `ry` (each at most half its side), clockwise from its top edge, appended
/// to `out`.
fn rect(x: f64, y: f64, w: f64, h: f64, rx: f64, ry: f64, out: &mut Scratch<'_, Seg>) {
    let (rx, ry) = (rx.clamp(0.0, w * 0.5), ry.clamp(0.0, h * 0.5));
    let (kx, ky) = (rx * KAPPA, ry * KAPPA);
    let (r, b) = (x + w, y + h);
    if rx == 0.0 || ry == 0.0 {
        out.extend_from_slice(&[Seg::Move([x, y]), Seg::Line([r, y]), Seg::Line([r, b]), Seg::Line([x, b]), Seg::Close]);
        return;
    }
    out.extend_from_slice(&[
        Seg::Move([x + rx, y]),
        Seg::Line([r - rx, y]),
        Seg::Cubic([r - rx + kx, y], [r, y + ry - ky], [r, y + ry]),
        Seg::Line([r, b - ry]),
        Seg::Cubic([r, b - ry + ky], [r - rx + kx, b], [r - rx, b]),
        Seg::Line([x + rx, b]),
        Seg::Cubic([x + rx - kx, b], [x, b - ry + ky], [x, b - ry]),
        Seg::Line([x, y + ry]),
        Seg::Cubic([x, y + ry - ky], [x + rx - kx, y], [x + rx, y]),
        Seg::Close,
    ]);
}

/// An ellipse about `(cx, cy)`, four quarter cubics clockwise from its right.
fn ellipse(cx: f64, cy: f64, rx: f64, ry: f64) -> [Seg; 6] {
    let (kx, ky) = (rx * KAPPA, ry * KAPPA);
    [
        Seg::Move([cx + rx, cy]),
        Seg::Cubic([cx + rx, cy + ky], [cx + kx, cy + ry], [cx, cy + ry]),
        Seg::Cubic([cx - kx, cy + ry], [cx - rx, cy + ky], [cx - rx, cy]),
        Seg::Cubic([cx - rx, cy - ky], [cx - kx, cy - ry], [cx, cy - ry]),
        Seg::Cubic([cx + kx, cy - ry], [cx + rx, cy - ky], [cx + rx, cy]),
        Seg::Close,
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_text::Writes;

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn svg_hex_colours_allow_shorthand_and_reject_signed_channels() {
        assert_eq!(colour("#0Af"), Ok(Some([0.0, 170.0 / 255.0, 1.0, 1.0])));
        assert_eq!(colour("#00aAfF"), colour("#0Af"));
        for bad in ["#+10000", "#00+100", "#0000+1"] {
            assert!(colour(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn every_drawing_reads_and_draws_on_its_grid() -> Result<(), String> {
        let set = Drawings::new(alloc());
        for &(name, _) in SOURCES {
            let art = set.lookup(name, false)?.ok_or(name)?;
            assert!(!art.layers.is_empty(), "{name} draws something");
            let mut d = Draw::default();
            art.emit(&mut d, [0.0, 0.0, 16.0, 16.0], 1.0, 2.0, alloc())?;
            assert!(!d.paths.is_empty() || !d.lines.is_empty(), "{name} paints");
            // All of it lands in its box (a stroke's half width past it at most).
            for e in &d.edges {
                assert!(e.iter().all(|v| (-1.0..=17.0).contains(v)), "{name}: edge {e:?} is off its box");
            }
        }
        Ok(())
    }

    #[test]
    fn every_file_kind_is_drawn_by_a_drawing_the_set_has() {
        let set = Drawings::new(alloc());
        for (kind, name) in harness_native_ui_inline::files::KINDS {
            assert!(set.get(name, false).is_some(), "file kind {kind} names drawing {name}, which icons/files lacks");
        }
    }

    #[test]
    fn a_dark_appearance_takes_the_dark_variant_where_there_is_one() {
        let set = Drawings::new(alloc());
        assert!(set.get("rust", true) != set.get("rust", false));
        assert!(set.get("gitignore", true) == set.get("gitignore", false), "the light one where there is no dark one");
        assert!(set.get("rust_dark", false).is_some() && set.get("no-such", false).is_none());
        assert!(names().all(|n| !n.ends_with("_dark")) && names().any(|n| n == "folder"));
    }

    #[test]
    fn shapes_inherit_the_root_fill_and_keep_their_own_paint() -> Result<(), String> {
        let art = parse(
            r##"<!-- a comment's <tags> are skipped -->
            <svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
            <rect x="2.5" y="2.5" width="11" height="11" rx="1.5" fill="#F5F8FE" stroke="#3574F0"/>
            <circle cx="10" cy="6" r="1.5" stroke="#36F" stroke-width="1.2"/>
            <path fill-rule="evenodd" d="M0 0H4V4Z" fill="white" opacity="0.5"/>
            </svg>"##,
            alloc(),
        )?;
        assert_eq!(art.view, [0.0, 0.0, 16.0, 16.0]);
        let [rect, circle, path] = art.layers.as_slice() else {
            return Err(format!("expected three layers, got {}", art.layers.len()));
        };
        assert_eq!(rect.fill, Some([245.0 / 255.0, 248.0 / 255.0, 254.0 / 255.0, 1.0]));
        assert_eq!(rect.stroke.map(|s| s.1), Some(1.0), "a stroke is one unit unless it says");
        assert_eq!(circle.fill, None, "the root's fill=none is inherited");
        assert_eq!(circle.stroke, Some(([0.2, 0.4, 1.0, 1.0], 1.2)));
        assert!(path.even_odd && path.stroke.is_none());
        assert_eq!(path.fill, Some([1.0, 1.0, 1.0, 0.5]));
        Ok(())
    }

    #[test]
    fn what_it_cannot_draw_is_refused_by_name() {
        let refused = |body: &str| {
            let svg = blaze_text::text_in(alloc(), |out| out.str(r#"<svg viewBox="0 0 16 16">"#).str(body).str("</svg>"));
            parse(&svg, alloc()).err()
        };
        assert!(refused(r#"<g clip-path="url(#c)"><path d="M0 0H1V1Z"/></g>"#).is_some_and(|e| e.contains("clip-path")));
        assert!(refused(r#"<rect width="1" height="1" transform="rotate(90)"/>"#).is_some_and(|e| e.contains("transform")));
        assert!(refused(r#"<g><path d="M0 0H1V1Z"/></g>"#).is_some_and(|e| e.contains("<g>")));
        assert!(refused(r#"<path d="M0 0H1V1Z" fill="url(#grad)"/>"#).is_some_and(|e| e.contains("url(#grad)")));
        assert!(parse(r#"<path d="M0 0H1V1Z"/>"#, alloc()).is_err_and(|e| e.contains("no <svg>")));
    }

    #[test]
    fn a_rounded_rect_and_a_circle_have_their_true_areas() {
        // The shoelace sum of every ring. Chords sit inside the curve, so the flattened area is a little under the true
        // one (vector::flatten's own floor on its tolerance): within 0.1 of a 16-unit icon's, far under a pixel.
        let area = |segs: &[Seg]| {
            let (rings, _) = crate::vector::flatten(segs, |p| p.map(to_f32), 0.001, 100_000, alloc());
            let ring = |pts: &[[f32; 2]]| {
                let n = pts.len();
                (0..n).map(|i| f64::from(pts[i][0] * pts[(i + 1) % n][1] - pts[(i + 1) % n][0] * pts[i][1])).sum::<f64>() * 0.5
            };
            rings.iter().map(|r| ring(r.pts.as_slice())).sum::<f64>().abs()
        };
        let rounded = |rx: f64, ry: f64| {
            let mut segs = Scratch::new(alloc());
            rect(0.0, 0.0, 10.0, 6.0, rx, ry, &mut segs);
            area(segs.as_slice())
        };
        let pi = core::f64::consts::PI;
        assert!((rounded(0.0, 0.0) - 60.0).abs() < 1e-3);
        assert!((rounded(2.0, 2.0) - (60.0 - 16.0 + 4.0 * pi)).abs() < 0.1);
        assert!((area(&ellipse(5.0, 5.0, 3.0, 2.0)) - 6.0 * pi).abs() < 0.1);
    }
}
