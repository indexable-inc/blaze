//! Harness Metal shaders in pure Rust, compiled natively by Blaze (`gpu::emit::emit_msl`).
//!
//! Covers the panel, line, filled path, image, live surface, terminal sprite, atlas glyph, and
//! Slug outline glyph passes. The buffer structs match `harness-native-render`'s `pack.rs` byte
//! for byte (pinned by tests in `shader_port.rs`).
//!
//! Units: points in the instance buffers; `Frame::view` is the window size in points,
//! `Frame::scale` the backing scale. Every per-pass buffer and texture is an entry parameter, never
//! a global, so each entry's binding table is its own.
//!
//! Outline glyphs (`glyph_vs` / `glyph_fs`, `slug_*`: the brand marks of icons.rs) implement the
//! Slug algorithm: Eric Lengyel, "GPU-Centered Font Rendering Directly from Glyph Outlines",
//! JCGT 6(2), 2017 (patent dedicated to the public domain; reference shaders MIT OR Apache-2.0,
//! Copyright 2017 Eric Lengyel).

use core::f32::consts::{FRAC_PI_2, TAU};
use gpu::emit::{IrEntry, IrTy, ShaderModule};
use gpu::prelude::*;

#[repr(C)]
#[derive(Copy, Clone, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct Frame {
    pub view: Vec2,
    pub scale: f32,
    pub time: f32,
    /// 1 in the dark appearance, 0 in the light one.
    pub dark: f32,
    /// Device pixels to a point this frame (the eased zoom's; `scale` is the zoom stepped to), 0: scale.
    pub live: f32,
    /// x the display's EDR headroom (linear over SDR white, 1: SDR; hdr.rs `Frame::headroom`, read by
    /// [`frame_headroom`]): how far past white HDR pictures, the mark's fire and glowing words go; y a
    /// motion's seconds (0: nothing moves).
    pub textfx: Vec2,
    /// x: text gamma dark, y: text gamma light, z: frosted glass saturation, w: unused.
    pub tune: Vec4,
    /// Outline glyphs: x emboldening (ems a side), y coverage gamma dark, z light, w the emboldening's
    /// limit (device pixels).
    pub slug: Vec4,
    /// xy: the point (view points) the target's top-left corner shows, 0 for the window; a windowed
    /// overlay's own window shows only its part of the view (view = its size). zw unused. Instances
    /// stay in the view's points; every vertex subtracts xy, so clip bands stay where they were. Not
    /// applied to sprites' pixel grid (terminal cells, never in an overlay's window).
    pub place: Vec4,
}

#[repr(C)]
#[derive(Copy, Clone, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct PanelInst {
    /// x, y, w, h (points, y down).
    pub rect: Vec4,
    pub fill_d: Vec4,
    pub fill_l: Vec4,
    pub edge_d: Vec4,
    pub edge_l: Vec4,
    /// radius, squircle exponent n, border width, feather.
    pub shape: Vec4,
    /// shadow blur, shadow alpha, glass (0 or 1), kind (0 panel, 2 compress glyph, 4 caret, 11 ink, ...;
    /// see pack.rs).
    pub fx: Vec4,
    /// shadow dy, opacity, kind parameter, corner mask (bits 1 TL, 2 TR, 4 BR, 8 BL: square corner).
    pub fx2: Vec4,
    /// liquid glass: bevel (points, 0 none), magnify, dispersion, rim light; a caret's clip rect.
    pub lens: Vec4,
    /// frosted plate: sheen (the inner highlight's alpha), saturation (0: the frame's); image: 0, 0,
    /// peak, headroom.
    pub fx3: Vec4,
    /// The band it shows in: top, foot (points, y down; a foot of 0 is none), then how far it fades in
    /// from each (points; 0: a hard cut).
    pub clip: Vec4,
    /// The band across: left, right (points; a right of 0 is none), then how far it fades in from each.
    pub clipx: Vec4,
}

#[repr(C)]
#[derive(Copy, Clone, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct LineInst {
    /// ax, ay, bx, by (points, y down).
    pub seg: Vec4,
    /// The previous segment's start and the next segment's end: prev.x, prev.y, next.x, next.y.
    pub around: Vec4,
    pub col_d: Vec4,
    pub col_l: Vec4,
    /// half width (points), 1 when a segment comes before this one, 1 when one comes after, opacity.
    pub shape: Vec4,
    /// The band it shows in, as a panel's.
    pub clip: Vec4,
    /// The band across, as a panel's.
    pub clipx: Vec4,
}

#[repr(C)]
#[derive(Copy, Clone, Debug, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct GlyphInst {
    /// x, y, w, h (points): a bitmap on the device-pixel grid, or an outline glyph's ink box.
    pub rect: Vec4,
    /// bitmap: u0, v0, u1, v1 in the atlas; outline: its ink box in ems, top-left then bottom-right
    /// (x0, y1, x1, y0).
    pub uv: Vec4,
    pub col_d: Vec4,
    pub col_l: Vec4,
    /// birth time, settle omega, rise (points), opacity.
    pub anim: Vec4,
    /// colour (1: a colour bitmap such as an emoji, drawn as it is, not tinted), drop below its line's
    /// top, its line's height (CPU only), outline (1: drawn from its curves).
    pub kind: Vec4,
    /// The band it shows in: top, foot (points, y down; a foot of 0 is none); a bitmap's turn about its
    /// middle (radians), where swelling words grow from (points below rect.y).
    pub clip: Vec4,
    /// outline: band scale x, scale y, offset x, offset y.
    pub band: Vec4,
    /// outline: band header start in `bands`, greatest vertical (x) band, greatest horizontal (y) band, 0.
    pub gdata: UVec4,
    /// expressive text: its motion's start (frame time), code (motion | 16 glow | place << 5), swell x
    /// (points right of rect.x), em (points).
    pub fx: Vec4,
    /// how far it fades in from its band's top and foot (points; 0: a hard cut), 0, 0.
    pub fade: Vec4,
    /// The band across, as a panel's.
    pub clipx: Vec4,
}

pub const CORNERS: [Vec2; 4] = [vec2(0.0, 0.0), vec2(1.0, 0.0), vec2(0.0, 1.0), vec2(1.0, 1.0)];

/// Triangle-strip quad corner UV for vertex id `0..=3`: `(0,0), (1,0), (0,1), (1,1)`.
#[gpu::helper]
pub(crate) fn corner_uv(vid: u32) -> Vec2 {
    let x = if (vid & 1u32) != 0u32 { 1.0 } else { 0.0 };
    let y = if (vid & 2u32) != 0u32 { 1.0 } else { 0.0 };
    vec2(x, y)
}

#[gpu::helper]
pub fn to_ndc(pt: Vec2, view: Vec2) -> Vec2 {
    vec2(pt.x / view.x * 2.0 - 1.0, 1.0 - pt.y / view.y * 2.0)
}

/// Clip position relative to the top-left point of this window.
#[gpu::helper]
pub(crate) fn clip_pos(pt: Vec2, origin: Vec2, view: Vec2) -> Vec4 {
    let ndc = to_ndc(pt - origin, view);
    vec4(ndc.x, ndc.y, 0.0, 1.0)
}

/// Continuous-corner (squircle) rounded-rect distance: a superellipse of exponent n in the corner region.
#[gpu::helper]
pub fn sd_squircle(p: Vec2, half_size: Vec2, r: f32, n: f32) -> f32 {
    let q = p.abs() - (half_size - vec2(r, r));
    let qp = q.max(Vec2::splat(0.0));
    let corner = pow(pow(qp.x, n) + pow(qp.y, n), 1.0 / n);
    corner + q.x.max(q.y).min(0.0) - r
}

#[gpu::helper]
pub fn sd_seg(p: Vec2, a: Vec2, b: Vec2) -> f32 {
    let pa = p - a;
    let ba = b - a;
    let h = saturate(dot(pa, ba) / dot(ba, ba));
    length(pa - ba * h)
}

#[gpu::helper]
fn sd_quad_step(p: Vec2, a: Vec2, b: Vec2, d: f32) -> f32 {
    let e = b - a;
    let w = p - a;
    let ee = dot(e, e);
    if ee > 1e-8 {
        let proj = w - e * saturate(dot(w, e) / ee);
        return d.min(dot(proj, proj));
    }
    d
}

#[gpu::helper]
fn sd_quad_cross(p: Vec2, a: Vec2, b: Vec2) -> bool {
    let e = b - a;
    let w = p - a;
    let c0 = p.y >= a.y;
    let c1 = p.y < b.y;
    let c2 = e.x * w.y > e.y * w.x;
    return (c0 && c1 && c2) || (!c0 && !c1 && !c2);
}

/// Signed distance to the quad v0 v1 v2 v3 (Inigo Quilez's polygon SDF); degenerate edges are skipped.
#[gpu::helper]
pub fn sd_quad(p: Vec2, v0: Vec2, v1: Vec2, v2: Vec2, v3: Vec2) -> f32 {
    let mut d = dot(p - v0, p - v0);
    let mut s = 1.0;
    d = sd_quad_step(p, v0, v3, d);
    if sd_quad_cross(p, v0, v3) {
        s = -s;
    }
    d = sd_quad_step(p, v1, v0, d);
    if sd_quad_cross(p, v1, v0) {
        s = -s;
    }
    d = sd_quad_step(p, v2, v1, d);
    if sd_quad_cross(p, v2, v1) {
        s = -s;
    }
    d = sd_quad_step(p, v3, v2, d);
    if sd_quad_cross(p, v3, v2) {
        s = -s;
    }
    s * d.sqrt()
}

/// The caret's blink, `t` seconds after it last moved: solid for `hold` seconds, then a cycle of
/// `period` seconds (the os text field's), on for half, its edges a short eased fade (`fade`, a share
/// of the cycle) rather than a cut. 1 shown, 0 hidden. `hold`, `period` and `fade` come from the
/// scene's CaretLook (the caret panel's shape.z, fx.y and shape.w).
#[gpu::helper]
pub fn caret_blink(t: f32, hold: f32, period: f32, fade: f32) -> f32 {
    if t < hold {
        return 1.0;
    }
    let ph = frac((t - hold) / period);
    let off = smoothstep(0.5 - fade, 0.5, ph) * (1.0 - smoothstep(1.0 - fade, 1.0, ph));
    1.0 - off
}

#[gpu::helper]
pub fn pick(dark: f32, d: Vec4, l: Vec4) -> Vec4 {
    return if dark > 0.5 { d } else { l };
}

/// How much of a pixel at `y` (points) is inside the band `clip` (top, foot; a foot of 0 is none): a
/// cut across, its edge antialiased on the pixel grid, that leaves what it keeps as it was. `fade`
/// (top, foot; points) softens each cut into a ramp that long, where a scroll has more beyond that
/// edge. The same along x (`clipx`: left, right) cuts the sides.
#[gpu::helper]
pub fn in_band(y: f32, clip: Vec4, fade: Vec2, scale: f32) -> f32 {
    let mut a = saturate((y - clip.x) * scale + 0.5);
    if fade.x > 0.0 {
        a *= smoothstep(0.0, 1.0, saturate((y - clip.x) / fade.x));
    }
    if clip.y > 0.0 {
        a *= saturate((clip.y - y) * scale + 0.5);
        if fade.y > 0.0 {
            a *= smoothstep(0.0, 1.0, saturate((clip.y - y) / fade.y));
        }
    }
    a
}

// ---- panels --------------------------------------------------------------------------------------------------

#[derive(Copy, Clone, gpu::Varyings)]
pub struct PanelV {
    pub pos: Position,
    pub local: Vec2,
    pub inst: Flat<u32>,
}

#[gpu::vertex(ir)]
pub fn panel_vs(vid: VertexIndex, iid: InstanceIndex, frame: &Frame, insts: &[PanelInst]) -> PanelV {
    let p = at(insts, iid.get());
    let pad = p.fx.x * 2.0 + p.shape.w + p.fx2.x.abs() + 3.0;
    let half_size = p.rect.zw() * 0.5;
    let center = p.rect.xy() + half_size;
    let c = corner_uv(vid.get());
    let local = (c * 2.0 - vec2(1.0, 1.0)) * (half_size + vec2(pad, pad));
    PanelV { pos: Position(clip_pos(center + local, frame.place.xy(), frame.view)), local: local, inst: Flat(iid.get()) }
}

/// The corner `local` is in, as the square-corner mask's bit: 1 TL, 2 TR, 8 BL, 4 BR.
#[gpu::helper]
fn corner_bit(local: Vec2) -> u32 {
    let qx: u32 = if local.x > 0.0 { 1u32 } else { 0u32 };
    let qy: u32 = if local.y > 0.0 { 2u32 } else { 0u32 };
    let quad: u32 = qx + qy;
    if quad == 0u32 {
        return 1u32;
    }
    if quad == 1u32 {
        return 2u32;
    }
    if quad == 2u32 {
        return 8u32;
    }
    4u32
}

#[gpu::helper]
fn panel_shade_ir(local: Vec2, dark: f32, scale: f32, time: f32, p: PanelInst) -> Vec4 {
    let opacity = p.fx2.y;
    let fill = pick(dark, p.fill_d, p.fill_l);
    let edge = pick(dark, p.edge_d, p.edge_l);
    let half_size = p.rect.zw() * 0.5;
    let aa = 1.0 / scale;

    if p.fx.w > 2.5 && p.fx.w < 3.5 {
        // Meter ring: a track of the edge colour, shape.z thick, just inside the square rect, and over it
        // an arc of the fill clockwise for the share fx2.z, starting fx3.x of a turn past twelve o'clock (a
        // spinner turns it), its ends cut square across the stroke, or round when fx3.y is 1. Coverage is
        // the distance to the band and, along it, to the arc's nearer end, so it is crisp at any scale.
        let ring_r = half_size.x;
        let sw = p.shape.z.max(aa);
        let mid = ring_r - sw * 0.5;
        let r = length(local);
        let band = saturate(0.5 - ((r - mid).abs() - sw * 0.5) / aa);
        let share = p.fx2.z;
        let start = p.fx3.x;
        let turn = frac(local.x.atan2(-local.y) / TAU + 2.0 - start);
        let outside = if turn <= share { -turn.min(share - turn) } else { (turn - share).min(1.0 - turn) };
        let lit = if share <= 0.0 {
            0.0
        } else if share >= 1.0 {
            1.0
        } else {
            saturate(0.5 - outside * TAU * mid / aa)
        };
        let mut arc = band * lit;
        if p.fx3.y > 0.5 && share > 0.0 && share < 1.0 {
            // Each round end is a disc the stroke wide on the arc's end, which also hides the hard cut under it.
            let a0 = start * TAU;
            let a1 = (start + share) * TAU;
            let e0 = vec2(a0.sin(), -a0.cos()) * mid;
            let e1 = vec2(a1.sin(), -a1.cos()) * mid;
            let cap = saturate(0.5 - (length(local - e0).min(length(local - e1)) - sw * 0.5) / aa);
            arc = (if turn <= share { band } else { 0.0 }).max(cap);
        }
        let ta = edge.w * band;
        let fa = fill.w * arc;
        let fc = fill.xyz() * fa;
        let ec = edge.xyz() * ta;
        let acc = vec4(fc.x, fc.y, fc.z, fa) + vec4(ec.x, ec.y, ec.z, ta) * (1.0 - fa);
        return acc * opacity;
    }
    if p.fx.w > 7.5 {
        // Disclosure chevron: a right angle of round-capped stroke (shape.z points) filling the square
        // rect, pointing down at fx2.z 0 and turned a quarter to point right at 1. It spans the rect's
        // width and half its height, centred on the rect, so it sits centred at every turn.
        let turn = p.fx2.z * FRAC_PI_2;
        let mut q = local / half_size.x;
        q = vec2(q.x * turn.cos() - q.y * turn.sin(), q.x * turn.sin() + q.y * turn.cos());
        let apex = vec2(0.0, 0.5);
        let dd = sd_seg(q, vec2(-1.0, -0.5), apex).min(sd_seg(q, vec2(1.0, -0.5), apex)) * half_size.x;
        let cov = saturate(0.5 - (dd - p.shape.z * 0.5) / aa);
        let a = fill.w * cov * opacity;
        let fc = fill.xyz() * a;
        return vec4(fc.x, fc.y, fc.z, a);
    }
    if p.fx.w > 4.5 && p.fx.w < 5.5 {
        // Copy light (den's selection flash, harness-native-render select.rs): a soft band of the fill
        // across the row, its centre going left to right as fx2.z goes 0 to 1; the row's corners as the
        // selection's (fx2.w mask).
        let lmask = to_u32(p.fx2.w.max(0.0).min(15.0));
        let lbit = corner_bit(local);
        let ld = sd_squircle(local, half_size, if (lmask & lbit) != 0u32 { 0.0 } else { p.shape.x }, p.shape.y);
        let band = 12.0f32.max(p.rect.z * 0.26);
        let centre = -band + (p.rect.z + 2.0 * band) * p.fx2.z;
        let lit = saturate(1.0 - (local.x + half_size.x - centre).abs() / band);
        let a = fill.w * saturate(0.5 - ld / aa) * lit * opacity;
        let fc = fill.xyz() * a;
        return vec4(fc.x, fc.y, fc.z, a);
    }
    if p.fx.w > 3.5 {
        // Caret: a thin bar at rest in edge_l, blinking from fx2.w, when it last moved, so it is solid
        // while typed with; over a sweep from where it was (edge_d, none when its width is 0) that shrinks
        // into it over shape.y seconds (CaretLook::glide) with an ease-out cubic, as Ghostty's
        // cursor_sweep. fx2.z is when the sweep began; shape.x is the bar's corner radius, shape.z how long
        // it stays solid after it moved, fx.y the blink's cycle, shape.w the share of it each turn of the
        // blink eases over.
        let pt = p.rect.xy() + half_size + local;
        let to = p.edge_l;
        let from = p.edge_d;
        let hb = to.zw() * 0.5;
        let db = sd_squircle(pt - (to.xy() + to.zw() * 0.5), hb, p.shape.x.min(hb.x), 2.0);
        let bar = saturate(0.5 - db / aa) * caret_blink((time - p.fx2.w).max(0.0), p.shape.z, p.fx.y, p.shape.w);
        let mut trail = 0.0;
        let prog = (time - p.fx2.z) / p.shape.y;
        if from.z > 0.0 && prog < 1.0 {
            let q = 1.0 - saturate(prog);
            let tail = lerp(from, to, 1.0 - q * q * q);
            // The leading edge follows the direction of travel, so a vertical move still has area.
            let fwd = to.x >= tail.x;
            let tx = if fwd { tail.x } else { tail.x + tail.z };
            let hx = if fwd { to.x + to.z } else { to.x };
            let dt = sd_quad(pt, vec2(tx, tail.y), vec2(hx, to.y), vec2(hx, to.y + to.w), vec2(tx, tail.y + tail.w));
            trail = saturate(0.5 - dt / aa) * 0.5 * q;
        }
        // lens is the text box (x, y, w, h): the bar and its sweep never leave it.
        let lo = p.lens.xy();
        let hi = p.lens.xy() + p.lens.zw();
        let inside = if p.lens.z > 0.0 {
            saturate((pt.x - lo.x).min(hi.x - pt.x).min((pt.y - lo.y).min(hi.y - pt.y)) / aa + 0.5)
        } else {
            1.0
        };
        let a = fill.w * (bar + trail * (1.0 - bar)) * opacity * inside;
        let fc = fill.xyz() * a;
        return vec4(fc.x, fc.y, fc.z, a);
    }
    // Corners flagged in the mask are square (stacked selection plates read as one shape).
    let mut radius = p.shape.x;
    let mask = to_u32(p.fx2.w.max(0.0).min(15.0));
    let bit = corner_bit(local);
    if (mask & bit) != 0u32 {
        radius = 0.0;
    }
    let d = sd_squircle(local, half_size, radius, p.shape.y);
    let w = aa.max(p.shape.w);
    let mut cov = saturate(0.5 - d / w);
    if p.shape.w > 0.0 {
        cov = cov * cov * (3.0 - 2.0 * cov);
    }

    // Soft shadow: a Gaussian-like falloff of the distance to the offset shape, hidden under the panel itself.
    let mut outc = Vec4::splat(0.0);
    if p.fx.y > 0.0 {
        let ds = sd_squircle(local - vec2(0.0, p.fx2.x), half_size, radius, p.shape.y);
        let mut s = saturate(0.5 - ds / (2.0 * p.fx.x.max(0.001)));
        s = s * s * (3.0 - 2.0 * s);
        let sa = s * p.fx.y * opacity;
        outc = vec4(0.0, 0.0, 0.0, sa);
    }

    // The plate, premultiplied: the fill over nothing.
    let base = fill.xyz() * fill.w;
    let base_a = fill.w;
    let ia = base_a * cov * opacity;
    let bp = base * cov * opacity;
    outc = vec4(bp.x, bp.y, bp.z, ia) + outc * (1.0 - ia);

    if p.shape.z > 0.0 {
        let inner = saturate(0.5 - (d + p.shape.z) / aa);
        let ring = saturate(cov - inner) * edge.w * opacity;
        let rc = edge.xyz() * ring;
        outc = vec4(rc.x, rc.y, rc.z, ring) + outc * (1.0 - ring);
    }
    outc
}

pub fn panel_shade(v: PanelV, frame: &Frame, p: PanelInst) -> Vec4 {
    panel_shade_ir(v.local, frame.dark, frame.scale, frame.time, p)
}

#[gpu::fragment(ir)]
pub fn panel_fs(v: PanelV, frame: &Frame, insts: &[PanelInst]) -> Vec4 {
    let p = at(insts, v.inst.0);
    let y = p.rect.y + p.rect.w * 0.5 + v.local.y;
    let x = p.rect.x + p.rect.z * 0.5 + v.local.x;
    panel_shade_ir(v.local, frame.dark, frame.scale, frame.time, p)
        * in_band(y, p.clip, p.clip.zw(), frame.scale)
        * in_band(x, p.clipx, p.clipx.zw(), frame.scale)
}

// ---- lines ----------------------------------------------------------------------------------------------------
//
// A stroked polyline is one instance per segment (a dot is a segment of no length). Each instance is a
// capsule: the distance to its segment, less the half width, is the signed distance to the stroke, and
// one device pixel of it is the edge's ramp, so the line is anti-aliased at any backing scale. Two
// capsules that meet overlap, and blending both would show the join (a translucent line gets darker
// where its segments meet), so the join is split on its bisector: each segment draws only the side of
// it that its own end lies on. Beyond the vertex both capsules are the same disc, so the split is
// invisible and the join is round.

#[derive(Copy, Clone, gpu::Varyings)]
pub struct LineV {
    pub pos: Position,
    pub pt: Vec2,
    pub inst: Flat<u32>,
}

#[gpu::helper]
pub fn unit2(v: Vec2) -> Vec2 {
    let l = length(v);
    return if l > 1e-5 { v / l } else { vec2(0.0, 0.0) };
}

/// Distance to the segment a b; a segment of no length is a point.
#[gpu::helper]
pub fn sd_stub(p: Vec2, a: Vec2, b: Vec2) -> f32 {
    let pa = p - a;
    let ba = b - a;
    let h = saturate(dot(pa, ba) / dot(ba, ba).max(1e-8));
    length(pa - ba * h)
}

#[gpu::vertex(ir)]
pub fn line_vs(vid: VertexIndex, iid: InstanceIndex, frame: &Frame, insts: &[LineInst]) -> LineV {
    let l = at(insts, iid.get());
    let a = l.seg.xy();
    let ab = l.seg.zw() - a;
    let len = length(ab);
    let along = if len > 1e-4 { ab / len } else { vec2(1.0, 0.0) };
    let across = vec2(-along.y, along.x);
    // The box round the capsule: its half width and two device pixels of edge past it.
    let reach = l.shape.x + 2.0 / frame.scale;
    let c = corner_uv(vid.get());
    let pt = a + along * lerp(-reach, len + reach, c.x) + across * (c.y * 2.0 - 1.0) * reach;
    LineV { pos: Position(clip_pos(pt, frame.place.xy(), frame.view)), pt: pt, inst: Flat(iid.get()) }
}

#[gpu::fragment(ir)]
pub fn line_fs(v: LineV, frame: &Frame, insts: &[LineInst]) -> Vec4 {
    let l = at(insts, v.inst.0);
    let a = l.seg.xy();
    let b = l.seg.zw();
    let dir = unit2(b - a);
    // A pixel on the other side of a join's bisector belongs to the neighbour. The margin keeps a pixel on
    // the line itself drawn by both (not by neither) however the two instances round it.
    if l.shape.y > 0.5 {
        let m = unit2(unit2(a - l.around.xy()) + dir);
        if dot(v.pt - a, m) < -1e-3 {
            return Vec4::splat(0.0);
        }
    }
    if l.shape.z > 0.5 {
        let m = unit2(dir + unit2(l.around.zw() - b));
        if dot(v.pt - b, m) > 1e-3 {
            return Vec4::splat(0.0);
        }
    }
    let aa = 1.0 / frame.scale;
    let mut cov = saturate(0.5 - (sd_stub(v.pt, a, b) - l.shape.x) / aa);
    cov *= in_band(v.pt.y, l.clip, l.clip.zw(), frame.scale) * in_band(v.pt.x, l.clipx, l.clipx.zw(), frame.scale);
    let col = pick(frame.dark, l.col_d, l.col_l);
    let alpha = col.w * cov * l.shape.w;
    let c = col.xyz() * alpha;
    vec4(c.x, c.y, c.z, alpha)
}

// ---- filled paths ---------------------------------------------------------------------------------------------
//
// A filled path is one instance (its bounding box) over a run of straight edges in their own buffer;
// curves are flattened on the CPU (vector.rs). Each pixel takes its winding number and its distance
// to the nearest edge: signed by the fill rule, one device pixel of that distance is the edge's
// ramp, so a path is as crisp as a panel at any scale. It is cut to its clip bands as a panel is.

#[repr(C)]
#[derive(Copy, Clone, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct PathInst {
    /// The box round the path (points, y down).
    pub rect: Vec4,
    pub col_d: Vec4,
    pub col_l: Vec4,
    /// first edge, edge count, rule (0 nonzero, 1 even-odd), opacity.
    pub shape: Vec4,
    /// The band it shows in, as a panel's.
    pub clip: Vec4,
    /// The band across, as a panel's.
    pub clipx: Vec4,
}

#[gpu::vertex(ir)]
pub fn path_vs(vid: VertexIndex, iid: InstanceIndex, frame: &Frame, insts: &[PathInst]) -> LineV {
    let p = at(insts, iid.get());
    let reach = 2.0 / frame.scale;
    let pt = p.rect.xy() - vec2(reach, reach) + corner_uv(vid.get()) * (p.rect.zw() + vec2(reach * 2.0, reach * 2.0));
    LineV { pos: Position(clip_pos(pt, frame.place.xy(), frame.view)), pt: pt, inst: Flat(iid.get()) }
}

#[gpu::fragment(ir)]
pub fn path_fs(v: LineV, frame: &Frame, insts: &[PathInst], edges: &[Vec4]) -> Vec4 {
    let p = at(insts, v.inst.0);
    // The edge range travels in float lanes. Beyond 2^24 adjacent offsets alias.
    if !(p.shape.x >= 0.0 && p.shape.y >= 0.0 && p.shape.y <= 16777216.0 - p.shape.x) {
        return vec4(0.0, 0.0, 0.0, 0.0);
    }
    let first = to_u32(p.shape.x);
    let count = to_u32(p.shape.y);
    let q = v.pt;
    let mut winding: i32 = 0i32;
    let mut d: f32 = 1e9;
    for i in 0u32..count {
        let e = at(edges, first + i);
        let a = e.xy();
        let b = e.zw();
        d = d.min(sd_stub(q, a, b));
        let side = (b.x - a.x) * (q.y - a.y) - (q.x - a.x) * (b.y - a.y);
        if a.y <= q.y {
            if b.y > q.y && side > 0.0 {
                winding += 1i32;
            }
        } else if b.y <= q.y && side < 0.0 {
            winding -= 1i32;
        }
    }
    let inside = if p.shape.z > 0.5 { (winding & 1i32) != 0i32 } else { winding != 0i32 };
    let sd = if inside { -d } else { d };
    let mut cov = saturate(0.5 - sd * frame.scale);
    cov *= in_band(q.y, p.clip, p.clip.zw(), frame.scale) * in_band(q.x, p.clipx, p.clipx.zw(), frame.scale);
    let col = pick(frame.dark, p.col_d, p.col_l);
    let alpha = col.w * cov * p.shape.w;
    let c = col.xyz() * alpha;
    vec4(c.x, c.y, c.z, alpha)
}

// ---- HDR / sRGB transfer curves (ports of hdr.rs; its tests pin the curve) ------------------------------------

#[gpu::helper]
fn srgb_decode_one(c: f32) -> f32 {
    let a = c.abs();
    let l = if a <= 0.04045 { a / 12.92 } else { pow((a + 0.055) / 1.055, 2.4) };
    l * sign(c)
}

/// sRGB's curve, extended past 1 (the target is extended-range sRGB-encoded half floats).
#[gpu::helper]
pub fn srgb_decode_ext(c: Vec3) -> Vec3 {
    vec3(srgb_decode_one(c.x), srgb_decode_one(c.y), srgb_decode_one(c.z))
}

#[gpu::helper]
pub(crate) fn srgb_encode_one(l: f32) -> f32 {
    let a = l.abs();
    let c = if a <= 0.0031308 { a * 12.92 } else { 1.055 * pow(a, 1.0 / 2.4) - 0.055 };
    c * sign(l)
}

#[gpu::helper]
pub fn srgb_encode_ext(l: Vec3) -> Vec3 {
    vec3(srgb_encode_one(l.x), srgb_encode_one(l.y), srgb_encode_one(l.z))
}

/// hdr.rs WHITE_NITS: reference white (BT.2408).
pub const HDR_WHITE_NITS: f32 = 203.0;
pub const HDR_HLG_PEAK_NITS: f32 = 1000.0;
pub const HDR_KNEE: f32 = 0.75;

/// The display's headroom this frame (hdr.rs `Frame::headroom`): linear over SDR white, at least 1.
pub fn frame_headroom(f: &Frame) -> f32 {
    frame_headroom_ir(f.textfx.x)
}

#[gpu::helper]
fn frame_headroom_ir(h: f32) -> f32 {
    return if h.is_finite() { h.max(1.0) } else { 1.0 };
}

#[gpu::helper]
pub fn hdr_knee(h: f32) -> f32 {
    (0.75 * h.max(1.0)).min(1.0)
}

/// hdr.rs `tone_map`: identity to the knee, then rolled off so `peak` (0: unknown) lands on the headroom.
#[gpu::helper]
pub fn tone_map(x: f32, peak: f32, headroom: f32) -> f32 {
    let h = headroom.max(1.0);
    if !(x > 0.0) {
        return 0.0;
    }
    let known = peak.is_finite() && peak > 0.0;
    if known && peak <= h {
        return x.min(h);
    }
    let k = hdr_knee(h);
    if x <= k {
        return x;
    }
    let span = h - k;
    let c = if known { 1.0 / span - 1.0 / (peak - k) } else { 1.0 / span };
    let a = x - k;
    if a.is_infinite() {
        return h;
    }
    (k + a / (1.0 + a * c)).min(h)
}

/// hdr.rs `tone_map_rgb`: by the brightest channel, so hue and saturation hold.
#[gpu::helper]
pub fn tone_map_rgb(rgb: Vec3, peak: f32, headroom: f32) -> Vec3 {
    let m = rgb.x.max(rgb.y.max(rgb.z));
    if !(m > 0.0) || !rgb.x.is_finite() || !rgb.y.is_finite() || !rgb.z.is_finite() {
        return vec3(0.0, 0.0, 0.0);
    }
    rgb * (tone_map(m, peak, headroom) / m)
}

#[gpu::helper]
fn pq_linear_one(e: f32) -> f32 {
    let p = pow(saturate(e), 1.0 / 78.84375);
    let nits = 10000.0 * pow((p - 0.8359375).max(0.0) / (18.8515625 - 18.6875 * p), 1.0 / 0.1593017578125);
    nits / 203.0
}

/// hdr.rs `pq_linear`: a PQ signal as linear light over reference white.
#[gpu::helper]
pub fn pq_linear(e: Vec3) -> Vec3 {
    vec3(pq_linear_one(e.x), pq_linear_one(e.y), pq_linear_one(e.z))
}

#[gpu::helper]
fn hlg_scene_one(e: f32) -> f32 {
    let v = saturate(e);
    return if v <= 0.5 { v * v / 3.0 } else { (((v - 0.55991073) / 0.17883277).exp() + 0.28466892) / 12.0 };
}

/// hdr.rs `hlg_scene`, per channel.
#[gpu::helper]
pub fn hlg_scene(e: Vec3) -> Vec3 {
    vec3(hlg_scene_one(e.x), hlg_scene_one(e.y), hlg_scene_one(e.z))
}

/// hdr.rs `hlg_linear`: BT.2100's OOTF for a 1000-nit display (gamma 1.2), on BT.2020 primaries.
#[gpu::helper]
pub fn hlg_linear(e: Vec3) -> Vec3 {
    let s = hlg_scene(e);
    let y = dot(s, vec3(0.2627, 0.6780, 0.0593));
    s * (1000.0 * pow(y.max(0.0), 0.2) / 203.0)
}

/// hdr.rs `bt2020_to_709` (BT.2087).
#[gpu::helper]
pub fn bt2020_to_709(c: Vec3) -> Vec3 {
    vec3(
        1.660491 * c.x - 0.5876411 * c.y - 0.0728499 * c.z,
        -0.1245505 * c.x + 1.1329 * c.y - 0.0083494 * c.z,
        -0.0181508 * c.x - 0.1005789 * c.y + 1.1187297 * c.z,
    )
}

// ---- pictures -------------------------------------------------------------------------------------------------

#[repr(C)]
#[derive(Copy, Clone, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct ImageInst {
    /// x, y, w, h (points).
    pub rect: Vec4,
    /// the texture's width and height (texels), opacity, 1 to filter it smoothly (a glow) rather than
    /// fetch texels.
    pub size: Vec4,
    /// The band it shows in, as a panel's.
    pub clip: Vec4,
    /// The band across, as a panel's.
    pub clipx: Vec4,
    /// a light layer when x > 1: lift the picture under it to up to x times its colour (linear), by heat.
    pub light: Vec4,
    /// an HDR picture when x = 1: premultiplied linear half floats, y its brightest (0: unknown);
    /// tone-mapped to the headroom.
    pub hdr: Vec4,
}

#[derive(Copy, Clone, gpu::Varyings)]
pub struct ImageV {
    pub pos: Position,
    pub uv: Vec2,
    pub y: f32,
    pub inst: Flat<u32>,
    pub x: f32,
}

#[gpu::vertex(ir)]
pub fn image_vs(vid: VertexIndex, iid: InstanceIndex, frame: &Frame, insts: &[ImageInst]) -> ImageV {
    let m = at(insts, iid.get());
    let c = corner_uv(vid.get());
    let pt = m.rect.xy() + c * m.rect.zw();
    ImageV { pos: Position(clip_pos(pt, frame.place.xy(), frame.view)), uv: c, y: pt.y, inst: Flat(iid.get()), x: pt.x }
}

/// Pixel art: the texel under the fragment, fetched (never filtered), so each one is a crisp block with
/// no seam between neighbours at any size or offset.
#[gpu::fragment(ir)]
pub fn image_fs(v: ImageV, frame: &Frame, insts: &[ImageInst], tex: &Texture2d, smp: &Sampler) -> Vec4 {
    let m = at(insts, v.inst.0);
    let size = m.size.xy().max(vec2(1.0, 1.0)).min(vec2(16777216.0, 16777216.0));
    let texel_at = (v.uv * size).floor().max(vec2(0.0, 0.0)).min(size - vec2(1.0, 1.0)).as_ivec2();
    let t = if m.size.w > 0.5 { tex.sample_level(smp, v.uv, 0.0) } else { tex.load(texel_at, 0u32) };
    let cover = m.size.z * in_band(v.y, m.clip, m.clip.zw(), frame.scale) * in_band(v.x, m.clipx, m.clipx.zw(), frame.scale);
    if m.hdr.x > 0.5 {
        // An HDR photo: premultiplied linear light, 1.0 SDR white. Straight, rolled off to the display,
        // then encoded as the target is; SDR colours under the knee come out as an SDR photo's would.
        let lin = if t.w > 0.0 { t.xyz() / t.w } else { vec3(0.0, 0.0, 0.0) };
        let c = srgb_encode_ext(tone_map_rgb(lin, m.hdr.y, frame_headroom_ir(frame.textfx.x)));
        let ah = t.w * cover;
        let out = c * ah;
        return vec4(out.x, out.y, out.z, ah);
    }
    if m.light.x > 1.0 {
        // A light layer over the same picture: its colour c is already drawn here; add what takes it, in
        // linear light, to c times 1 + (gain - 1) * heat. Alpha 0, so over-blending adds and covers nothing.
        let k = 1.0 + (m.light.x - 1.0) * t.w;
        let lifted = srgb_encode_ext(srgb_decode_ext(t.xyz()) * k);
        let diff = (lifted - t.xyz()) * cover;
        return vec4(diff.x, diff.y, diff.z, 0.0);
    }
    let a = t.w * cover;
    let out = t.xyz() * a;
    vec4(out.x, out.y, out.z, a)
}

// ---- live pictures (media/: a Shader's or a Video's latest finished frame) ------------------------------------------

#[repr(C)]
#[derive(Copy, Clone, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct SurfaceInst {
    /// x, y, w, h (points).
    pub rect: Vec4,
    /// corner radius (points), squircle exponent n, opacity, cover (1: cut to the box's shape; the host's
    /// uv says how).
    pub shape: Vec4,
    /// The band it shows in, as a panel's.
    pub clip: Vec4,
    /// The band across, as a panel's.
    pub clipx: Vec4,
    /// the part of the texture shown: u0, v0, u1, v1.
    pub uv: Vec4,
    /// how the texture encodes light: x 0 sRGB (as it is), 1 PQ, 2 HLG; y its brightest (0: unknown);
    /// z 1 BT.2020.
    pub hdr: Vec4,
}

#[derive(Copy, Clone, gpu::Varyings)]
pub struct SurfaceV {
    pub pos: Position,
    pub local: Vec2,
    pub uv: Vec2,
    pub y: f32,
    pub x: f32,
    pub inst: Flat<u32>,
}

#[gpu::vertex(ir)]
pub fn surface_vs(vid: VertexIndex, iid: InstanceIndex, frame: &Frame, insts: &[SurfaceInst]) -> SurfaceV {
    let m = at(insts, iid.get());
    let c = corner_uv(vid.get());
    let pt = m.rect.xy() + c * m.rect.zw();
    SurfaceV {
        pos: Position(clip_pos(pt, frame.place.xy(), frame.view)),
        local: (c * 2.0 - vec2(1.0, 1.0)) * m.rect.zw() * 0.5,
        uv: lerp(m.uv.xy(), m.uv.zw(), c),
        y: pt.y,
        x: pt.x,
        inst: Flat(iid.get()),
    }
}

/// The texture is premultiplied (a shader's picture, stored as its prelude premultiplied it) or opaque (a
/// video frame), and may be brighter than white (EDR): only the corners' coverage, the clip bands and the
/// opacity scale it. An HDR video's frame holds its PQ or HLG signal: decoded to linear light, brought to
/// BT.709 primaries, rolled off to the display's headroom and encoded as the target is.
#[gpu::fragment(ir)]
pub fn surface_fs(v: SurfaceV, frame: &Frame, insts: &[SurfaceInst], tex: &Texture2d, smp: &Sampler) -> Vec4 {
    let m = at(insts, v.inst.0);
    let half_size = m.rect.zw() * 0.5;
    let r = m.shape.x.min(half_size.x.min(half_size.y));
    let d = sd_squircle(v.local, half_size, r.max(1e-3), m.shape.y.max(2.0));
    let cover = saturate(0.5 - d * frame.scale);
    let a = cover * m.shape.z * in_band(v.y, m.clip, m.clip.zw(), frame.scale) * in_band(v.x, m.clipx, m.clipx.zw(), frame.scale);
    let mut t = tex.sample_level(smp, v.uv, 0.0);
    if m.hdr.x > 0.5 {
        let mut lin = if m.hdr.x > 1.5 { hlg_linear(t.xyz()) } else { pq_linear(t.xyz()) };
        if m.hdr.z > 0.5 {
            lin = bt2020_to_709(lin);
        }
        let enc = srgb_encode_ext(tone_map_rgb(lin, m.hdr.y, frame_headroom_ir(frame.textfx.x))) * t.w;
        t = vec4(enc.x, enc.y, enc.z, t.w);
    }
    t * a
}

// ---- sprites --------------------------------------------------------------------------------------------------
//
// Box drawing, block elements, braille, sextants and powerline arrows (boxdraw.rs), one instance a cell,
// drawn from their geometry. The geometry is Ghostty's (src/font/sprite/draw: box.zig, block.zig,
// braille.zig, common.zig, symbols_for_legacy_computing.zig, powerline.zig; github.com/ghostty-org/ghostty,
// MIT), ported from its CPU canvas. Everything Ghostty puts on whole pixels is computed here in integers
// from the cell's whole-pixel size and tested against the pixel, so its coverage is exactly 0 or 1 and a
// line that leaves one cell meets the next with no seam. Arcs, diagonals and the powerline curves are
// distances (in pixels) antialiased over the distance's own screen derivative.

#[repr(C)]
#[derive(Copy, Clone, Default, gpu::Pod, gpu::ShaderStruct)]
pub struct SpriteInst {
    /// the cell: x, y, w, h (device pixels).
    pub rect: IVec4,
    /// kind, a, b (boxdraw.rs `Shape`), a light line's thickness (device pixels).
    pub shape: UVec4,
    /// ink, straight RGBA.
    pub fg: Vec4,
    /// the ground under it, straight RGBA (alpha 0: none).
    pub bg: Vec4,
}

pub const SPRITE_BLOCK: u32 = 1;
pub const SPRITE_SHADE: u32 = 2;
pub const SPRITE_MOSAIC: u32 = 3;
pub const SPRITE_LINES: u32 = 4;
pub const SPRITE_DASH: u32 = 5;
pub const SPRITE_ARC: u32 = 6;
pub const SPRITE_DIAGONAL: u32 = 7;
pub const SPRITE_BRAILLE: u32 = 8;
pub const SPRITE_POWERLINE: u32 = 9;

#[derive(Copy, Clone, gpu::Varyings)]
pub struct SpriteV {
    pub pos: Position,
    pub inst: Flat<u32>,
}

#[gpu::vertex(ir)]
pub fn sprite_vs(vid: VertexIndex, iid: InstanceIndex, frame: &Frame, insts: &[SpriteInst]) -> SpriteV {
    let s = at(insts, iid.get());
    let px = s.rect.xy().as_vec2() + corner_uv(vid.get()) * s.rect.zw().as_vec2();
    SpriteV { pos: Position(clip_pos(px / frame.scale, frame.place.xy(), frame.view)), inst: Flat(iid.get()) }
}

/// Whether the pixel `p` (whole pixels from the cell's top left) is in the box between corners (x0, y0)
/// and (x1, y1), as Ghostty's canvas.box fills it (its corners in either order).
#[gpu::helper]
pub fn sp_box(p: IVec2, x0: i32, y0: i32, x1: i32, y1: i32) -> bool {
    return p.x >= x0.min(x1) && p.x < x0.max(x1) && p.y >= y0.min(y1) && p.y < y0.max(y1);
}

// gpu::helper lowers to_i32 to a scalar cast. Keep the range checks at each caller
// so the GPU and this CPU implementation get the same representable inputs.
fn to_i32(n: u32) -> i32 {
    i32::try_from(n).unwrap_or(i32::MAX)
}

/// Ghostty's Fraction.min and .max (common.zig): where the fraction `f` of `size` falls as a block's start
/// and as its end, rounded so the two halves of an odd size meet (start of the second half = end of the
/// first). `round` is Metal's, half away from zero, as `f32::round`.
#[gpu::helper]
pub fn frac_hi(f: f32, size: i32) -> i32 {
    let extent = ivec2(size.max(0i32), 0i32).as_vec2().x;
    // Largest f32 below 2^31. Clamp before converting on Metal as well as on the CPU.
    let end = (f.max(0.0).min(1.0) * extent).round().min(2147483520.0);
    to_i32(to_u32(end))
}

#[gpu::helper]
pub fn frac_lo(f: f32, size: i32) -> i32 {
    size - frac_hi(1.0 - f, size)
}

/// Coverage of a signed distance `d` (pixels, negative inside), its edge a pixel wide on screen.
#[gpu::helper]
pub fn sp_aa(d: f32) -> f32 {
    let w = length(vec2(dpdx(d), dpdy(d)));
    saturate(0.5 - d / w.max(1e-4))
}

/// box.zig linesChar: up to four arms from the cell's middle, each none, light, heavy or double, joined as
/// Ghostty joins them.
#[gpu::helper]
pub fn sp_lines(p: IVec2, cell_w: i32, cell_h: i32, t: i32, arms: u32) -> bool {
    let up = arms & 3u32;
    let right = (arms >> 2u32) & 3u32;
    let down = (arms >> 4u32) & 3u32;
    let left = (arms >> 6u32) & 3u32;
    let lt = t;
    let hv = 2i32 * t;
    let h_light_top = (cell_h - lt).max(0i32) / 2i32;
    let h_light_bottom = h_light_top + lt;
    let h_heavy_top = (cell_h - hv).max(0i32) / 2i32;
    let h_heavy_bottom = h_heavy_top + hv;
    let h_double_top = (h_light_top - lt).max(0i32);
    let h_double_bottom = h_light_bottom + lt;
    let v_light_left = (cell_w - lt).max(0i32) / 2i32;
    let v_light_right = v_light_left + lt;
    let v_heavy_left = (cell_w - hv).max(0i32) / 2i32;
    let v_heavy_right = v_heavy_left + hv;
    let v_double_left = (v_light_left - lt).max(0i32);
    let v_double_right = v_light_right + lt;

    let up_bottom = if left == 2u32 || right == 2u32 {
        h_heavy_bottom
    } else if left != right || down == up {
        if left == 3u32 || right == 3u32 { h_double_bottom } else { h_light_bottom }
    } else if left == 0u32 && right == 0u32 {
        h_light_bottom
    } else {
        h_light_top
    };
    let down_top = if left == 2u32 || right == 2u32 {
        h_heavy_top
    } else if left != right || up == down {
        if left == 3u32 || right == 3u32 { h_double_top } else { h_light_top }
    } else if left == 0u32 && right == 0u32 {
        h_light_top
    } else {
        h_light_bottom
    };
    let left_right = if up == 2u32 || down == 2u32 {
        v_heavy_right
    } else if up != down || left == right {
        if up == 3u32 || down == 3u32 { v_double_right } else { v_light_right }
    } else if up == 0u32 && down == 0u32 {
        v_light_right
    } else {
        v_light_left
    };
    let right_left = if up == 2u32 || down == 2u32 {
        v_heavy_left
    } else if up != down || right == left {
        if up == 3u32 || down == 3u32 { v_double_left } else { v_light_left }
    } else if up == 0u32 && down == 0u32 {
        v_light_left
    } else {
        v_light_right
    };

    let mut on = false;
    if up == 1u32 {
        on = on || sp_box(p, v_light_left, 0i32, v_light_right, up_bottom);
    }
    if up == 2u32 {
        on = on || sp_box(p, v_heavy_left, 0i32, v_heavy_right, up_bottom);
    }
    if up == 3u32 {
        let lb = if left == 3u32 { h_light_top } else { up_bottom };
        let rb = if right == 3u32 { h_light_top } else { up_bottom };
        on = on || sp_box(p, v_double_left, 0i32, v_light_left, lb) || sp_box(p, v_light_right, 0i32, v_double_right, rb);
    }
    if right == 1u32 {
        on = on || sp_box(p, right_left, h_light_top, cell_w, h_light_bottom);
    }
    if right == 2u32 {
        on = on || sp_box(p, right_left, h_heavy_top, cell_w, h_heavy_bottom);
    }
    if right == 3u32 {
        let tl = if up == 3u32 { v_light_right } else { right_left };
        let bl = if down == 3u32 { v_light_right } else { right_left };
        on = on || sp_box(p, tl, h_double_top, cell_w, h_light_top) || sp_box(p, bl, h_light_bottom, cell_w, h_double_bottom);
    }
    if down == 1u32 {
        on = on || sp_box(p, v_light_left, down_top, v_light_right, cell_h);
    }
    if down == 2u32 {
        on = on || sp_box(p, v_heavy_left, down_top, v_heavy_right, cell_h);
    }
    if down == 3u32 {
        let lt2 = if left == 3u32 { h_light_bottom } else { down_top };
        let rt2 = if right == 3u32 { h_light_bottom } else { down_top };
        on = on || sp_box(p, v_double_left, lt2, v_light_left, cell_h) || sp_box(p, v_light_right, rt2, v_double_right, cell_h);
    }
    if left == 1u32 {
        on = on || sp_box(p, 0i32, h_light_top, left_right, h_light_bottom);
    }
    if left == 2u32 {
        on = on || sp_box(p, 0i32, h_heavy_top, left_right, h_heavy_bottom);
    }
    if left == 3u32 {
        let tr = if up == 3u32 { v_light_left } else { left_right };
        let br = if down == 3u32 { v_light_left } else { left_right };
        on = on || sp_box(p, 0i32, h_double_top, tr, h_light_top) || sp_box(p, 0i32, h_light_bottom, br, h_double_bottom);
    }
    on
}

/// box.zig dashHorizontal / dashVertical: `n` dashes, a horizontal row centred with half gaps at both
/// ends, a vertical column from the top with a whole gap at the foot; spare pixels widen the first dashes.
#[gpu::helper]
pub fn sp_dash(p: IVec2, cell_w: i32, cell_h: i32, t: i32, n: u32, b: u32) -> bool {
    let vert = (b & 1u32) != 0u32;
    let thick = if (b & 2u32) != 0u32 { 2i32 * t } else { t };
    let g = b >> 2u32;
    let want = if g == 0u32 {
        t.max(4i32)
    } else if g == 1u32 {
        t
    } else {
        2i32 * t
    };
    let len = if vert { cell_h } else { cell_w };
    let across = if vert { cell_w } else { cell_h };
    let q = if vert { p.yx() } else { p };
    let count = to_i32(n.max(1u32).min(4u32));
    if len < 2i32 * count {
        let y0 = (across - t).max(0i32) / 2i32;
        return sp_box(q, 0i32, y0, len, y0 + t);
    }
    let gap = want.min(len / (2i32 * count));
    let total = len - count * gap;
    let dash = total / count;
    let extra = total - dash * count;
    let y0 = (across - thick).max(0i32) / 2i32;
    let mut x = if vert { 0i32 } else { gap / 2i32 };
    let mut on = false;
    for i in 0u32..4u32 {
        let ii = to_i32(i);
        if ii < count {
            let x1 = x + dash + if ii < extra { 1i32 } else { 0i32 };
            on = on || sp_box(q, x, y0, x1, y0 + thick);
            x = x1 + gap;
        }
    }
    on
}

/// braille.zig: two columns of four square dots, Ghostty's whole-pixel layout of dot, spacing and margins.
#[gpu::helper]
pub fn sp_braille(p: IVec2, cell_w: i32, cell_h: i32, bits: u32) -> bool {
    let mut w = (cell_w / 4i32).min(cell_h / 8i32);
    let mut xs = cell_w / 4i32;
    let mut ys = cell_h / 8i32;
    let mut xm = xs / 2i32;
    let mut ym = ys / 2i32;
    let mut xl = cell_w - 2i32 * xm - xs - 2i32 * w;
    let mut yl = cell_h - 2i32 * ym - 3i32 * ys - 4i32 * w;
    if xl >= 2i32 && yl >= 4i32 && w == 0i32 {
        w += 1i32;
        xl -= 2i32;
        yl -= 4i32;
    }
    if xl >= 2i32 && xm == 0i32 {
        xm = 1i32;
        xl -= 2i32;
    }
    if yl >= 2i32 && ym == 0i32 {
        ym = 1i32;
        yl -= 2i32;
    }
    if xl >= 1i32 {
        xs += 1i32;
        xl -= 1i32;
    }
    if yl >= 3i32 {
        ys += 1i32;
        yl -= 3i32;
    }
    if xl >= 2i32 {
        xm += 1i32;
        xl -= 2i32;
    }
    if yl >= 2i32 {
        ym += 1i32;
        yl -= 2i32;
    }
    if xl >= 2i32 && yl >= 4i32 {
        w += 1i32;
    }
    let x0 = xm;
    let x1 = xm + w + xs;
    // Dots in bit order: tl, ul, ll, tr, ur, lr, bl, br (the code point's own).
    let mut on = false;
    for i in 0u32..8u32 {
        let col = if i < 3u32 || i == 6u32 { x0 } else { x1 };
        let row = if i < 3u32 {
            to_i32(i)
        } else if i < 6u32 {
            to_i32(i - 3u32)
        } else {
            3i32
        };
        let y = ym + row * (w + ys);
        on = on || (((bits >> i) & 1u32) != 0u32 && sp_box(p, col, y, col + w, y + w));
    }
    on
}

/// box.zig arc: a light line from the middle of one edge, down a straight piece, round a cubic (control
/// points a quarter of the radius from the centre) and out to the middle of the next edge. `corner`: 0 tl,
/// 1 tr, 2 bl, 3 br, the corner it bends toward (Ghostty's names: ╭ is .br). Returns the distance to the
/// stroke's middle, pixels.
#[gpu::helper]
pub fn sp_arc(p: Vec2, cell_w: i32, cell_h: i32, t: i32, corner: u32) -> f32 {
    let cell = ivec2(cell_w, cell_h).as_vec2();
    let fw = cell.x;
    let fh = cell.y;
    let ft = ivec2(t, 0i32).as_vec2().x;
    let start = ivec2((cell_w - t).max(0i32) / 2i32, (cell_h - t).max(0i32) / 2i32).as_vec2();
    let cx = start.x + ft * 0.5;
    let cy = start.y + ft * 0.5;
    let r = fw.min(fh) * 0.5;
    let s = 0.25;
    let sx = if (corner & 1u32) != 0u32 { 1.0 } else { -1.0 };
    let sy = if (corner & 2u32) != 0u32 { 1.0 } else { -1.0 };
    let ey = if sy > 0.0 { fh } else { 0.0 };
    let ex = if sx > 0.0 { fw } else { 0.0 };
    let p0 = vec2(cx, cy + sy * r);
    let p1 = vec2(cx, cy + sy * s * r);
    let p2 = vec2(cx + sx * s * r, cy);
    let p3 = vec2(cx + sx * r, cy);
    let mut d = sd_stub(p, vec2(cx, ey), p0).min(sd_stub(p, p3, vec2(ex, cy)));
    let mut prev = p0;
    for i in 1u32..25u32 {
        let u = to_f32(i) / 24.0;
        let v = 1.0 - u;
        let q = p0 * (v * v * v) + p1 * (3.0 * v * v * u) + p2 * (3.0 * v * u * u) + p3 * (u * u * u);
        d = d.min(sd_stub(p, prev, q));
        prev = q;
    }
    d
}

#[gpu::helper]
pub fn sprite_cov(s: SpriteInst, ip: IVec2) -> f32 {
    let kind = s.shape.x;
    let a = s.shape.y;
    let b = s.shape.z;
    let t = to_i32(s.shape.w.max(1u32).min(65535u32));
    let cell_w = s.rect.z.max(0i32).min(65535i32);
    let cell_h = s.rect.w.max(0i32).min(65535i32);
    let p = ip.as_vec2() + vec2(0.5, 0.5);
    let cell = ivec2(cell_w, cell_h).as_vec2();
    let fw = cell.x;
    let fh = cell.y;
    let ft = ivec2(t, 0i32).as_vec2().x;
    if kind == 2u32 {
        return to_f32(a) / 255.0;
    }
    if kind == 1u32 {
        // block.zig blockShade: a side's share rounded to whole pixels, flush to that side.
        let f = to_f32(b) / 8.0;
        let w = frac_hi(f, cell_w);
        let h = frac_hi(f, cell_h);
        let on = if a == 0u32 {
            sp_box(ip, 0i32, 0i32, w, cell_h)
        } else if a == 1u32 {
            sp_box(ip, cell_w - w, 0i32, cell_w, cell_h)
        } else if a == 2u32 {
            sp_box(ip, 0i32, 0i32, cell_w, h)
        } else {
            sp_box(ip, 0i32, cell_h - h, cell_w, cell_h)
        };
        return if on { 1.0 } else { 0.0 };
    }
    if kind == 3u32 {
        // Quadrants (block.zig) and sextants (symbols_for_legacy_computing.zig): common.zig `fill` of halves
        // and thirds.
        let rows = to_f32(b);
        let mut on = false;
        for i in 0u32..6u32 {
            let c = to_f32(i % 2u32);
            let r = to_f32(i / 2u32);
            on = on
                || (((a >> i) & 1u32) != 0u32
                    && sp_box(
                        ip,
                        frac_lo(c * 0.5, cell_w),
                        frac_lo(r / rows, cell_h),
                        frac_hi((c + 1.0) * 0.5, cell_w),
                        frac_hi((r + 1.0) / rows, cell_h),
                    ));
        }
        return if on { 1.0 } else { 0.0 };
    }
    if kind == 4u32 {
        return if sp_lines(ip, cell_w, cell_h, t, a) { 1.0 } else { 0.0 };
    }
    if kind == 5u32 {
        return if sp_dash(ip, cell_w, cell_h, t, a, b) { 1.0 } else { 0.0 };
    }
    if kind == 8u32 {
        return if sp_braille(ip, cell_w, cell_h, a) { 1.0 } else { 0.0 };
    }
    if kind == 6u32 {
        return sp_aa(sp_arc(p, cell_w, cell_h, t, a) - ft * 0.5);
    }
    if kind == 7u32 {
        // box.zig lightDiagonal*: corner to corner, overshooting each by half a pixel along the slope.
        let slx = 1.0f32.min(fw / fh);
        let sly = 1.0f32.min(fh / fw);
        let d1 = sd_stub(p, vec2(fw + 0.5 * slx, -0.5 * sly), vec2(-0.5 * slx, fh + 0.5 * sly));
        let d2 = sd_stub(p, vec2(-0.5 * slx, -0.5 * sly), vec2(fw + 0.5 * slx, fh + 0.5 * sly));
        let d = (if (a & 1u32) != 0u32 { d1 } else { 1e9 }).min(if (a & 2u32) != 0u32 { d2 } else { 1e9 });
        return sp_aa(d - ft * 0.5);
    }
    if kind == 9u32 {
        // powerline.zig: E0B0 a solid triangle, E0B1 its outline as a light chevron, E0B4 a solid half disc
        // (a capsule against the left edge), E0B5 the same stroked inside its edge; b mirrors them (E0B2,
        // E0B3, E0B6, E0B7).
        let q = if b != 0u32 { vec2(fw - p.x, p.y) } else { p };
        if a == 0u32 {
            return sp_aa(sd_quad(q, vec2(0.0, 0.0), vec2(fw, fh * 0.5), vec2(0.0, fh), vec2(0.0, 0.0)));
        }
        if a == 1u32 {
            return sp_aa(sd_stub(q, vec2(0.0, 0.0), vec2(fw, fh * 0.5)).min(sd_stub(q, vec2(fw, fh * 0.5), vec2(0.0, fh))) - ft * 0.5);
        }
        let r = fw.min(fh * 0.5);
        let d = sd_stub(q, vec2(0.0, r), vec2(0.0, fh - r)) - r;
        if a == 4u32 {
            return sp_aa(d);
        }
        return sp_aa(d) * sp_aa(-(d + ft));
    }
    0.0
}

#[gpu::fragment(ir)]
pub fn sprite_fs(v: SpriteV, insts: &[SpriteInst]) -> Vec4 {
    let s = at(insts, v.inst.0);
    // The pixel this fragment is, whole pixels from the cell's top left (the position is the pixel's centre).
    let offset = v.pos.0.xy().floor() - s.rect.xy().as_vec2();
    let ip = offset.max(vec2(-65535.0, -65535.0)).min(vec2(65535.0, 65535.0)).as_ivec2();
    let cov = sprite_cov(s, ip);
    let fa = s.fg.w * cov;
    let ga = s.bg.w * (1.0 - fa);
    let c = s.fg.xyz() * fa + s.bg.xyz() * ga;
    vec4(c.x, c.y, c.z, fa + ga)
}

// ---- text -----------------------------------------------------------------------------------------------------

#[derive(Copy, Clone, gpu::Varyings)]
pub struct GlyphV {
    pub pos: Position,
    pub uv: Vec2,
    pub color: Vec4,
    pub dark: f32,
    pub colour: f32,
    pub clip: Flat<Vec4>,
    pub y: f32,
    pub fade: Flat<Vec2>,
    pub outline: Flat<f32>,
    pub banding: Flat<Vec4>,
    pub gdata: Flat<UVec4>,
    pub x: f32,
    pub clipx: Flat<Vec4>,
}

/// Dynamic dilation (SlugDilate): returns `vec4(tex_out.x, tex_out.y, vpos.x, vpos.y)` so both the
/// em-space sample coordinates and the dilated vertex position cross the shader IR cleanly.
#[gpu::helper]
fn slug_dilate_ir(pos: Vec4, tex: Vec2, jac: Vec4, m0: Vec4, m1: Vec4, m3: Vec4, dim: Vec2) -> Vec4 {
    if !(dot(pos.zw(), pos.zw()) > 0.0) {
        return vec4(tex.x, tex.y, pos.x, pos.y);
    }
    let n = normalize(pos.zw());
    let s = dot(m3.xy(), pos.xy()) + m3.w;
    let t = dot(m3.xy(), n);

    let u = (s * dot(m0.xy(), n) - t * (dot(m0.xy(), pos.xy()) + m0.w)) * dim.x;
    let v = (s * dot(m1.xy(), n) - t * (dot(m1.xy(), pos.xy()) + m1.w)) * dim.y;

    let s2 = s * s;
    let st = s * t;
    let uv = u * u + v * v;
    let den = uv - st * st;
    if den == 0.0 || !den.is_finite() {
        return vec4(tex.x, tex.y, pos.x, pos.y);
    }
    let d = pos.zw() * (s2 * (st + uv.sqrt()) / den);

    let vp = pos.xy() + d;
    vec4(tex.x + dot(d, jac.xy()), tex.y + dot(d, jac.zw()), vp.x, vp.y)
}

/// Dynamic dilation (SlugDilate): moves the vertex `pos.xy` along its outward normal `pos.zw` so every edge
/// of the quad is half a pixel further out than the glyph's, whatever the transform `m0 m1 m3` (rows of the
/// object-to-clip matrix) and the viewport `dim` (pixels). Returns the em-space sample coordinates for the
/// moved vertex and writes the moved vertex to `vpos`; `jac` is the inverse Jacobian from object space to
/// em space.
pub fn slug_dilate(pos: Vec4, tex: Vec2, jac: Vec4, m0: Vec4, m1: Vec4, m3: Vec4, dim: Vec2, vpos: &mut Vec2) -> Vec2 {
    let res = slug_dilate_ir(pos, tex, jac, m0, m1, m3, dim);
    *vpos = res.zw();
    res.xy()
}

/// Device pixels to a point for an outline glyph: the eased zoom's, so its edges are half a pixel out at
/// every step.
pub fn live_px(frame: &Frame) -> f32 {
    live_px_ir(frame.live, frame.scale)
}

#[gpu::helper]
fn live_px_ir(live: f32, scale: f32) -> f32 {
    return if live > 0.0 { live } else { scale };
}

/// `p` turned by `angle` radians about `m`, clockwise (y down).
#[gpu::helper]
fn turned(p: Vec2, m: Vec2, angle: f32) -> Vec2 {
    let d = p - m;
    let sn = angle.sin();
    let cs = angle.cos();
    m + vec2(d.x * cs - d.y * sn, d.x * sn + d.y * cs)
}

#[gpu::vertex(ir)]
pub fn glyph_vs(vid: VertexIndex, iid: InstanceIndex, frame: &Frame, insts: &[GlyphInst]) -> GlyphV {
    let g = at(insts, iid.get());
    let s = frame.time - g.anim.x;
    let mut a = 0.0;
    let mut rise = 0.0;
    if s >= 0.0 {
        // Step response of a critically damped spring: 0 at birth, settling to 1 with no overshoot.
        let x = g.anim.y * s;
        let k = 1.0 - (1.0 + x) * (-x).exp();
        a = k;
        rise = g.anim.z * (1.0 - k);
    }
    let c = corner_uv(vid.get());
    let col = pick(frame.dark, g.col_d, g.col_l);
    let out_color = vec4(col.x, col.y, col.z, col.w * a * g.anim.w);
    if g.kind.w > 0.5 {
        // Outline glyph (a brand mark, icons.rs): the quad is its em box (uv, the top-left corner then the
        // bottom-right) shown on rect. Object space is em space; the rows take it to clip space (points to
        // ndc, y flipped), and each corner's normal points out of the box (`span` is negative in y: ems go
        // up, points down).
        let em = lerp(g.uv.xy(), g.uv.zw(), c);
        let span = g.uv.zw() - g.uv.xy();
        let n = span.sign() * (c * 2.0 - vec2(1.0, 1.0));
        let sc = g.rect.zw() / (span.sign() * span.abs().max(vec2(1e-6, 1e-6)));
        let top = g.rect.xy() + vec2(0.0, rise) - g.uv.xy() * sc;
        let m0 = vec4(2.0 * sc.x / frame.view.x, 0.0, 0.0, 2.0 * (top.x - frame.place.x) / frame.view.x - 1.0);
        let m1 = vec4(0.0, -2.0 * sc.y / frame.view.y, 0.0, 1.0 - 2.0 * (top.y - frame.place.y) / frame.view.y);
        let m3 = vec4(0.0, 0.0, 0.0, 1.0);
        let dim = frame.view * live_px_ir(frame.live, frame.scale) / (1.0 + 2.0 * frame.slug.w);
        let dilated = slug_dilate_ir(vec4(em.x, em.y, n.x, n.y), em, vec4(1.0, 0.0, 0.0, 1.0), m0, m1, m3, dim);
        let out_uv = dilated.xy();
        let vpos = dilated.zw();
        let mut out_pos = vec4(vpos.x * m0.x + m0.w, vpos.y * m1.y + m1.w, 0.0, 1.0);
        let mut out_y = top.y + vpos.y * sc.y;
        let mut out_x = top.x + vpos.x * sc.x;
        // A turned mark (the tree's disclosure chevron): its dilated corners turned about its middle,
        // clockwise (y down). The em coordinates ride along, so the outline turns whole.
        if g.clip.z != 0.0 {
            let m = g.rect.xy() + g.rect.zw() * 0.5 + vec2(0.0, rise);
            let q = turned(vec2(out_x, out_y), m, g.clip.z);
            out_pos = clip_pos(q, frame.place.xy(), frame.view);
            out_x = q.x;
            out_y = q.y;
        }
        return GlyphV {
            pos: Position(out_pos),
            uv: out_uv,
            color: out_color,
            dark: frame.dark,
            colour: g.kind.x,
            clip: Flat(g.clip),
            y: out_y,
            fade: Flat(g.fade.xy()),
            outline: Flat(g.kind.w),
            banding: Flat(g.band),
            gdata: Flat(g.gdata),
            x: out_x,
            clipx: Flat(g.clipx),
        };
    }
    let mut pt = g.rect.xy() + c * g.rect.zw() + vec2(0.0, rise);
    // A turned bitmap (a disclosure chevron): its corners turned about its middle, clockwise (y down).
    if g.clip.z != 0.0 {
        let m = g.rect.xy() + g.rect.zw() * 0.5 + vec2(0.0, rise);
        pt = turned(pt, m, g.clip.z);
    }
    GlyphV {
        pos: Position(clip_pos(pt, frame.place.xy(), frame.view)),
        uv: lerp(g.uv.xy(), g.uv.zw(), c),
        color: out_color,
        dark: frame.dark,
        colour: g.kind.x,
        clip: Flat(g.clip),
        y: pt.y,
        fade: Flat(g.fade.xy()),
        outline: Flat(g.kind.w),
        banding: Flat(g.band),
        gdata: Flat(g.gdata),
        x: pt.x,
        clipx: Flat(g.clipx),
    }
}

/// The root eligibility code of a sample-relative quadratic Bézier from the signs of its three y (or x)
/// coordinates: bit 0 set: the first root counts, bit 8: the second does (SlugPixelShader.hlsl
/// CalcRootCode).
#[gpu::helper]
pub fn slug_root_code(y1: f32, y2: f32, y3: f32) -> u32 {
    let i1 = asuint(y1) >> 31u32;
    let i2 = asuint(y2) >> 30u32;
    let i3 = asuint(y3) >> 29u32;

    let mut shift = (i2 & 2u32) | (i1 & 0xFFFF_FFFDu32);
    shift = (i3 & 4u32) | (shift & 0xFFFF_FFFBu32);

    (0x2E74u32 >> shift) & 0x0101u32
}

/// Where the curve crosses y = 0 (SolveHorizPoly; its quadratic is a t^2 - 2 b t + c): the x coordinates
/// at the two roots. A nearly linear polynomial solves -2 b t + c = 0 instead; the divisions are guarded so
/// no infinity is made.
#[gpu::helper]
pub fn slug_solve_horiz(p12: Vec4, p3: Vec2) -> Vec2 {
    let a = p12.xy() - p12.zw() * 2.0 + p3;
    let b = p12.xy() - p12.zw();
    let lin = a.y.abs() < 1.0 / 65536.0;
    let ra = 1.0 / if lin { 1.0 } else { a.y };
    let rb = 0.5 / if b.y == 0.0 { 1.0 } else { b.y };

    let d = (b.y * b.y - a.y * p12.y).max(0.0).sqrt();
    let t1 = if lin { p12.y * rb } else { (b.y - d) * ra };
    let t2 = if lin { t1 } else { (b.y + d) * ra };

    vec2((a.x * t1 - b.x * 2.0) * t1 + p12.x, (a.x * t2 - b.x * 2.0) * t2 + p12.x)
}

/// Where the curve crosses x = 0 (SolveVertPoly): the y coordinates at the two roots.
#[gpu::helper]
pub fn slug_solve_vert(p12: Vec4, p3: Vec2) -> Vec2 {
    let a = p12.xy() - p12.zw() * 2.0 + p3;
    let b = p12.xy() - p12.zw();
    let lin = a.x.abs() < 1.0 / 65536.0;
    let ra = 1.0 / if lin { 1.0 } else { a.x };
    let rb = 0.5 / if b.x == 0.0 { 1.0 } else { b.x };

    let d = (b.x * b.x - a.x * p12.x).max(0.0).sqrt();
    let t1 = if lin { p12.x * rb } else { (b.x - d) * ra };
    let t2 = if lin { t1 } else { (b.x + d) * ra };

    vec2((a.y * t1 - b.y * 2.0) * t1 + p12.y, (a.y * t2 - b.y * 2.0) * t2 + p12.y)
}

// slug::pack_into writes at most 16 bands per axis. Bound the float before the GPU conversion.
#[gpu::helper]
fn slug_band(render: Vec2, band_tf: Vec4, gd: UVec4) -> UVec2 {
    let pos = render * band_tf.xy() + band_tf.zw();
    let x = to_u32(pos.x.max(0.0).min(to_f32(gd.y.min(15u32))));
    let y = to_u32(pos.y.max(0.0).min(to_f32(gd.z.min(15u32))));
    uvec2(x, y)
}

/// The coverage of the pixel centred at em-space `render` (SlugRender): casts a horizontal and a vertical
/// ray through the glyph's curves, reading only the curves of the band the pixel is in, and blends the two
/// estimates by how near each ray's nearest edge is. `ppem` is the pixels to the em on each axis; `gd` is
/// the glyph's `gdata`. The band buffer holds, from gd.x, a (count, list offset) pair per horizontal band
/// then per vertical one, then the lists of curve indices into `curves` (two Vec4s a curve: p1 p2, then
/// p3), sorted so a ray can stop at the first curve left of it. The outline winds counter-clockwise (ink on
/// the left of every edge), so a root of the first kind is a left edge going down (horizontal ray) or a top
/// edge going left (vertical ray), the second kind the opposite sides: `embolden` pixels moves each edge
/// that far out, as the font smoothing of the system's bitmaps does at small sizes.
pub fn slug_render(curves: &[Vec4], bands: &[u32], render: Vec2, band_tf: Vec4, gd: UVec4, ppem: Vec2, embolden: f32) -> f32 {
    let e = embolden;
    let band_ix = slug_band(render, band_tf, gd);
    let band_base = gd.x;
    let rr = vec4(render.x, render.y, render.x, render.y);

    let mut xcov = 0.0;
    let mut xwgt: f32 = 0.0;
    let hb = band_base + 2u32 * band_ix.y;
    let hcount = at(bands, hb);
    let hlist = band_base + at(bands, hb + 1u32);
    for i in 0u32..hcount {
        let slot = at(bands, hlist + i);
        let p12 = at(curves, slot) - rr;
        let p3 = at(curves, slot + 1u32).xy() - render;

        if p12.x.max(p12.z).max(p3.x) * ppem.x < -0.5 - e {
            break;
        }

        let code = slug_root_code(p12.y, p12.w, p3.y);
        if code != 0u32 {
            let r = slug_solve_horiz(p12, p3) * ppem.x;
            if (code & 1u32) != 0u32 {
                let x = r.x - e;
                xcov += saturate(x + 0.5);
                xwgt = xwgt.max(saturate(1.0 - x.abs() * 2.0));
            }
            if code > 1u32 {
                let x = r.y + e;
                xcov -= saturate(x + 0.5);
                xwgt = xwgt.max(saturate(1.0 - x.abs() * 2.0));
            }
        }
    }

    let mut ycov = 0.0;
    let mut ywgt: f32 = 0.0;
    let vb = band_base + 2u32 * (gd.z.min(15u32) + 1u32 + band_ix.x);
    let vcount = at(bands, vb);
    let vlist = band_base + at(bands, vb + 1u32);
    for j in 0u32..vcount {
        let slot = at(bands, vlist + j);
        let p12 = at(curves, slot) - rr;
        let p3 = at(curves, slot + 1u32).xy() - render;

        if p12.y.max(p12.w).max(p3.y) * ppem.y < -0.5 - e {
            break;
        }

        let code = slug_root_code(p12.x, p12.z, p3.x);
        if code != 0u32 {
            let r = slug_solve_vert(p12, p3) * ppem.y;
            if (code & 1u32) != 0u32 {
                let y = r.x + e;
                ycov -= saturate(y + 0.5);
                ywgt = ywgt.max(saturate(1.0 - y.abs() * 2.0));
            }
            if code > 1u32 {
                let y = r.y - e;
                ycov += saturate(y + 0.5);
                ywgt = ywgt.max(saturate(1.0 - y.abs() * 2.0));
            }
        }
    }

    // Absolute values make either winding convention work (CalcCoverage; nonzero fill).
    let coverage = ((xcov * xwgt + ycov * ywgt).abs() / (xwgt + ywgt).max(1.0 / 65536.0)).max(xcov.abs().min(ycov.abs()));
    saturate(coverage)
}

#[gpu::fragment(ir)]
pub fn glyph_fs(v: GlyphV, frame: &Frame, atlas: &Texture2d, smp: &Sampler, curves: &[Vec4], bands: &[u32]) -> Vec4 {
    // The em box's size in pixels from the sample coordinates' derivatives (uniform control flow: before any branch).
    let fw = dpdx(v.uv).abs() + dpdy(v.uv).abs();
    if v.outline.0 > 0.5 {
        let ppem = vec2(1.0, 1.0) / fw.max(vec2(1e-9, 1e-9));
        let e = (0.5 * (ppem.x + ppem.y) * frame.slug.x).min(frame.slug.w);
        let render = v.uv;
        let band_tf = v.banding.0;
        let gd = v.gdata.0;
        let band_ix = slug_band(render, band_tf, gd);
        let band_base = gd.x;
        let rr = vec4(render.x, render.y, render.x, render.y);

        let mut xcov = 0.0;
        let mut xwgt: f32 = 0.0;
        let hb = band_base + 2u32 * band_ix.y;
        let hcount = at(bands, hb);
        let hlist = band_base + at(bands, hb + 1u32);
        for i in 0u32..hcount {
            let slot = at(bands, hlist + i);
            let p12 = at(curves, slot) - rr;
            let p3 = at(curves, slot + 1u32).xy() - render;
            if p12.x.max(p12.z).max(p3.x) * ppem.x < -0.5 - e {
                break;
            }
            let code = slug_root_code(p12.y, p12.w, p3.y);
            if code != 0u32 {
                let r = slug_solve_horiz(p12, p3) * ppem.x;
                if (code & 1u32) != 0u32 {
                    let x = r.x - e;
                    xcov += saturate(x + 0.5);
                    xwgt = xwgt.max(saturate(1.0 - x.abs() * 2.0));
                }
                if code > 1u32 {
                    let x = r.y + e;
                    xcov -= saturate(x + 0.5);
                    xwgt = xwgt.max(saturate(1.0 - x.abs() * 2.0));
                }
            }
        }

        let mut ycov = 0.0;
        let mut ywgt: f32 = 0.0;
        let vb = band_base + 2u32 * (gd.z.min(15u32) + 1u32 + band_ix.x);
        let vcount = at(bands, vb);
        let vlist = band_base + at(bands, vb + 1u32);
        for j in 0u32..vcount {
            let slot = at(bands, vlist + j);
            let p12 = at(curves, slot) - rr;
            let p3 = at(curves, slot + 1u32).xy() - render;
            if p12.y.max(p12.w).max(p3.y) * ppem.y < -0.5 - e {
                break;
            }
            let code = slug_root_code(p12.x, p12.z, p3.x);
            if code != 0u32 {
                let r = slug_solve_vert(p12, p3) * ppem.y;
                if (code & 1u32) != 0u32 {
                    let y = r.x + e;
                    ycov -= saturate(y + 0.5);
                    ywgt = ywgt.max(saturate(1.0 - y.abs() * 2.0));
                }
                if code > 1u32 {
                    let y = r.y - e;
                    ycov += saturate(y + 0.5);
                    ywgt = ywgt.max(saturate(1.0 - y.abs() * 2.0));
                }
            }
        }

        let cov = saturate(((xcov * xwgt + ycov * ywgt).abs() / (xwgt + ywgt).max(1.0 / 65536.0)).max(xcov.abs().min(ycov.abs())));
        // Gamma on the coverage per appearance, its own: this is exact geometric coverage, not the platform's smoothing.
        let go = if v.dark > 0.5 { frame.slug.y } else { frame.slug.z };
        let px = live_px_ir(frame.live, frame.scale);
        let clipped = cov * in_band(v.y, v.clip.0, v.fade.0, px) * in_band(v.x, v.clipx.0, v.clipx.0.zw(), px);
        let ao = pow(clipped, go) * v.color.w;
        let c = v.color.xyz() * ao;
        return vec4(c.x, c.y, c.z, ao);
    }
    // The atlas is premultiplied RGBA: a colour glyph's own pixels, or a plain glyph's coverage as white.
    let t = atlas.sample_level(smp, v.uv, 0.0)
        * in_band(v.y, v.clip.0, v.fade.0, frame.scale)
        * in_band(v.x, v.clipx.0, v.clipx.0.zw(), frame.scale);
    if v.colour > 0.5 {
        return t * v.color.w;
    }
    // Coverage is gamma-adjusted per appearance: light text on dark reads thin and is boosted, dark on light is thinned.
    let g = if v.dark > 0.5 { frame.tune.x } else { frame.tune.y };
    let a = pow(t.w, g) * v.color.w;
    let c = v.color.xyz() * a;
    vec4(c.x, c.y, c.z, a)
}

/// Linked shader module for all harness rendering passes.
pub const MODULE: ShaderModule<'static> = ShaderModule {
    structs: &[
        Frame::IR,
        PanelInst::IR,
        LineInst::IR,
        GlyphInst::IR,
        PathInst::IR,
        ImageInst::IR,
        SurfaceInst::IR,
        SpriteInst::IR,
    ],
    helpers: &[
        corner_uv::IR,
        to_ndc::IR,
        clip_pos::IR,
        sd_squircle::IR,
        sd_seg::IR,
        sd_quad_step::IR,
        sd_quad_cross::IR,
        sd_quad::IR,
        caret_blink::IR,
        pick::IR,
        in_band::IR,
        corner_bit::IR,
        panel_shade_ir::IR,
        unit2::IR,
        sd_stub::IR,
        srgb_decode_one::IR,
        srgb_decode_ext::IR,
        srgb_encode_one::IR,
        srgb_encode_ext::IR,
        frame_headroom_ir::IR,
        hdr_knee::IR,
        tone_map::IR,
        tone_map_rgb::IR,
        pq_linear_one::IR,
        pq_linear::IR,
        hlg_scene_one::IR,
        hlg_scene::IR,
        hlg_linear::IR,
        bt2020_to_709::IR,
        sp_box::IR,
        frac_hi::IR,
        frac_lo::IR,
        sp_aa::IR,
        sp_lines::IR,
        sp_dash::IR,
        sp_braille::IR,
        sp_arc::IR,
        sprite_cov::IR,
        slug_dilate_ir::IR,
        live_px_ir::IR,
        turned::IR,
        slug_root_code::IR,
        slug_solve_horiz::IR,
        slug_solve_vert::IR,
        slug_band::IR,
    ],
    entries: &[
        IrEntry {
            desc: &panel_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("PanelInst")],
            body: panel_vs::IR_BODY,
        },
        IrEntry {
            desc: &panel_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("PanelInst")],
            body: panel_fs::IR_BODY,
        },
        IrEntry {
            desc: &line_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("LineInst")],
            body: line_vs::IR_BODY,
        },
        IrEntry {
            desc: &line_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("LineInst")],
            body: line_fs::IR_BODY,
        },
        IrEntry {
            desc: &path_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("PathInst")],
            body: path_vs::IR_BODY,
        },
        IrEntry {
            desc: &path_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("PathInst"), IrTy::Vec4],
            body: path_fs::IR_BODY,
        },
        IrEntry {
            desc: &image_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("ImageInst")],
            body: image_vs::IR_BODY,
        },
        IrEntry {
            desc: &image_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("ImageInst"), IrTy::Void, IrTy::Void],
            body: image_fs::IR_BODY,
        },
        IrEntry {
            desc: &surface_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("SurfaceInst")],
            body: surface_vs::IR_BODY,
        },
        IrEntry {
            desc: &surface_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("SurfaceInst"), IrTy::Void, IrTy::Void],
            body: surface_fs::IR_BODY,
        },
        IrEntry {
            desc: &sprite_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("SpriteInst")],
            body: sprite_vs::IR_BODY,
        },
        IrEntry {
            desc: &sprite_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("SpriteInst")],
            body: sprite_fs::IR_BODY,
        },
        IrEntry {
            desc: &glyph_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("GlyphInst")],
            body: glyph_vs::IR_BODY,
        },
        IrEntry {
            desc: &glyph_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Frame"), IrTy::Void, IrTy::Void, IrTy::Vec4, IrTy::U32],
            body: glyph_fs::IR_BODY,
        },
    ],
};
