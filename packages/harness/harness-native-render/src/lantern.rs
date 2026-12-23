//! A `Lantern` (harness-native-ui-text-api, prims.flecs `ui.Lamp`): a paper lantern hanging in the middle of a pane
//! with nothing in it yet, lit, its light flickering a little and falling on the ground under it. Pixel art, as the
//! step items are (block.rs): one small picture on the plain ground, a few flat shades, its glow dithered. Drawn
//! here, never read from a file.
//!
//! The candle's level changes a few times a second in three steps (steady mostly, a dip now and then); with it the
//! paper's brightness, the halo's reach and the pool of light under it. It lights when it first shows and, put out (the
//! first message), its flame sinks and it fades: never there or gone in a frame. The host draws it at its calm rate while it is
//! in view. In the light appearance it draws nothing: a lit lantern on paper is no light at all.
use crate::draw::Draw;
use crate::numeric::{to_f32, to_u32, to_u8, to_usize};
use crate::pack::ImageInst;
use std::rc::Rc;

/// The picture's size in texels, and points a texel.
const W: usize = 72;
const H: usize = 84;
const TEXEL: f32 = 3.0;
/// Steps of the flame a second.
const FPS: f32 = 7.0;
/// Where the lantern's middle is, and its body's half width and half height.
const CX: f32 = 36.0;
const CY: f32 = 36.0;
const RX: f32 = 13.5;
const RY: f32 = 16.5;

fn hash(n: u32) -> f32 {
    let mut h = n.wrapping_mul(0x9E37_79B1) ^ 0x85EB_CA6B;
    h ^= h >> 15;
    h = h.wrapping_mul(0x2C1B_3C6D);
    h ^= h >> 12;
    to_f32(h >> 8) / 16_777_216.0
}

/// The flame's level at `step`: full mostly, a little low sometimes, a dip now and then.
fn flame(step: u32) -> f32 {
    match hash(step) {
        r if r > 0.93 => 0.75,
        r if r > 0.7 => 0.9167,
        _ => 1.0,
    }
}

/// The lantern at flame level `f`: straight RGBA, clear where there is neither lantern nor light.
fn render(f: f32) -> Vec<u8> {
    const BAYER: [[f32; 4]; 4] = [[0.0, 8.0, 2.0, 10.0], [12.0, 4.0, 14.0, 6.0], [3.0, 11.0, 1.0, 9.0], [15.0, 7.0, 13.0, 5.0]];
    let mut px = vec![0u8; W * H * 4]; // alloc: one small picture a step of the flame
    let (top, foot) = (to_usize(CY - RY), to_usize(CY + RY));
    for (y, (row, pattern)) in px.chunks_exact_mut(W * 4).zip(BAYER.iter().cycle()).enumerate() {
        for (x, (pixel, &threshold)) in row.chunks_exact_mut(4).zip(pattern.iter().cycle()).enumerate() {
            let mut put = |[r, g, b]: [f32; 3], a: f32| {
                pixel.copy_from_slice(&[to_u8(r), to_u8(g), to_u8(b), to_u8(a * 255.0)]);
            };
            let (dx, dy) = (to_f32(x) + 0.5 - CX, to_f32(y) + 0.5 - CY);
            let dither = (threshold + 0.5) / 16.0;
            let body = (dx / RX).powi(2) + (dy / RY).powi(2);
            // The cord it hangs by, its caps, its tassel.
            let cord = (x == 35 || x == 36) && y < top.saturating_sub(3);
            let cap = dx.abs() < 6.5 && ((y + 3 >= top && y < top) || (y > foot && y <= foot + 3));
            let tassel = (x == 35 || x == 36) && y > foot + 3 && y <= foot + 11;
            if cord {
                put([58.0, 52.0, 48.0], 1.0);
            } else if cap {
                put(if dx.abs() > 5.0 || y + 3 == top || y == foot + 3 { [34.0, 28.0, 26.0] } else { [58.0, 46.0, 40.0] }, 1.0);
            } else if tassel {
                put(if y > foot + 8 { [150.0, 44.0, 40.0] } else { [186.0, 60.0, 50.0] }, 1.0);
            } else if body <= 1.0 {
                // The paper: brightest round the flame in its middle, redder toward its edge; a rib every fourth row.
                let glow = ((1.0 - body).sqrt() * f * 4.0 + dither * 0.9).floor().clamp(0.0, 4.0) / 4.0;
                let rib = if (y + 1) % 4 == 0 { 0.86 } else { 1.0 };
                let channels = [(176.0, 255.0), (78.0, 222.0), (44.0, 150.0)];
                put(channels.map(|(dim, lit)| (dim + (lit - dim) * glow) * rib), 1.0);
            } else {
                // Its halo, falling off from the paper, and the pool of light on the ground under it; both dithered.
                let d = ((dx / (RX + 20.0)).powi(2) + (dy / (RY + 20.0)).powi(2)).sqrt();
                let halo = ((1.0 - d).max(0.0).powf(1.6) * f * 4.6 + dither - 0.25).floor().clamp(0.0, 4.0) / 4.0 * 0.3;
                let (gx, gy) = (dx / 27.0, (to_f32(y) + 0.5 - (to_f32(H) - 6.0)) / 4.6);
                let pool = ((1.0 - (gx * gx + gy * gy)).max(0.0) * f * 3.4 + dither - 0.3).floor().clamp(0.0, 3.0) / 3.0 * 0.3;
                let a = halo.max(pool);
                if a > 0.0 {
                    put([255.0, 176.0, 92.0], a);
                }
            }
        }
    }
    px
}

/// Seconds the lantern takes to light when it first shows, and to go out when it is put out: its flame sinks, its
/// light draws in, and over the last [`GONE`] of them the lantern itself fades.
const LIGHT: f32 = 0.7;
const OUT: f32 = 1.6;
const GONE: f32 = 0.5;

/// The lanterns in view: each one's state (lit or put out, and since when), and the picture at each flame level drawn
/// so far.
#[derive(Default)]
pub struct Lanterns {
    made: Vec<(u32, Rc<[u8]>)>,
    /// By node: whether it is lit, the frame time that began, and the stamp it was last struck at.
    seen: Vec<(u64, bool, f32, f32)>,
    /// A lantern was painted this frame: its flame moves.
    live: bool,
}

impl Lanterns {
    /// Paint node `id`'s lantern (lit while `on`) in the middle of `rect`, a little above its centre, at frame time
    /// `time`: [`TEXEL`] points a texel on whole device pixels (`sc` a point). It lights over [`LIGHT`] seconds and,
    /// put out, goes over [`OUT`]: never there or gone in a frame. A new `lit` stamp strikes it again. Nothing in the light appearance, or in a pane too
    /// small for it.
    pub fn paint(&mut self, d: &mut Draw, id: u64, on: bool, lit: f32, paint: crate::paint::PicturePaint) {
        let crate::paint::PicturePaint { rect, alpha, dark, sc, time } = paint;
        let cell = (TEXEL * sc).round().max(1.0) / sc;
        let [x, y, width, height] = rect;
        let (w, h) = (to_f32(W) * cell, to_f32(H) * cell);
        if !dark || width < w || height < h * 1.2 {
            return;
        }
        let since = match self.seen.iter_mut().find(|s| s.0 == id) {
            Some(s) => {
                // Put out or lit; or struck again (its stamp moved): it lights anew.
                if s.1 != on || (on && s.3 != lit) {
                    (s.1, s.2, s.3) = (on, time, lit);
                }
                time - s.2
            }
            // First seen put out: there is nothing to put out. First seen lit: it lights.
            None if !on => return,
            None => {
                self.seen.push((id, true, time, lit)); // alloc: one entry a lantern in view
                0.0
            }
        };
        // How high the flame stands (1: lit) and how much of the lantern shows.
        // Lighting, the flame catches: up past full (a flare) two thirds of the way in, then down to steady.
        let catching = |k: f32| if k < 0.66 { k / 0.66 * 1.3 } else { 1.3 - 0.3 * ((k - 0.66) / 0.34).min(1.0) };
        let (stand, show) = if on { (catching((since / LIGHT).min(1.0)), (since / (LIGHT * 0.5)).min(1.0)) } else { ((1.0 - since / (OUT - GONE)).max(0.0), ((OUT - since) / GONE).clamp(0.0, 1.0)) };
        if show <= 0.0 {
            return;
        }
        let f = flame(to_u32(time.max(0.0) * FPS)) * stand;
        // In twelfths, so a lighting or a going out is a dozen pictures, not one a frame.
        let key = to_u32((f * 12.0).round());
        let texels = match self.made.iter().find(|(k, _)| *k == key) {
            Some((_, p)) => p.clone(),
            None => {
                let p: Rc<[u8]> = render(to_f32(key) / 12.0).into();
                self.made.push((key, p.clone())); // alloc: at most thirteen pictures, one a flame level
                p
            }
        };
        self.live = true;
        let snap = |v: f32| (v * sc).round() / sc;
        let at = [snap(x + (width - w) * 0.5), snap(y + (height - h) * 0.42), w, h];
        d.image(ImageInst { rect: at, size: [to_f32(W), to_f32(H), alpha * show, 0.0], clip: [0.0; 4], clipx: [0.0; 4], light: [0.0; 4], hdr: [0.0; 4] }, texels);
    }

    /// After a frame: whether a lantern was painted in it (the host keeps drawing, at its calm rate). With none
    /// painted, what was known of them is let go.
    pub fn end_frame(&mut self) -> bool {
        let live = core::mem::take(&mut self.live);
        if !live {
            self.seen.clear();
        }
        live
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The lantern's corners are clear (it sits on the plain ground), its paper is opaque and warm, its light reaches
    /// past the paper, and a dip of the flame dims it.
    #[test]
    fn the_lantern_is_lit_and_flickers() {
        let (full, low) = (render(1.0), render(0.75));
        let at = |p: &[u8], x: usize, y: usize| [p[(y * W + x) * 4], p[(y * W + x) * 4 + 1], p[(y * W + x) * 4 + 2], p[(y * W + x) * 4 + 3]];
        assert_eq!(at(&full, 0, 0)[3], 0, "the corner is not clear");
        let mid = at(&full, to_usize(CX), to_usize(CY));
        assert!(mid[3] == 255 && mid[0] > 230 && mid[0] > mid[2], "the paper's middle is {mid:?}");
        let halo = full.chunks_exact(4).filter(|p| p[3] > 0 && p[3] < 255).count();
        assert!(halo > 400, "{halo} texels of light round it");
        assert!(full != low, "a dip changes nothing");
        assert!([0, 1, 2, 50].map(flame).iter().all(|f| (0.7..=1.0).contains(f)));
        // Put out, the flame is gone: no light round it, the paper dark.
        let out = render(0.0);
        assert!(out.chunks_exact(4).filter(|p| p[3] > 0 && p[3] < 255).count() < 40, "light round a lantern that is out");
        assert!(at(&out, to_usize(CX), to_usize(CY))[0] < 200);
    }
}
