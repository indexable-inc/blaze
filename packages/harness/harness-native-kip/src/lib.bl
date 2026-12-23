//! den's mascot, Kip, ported whole from den-native's src/mascot (github.com/andrewgazelka/den, 008da141): a small voxel
//! creature that keeps the person company (an empty chat, perched on the composer while an agent works, a `<Kip>` a cell
//! drew) and shows what the agent is doing. den's fed1eb428d:docs/research/mascot.md has the why of every choice here. Nothing here
//! touches a GPU or a clock: the host steps a [`Mascot`] by the frame's time and hands harness-native-render a [`MascotQuad`].
//!
//! - [`model`]: den's `.voxels` text format and its mesh (faces with per-corner ambient occlusion).
//! - [`rig`]: the parts the animation drives by role, a [`rig::Pose`] of them and the matrices it puts them at.
//! - [`anim`]: the moods' state machine, crossfades, walking and hopping with root motion, breath, blinks, look-at and
//!   springs, on the frame clock in fixed steps.
//! - This module: the character (Kip, baked in), the scene's look, and one frame's [`MascotQuad`]: the picture's rect in
//!   device pixels and everything its render reads.
//! - [`act`]: what a `<Kip mood="…"/>` asks of it, a mood or a few in turn.
//! - harness-native-render draws it with harness-native-shaders' `mascot` shaders (kip.rs there).
pub mod act;
pub mod anim;
pub mod model;
pub mod rig;

pub use anim::{Clip, Mascot, Mood, Motion, Tuning};
use model::{MAX_INKS, MAX_PARTS, Model, Vertex, VoxelsError};
use rig::{Affine, Pose, Rig};
// The one std seam left: Kip's character is parsed once into a process static (`Character::kip`), which W3's
// harness-native-render reads from its systems. It becomes a field of render's mascot state, built once from the heap
// grant, when `Model` moves onto blaze-own (the harness-bstd report lists the steps).
use std::sync::{Arc, OnceLock};

/// Kip, as checked in.
pub const KIP: &str = include_str!("../art/kip.voxels");

/// Cells of room around the character in its picture: above its head, at each side, and under its feet.
const ROOM: f32 = 2.0;

/// A character ready to draw: its rig, its mesh and a key that names the mesh.
pub struct Character {
    pub rig: Rig,
    pub mesh: Arc<[Vertex]>,
    pub key: u64,
}

impl Character {
    /// A character from its `.voxels` text.
    pub fn parse(text: &str) -> Result<Self, VoxelsError<'_>> {
        let model = Model::parse(text)?;
        let mesh: Arc<[Vertex]> = model.mesh().into();
        // The key names the mesh in the renderer's cache for this process: FNV-1a over the text (blaze-hash's home).
        Ok(Self { rig: Rig::new(model), mesh, key: blaze_hash::fnv1a_64(text.as_bytes()) })
    }

    /// Kip.
    #[must_use]
    pub fn kip() -> Arc<Self> {
        static KIP_CHARACTER: OnceLock<Arc<Character>> = OnceLock::new();
        Arc::clone(KIP_CHARACTER.get_or_init(|| {
            Arc::new(match Character::parse(KIP) {
                Ok(ch) => ch,
                Err(e) => {
                    // The renderer skips empty meshes. Report corrupt embedded art once.
                    use std::io::Write;
                    let _ = writeln!(std::io::stderr(), "kip.voxels: {}", blaze_text::Shown(&e));
                    Self { rig: Rig::new(Model { inks: Vec::new(), parts: Vec::new() }), mesh: Arc::default(), key: blaze_hash::fnv1a_64(KIP.as_bytes()) }
                }
            })
        }))
    }

    /// The side of its square picture, cells.
    #[must_use]
    pub fn side(&self) -> f32 {
        self.rig.height.max(2.0 * self.rig.half_width) + 2.0 * ROOM
    }
}

/// A colour of the scene in both appearances (sRGB-encoded, as the scene gives it).
#[derive(Clone, Copy, Default, PartialEq)]
pub struct Pair {
    pub dark: [f32; 3],
    pub light: [f32; 3],
}

impl Pair {
    #[must_use]
    pub fn at(&self, dark: f32) -> [f32; 3] {
        let d = dark.clamp(0.0, 1.0);
        rig::lerp3(self.light, self.dark, d)
    }
}

/// A recolouring of one of a character's inks, from the scene's `MascotInk`.
#[derive(Clone, PartialEq)]
pub struct Ink {
    pub name: String,
    pub color: Pair,
    /// How much it glows when the character does (thinking), 0 to 1.
    pub glow: f32,
}

/// How a mascot is lit and seen, from the scene's `MascotLook` (angles in radians, directions toward the light in the
/// view's space: x right, y up, z toward the viewer).
#[derive(Clone, PartialEq)]
pub struct Look {
    pub pitch: f32,
    pub yaw: f32,
    pub key_dir: [f32; 3],
    pub key: Pair,
    pub key_strength: f32,
    pub sky: Pair,
    pub ground: Pair,
    pub fill: f32,
    pub rim_dir: [f32; 3],
    pub rim: Pair,
    pub rim_strength: f32,
    pub rim_power: f32,
    pub ao: f32,
    pub seams: f32,
    pub shadow: Pair,
    /// The shadow's alpha, dark and light.
    pub shadow_alpha: [f32; 2],
    pub inks: Vec<Ink>,
    /// Seconds it takes to come and go.
    pub fade: f32,
}

/// Everything the scene says about the mascot: its look and its motion.
#[derive(Clone, PartialEq)]
pub struct Setup {
    pub look: Look,
    pub tuning: Tuning,
}

/// `MascotFrame` in harness-native-shaders' `mascot`, byte for byte.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Uniforms {
    pub parts: [[[f32; 4]; 3]; MAX_PARTS],
    pub normals: [[[f32; 4]; 3]; MAX_PARTS],
    pub inks: [[f32; 4]; MAX_INKS],
    pub key: [f32; 4],
    pub key_color: [f32; 4],
    pub sky: [f32; 4],
    pub ground: [f32; 4],
    pub rim: [f32; 4],
    pub rim_dir: [f32; 4],
    pub shade: [f32; 4],
}

blaze_own::impl_pod!(Uniforms {
    parts: [[[f32; 4]; 3]; MAX_PARTS],
    normals: [[[f32; 4]; 3]; MAX_PARTS],
    inks: [[f32; 4]; MAX_INKS],
    key: [f32; 4],
    key_color: [f32; 4],
    sky: [f32; 4],
    ground: [f32; 4],
    rim: [f32; 4],
    rim_dir: [f32; 4],
    shade: [f32; 4],
});

impl Default for Uniforms {
    fn default() -> Self {
        blaze_own::pod::zeroed()
    }
}

fn linear(c: [f32; 3]) -> [f32; 3] {
    c.map(|v| if v <= 0.04045 { v / 12.92 } else { ((v + 0.055) / 1.055).powf(2.4) })
}

fn norm(v: [f32; 3]) -> [f32; 3] {
    let [x, y, z] = v;
    let l = (x * x + y * y + z * z).sqrt().max(1e-6);
    v.map(|x| x / l)
}

/// The inverse transpose of `m`'s 3 by 3 part: what turns a normal along with it.
fn normal_matrix(m: &Affine) -> [[f32; 4]; 3] {
    let [[a, b, c, _], [d, e, f, _], [g, h, i, _]] = *m;
    let cof = [
        [e * i - f * h, f * g - d * i, d * h - e * g],
        [h * c - i * b, i * a - g * c, g * b - h * a],
        [b * f - c * e, c * d - a * f, a * e - b * d],
    ];
    let [[x, y, z], ..] = cof;
    let det = a * x + b * y + c * z;
    let inv = if det.abs() < 1e-8 { 0.0 } else { 1.0 / det };
    cof.map(|[x, y, z]| [x * inv, y * inv, z * inv, 0.0])
}

/// The view's turn: the character seen from `pitch` above and turned `yaw`.
#[must_use]
pub fn view(look: &Look) -> Affine {
    rig::mul(&rig::rot_x(look.pitch), &rig::rot_y(look.yaw))
}

/// One frame's uniforms: `ch` in `pose` (its lift left out: the picture moves for it), lit as `look` says in an
/// appearance `dark` of the way to dark, framed in a square `side` cells across.
#[must_use]
pub fn uniforms(ch: &Character, pose: &Pose, look: &Look, dark: f32, side: f32) -> Uniforms {
    let mut u = Uniforms::default();
    let grounded = Pose { lift: 0.0, ..*pose };
    let parts = ch.rig.compose(&grounded);
    let eye = rig::mul(&view(look), &Rig::root(&grounded));
    let half = side * 0.5;
    // The ground point sits ROOM cells over the picture's bottom edge; depth spans the picture's side either way.
    let cy = -ROOM + half;
    let proj: Affine = [[1.0 / half, 0.0, 0.0, 0.0], [0.0, 1.0 / half, 0.0, -cy / half], [0.0, 0.0, -0.5 / side, 0.5]];
    for ((part, normal), m) in u.parts.iter_mut().zip(&mut u.normals).zip(&parts) {
        let v = rig::mul(&eye, m);
        *part = rig::mul(&proj, &v);
        *normal = normal_matrix(&v);
    }
    for (ink, (name, rgb)) in u.inks.iter_mut().zip(&ch.rig.model.inks) {
        let (c, glow) = match look.inks.iter().find(|k| &k.name == name) {
            Some(k) => (k.color.at(dark), k.glow),
            None => (*rgb, 0.0),
        };
        let [r, g, b] = linear(c);
        *ink = [r, g, b, glow];
    }
    let with = |c: [f32; 3], s: f32, w: f32| {
        let [r, g, b] = linear(c);
        [r * s, g * s, b * s, w]
    };
    let [x, y, z] = norm(look.key_dir);
    u.key = [x, y, z, 0.0];
    u.key_color = with(look.key.at(dark), look.key_strength, 0.0);
    u.sky = with(look.sky.at(dark), look.fill, 0.0);
    u.ground = with(look.ground.at(dark), look.fill, 0.0);
    u.rim = with(look.rim.at(dark), look.rim_strength, look.rim_power);
    let [x, y, z] = norm(look.rim_dir);
    u.rim_dir = [x, y, z, 0.0];
    u.shade = [look.ao.clamp(0.0, 1.0), look.seams.clamp(0.0, 1.0), 0.0, pose.glow.clamp(0.0, 1.0)];
    u
}

/// After clamping to a 32-bit domain, the unit place of an integral value
/// becomes the low bit of the significand at 1.5 × 2^52. The low four bytes
/// encode either an unsigned pixel count or a two's-complement coordinate.
fn whole_bytes(value: f32, min: f64, max: f64) -> [u8; 4] {
    let value = f64::from(value).max(min).min(max);
    let [a, b, c, d, ..] = (value + 6_755_399_441_055_744.0).to_le_bytes();
    [a, b, c, d]
}

/// Where a mascot's picture goes: its feet at `feet` (points), `cell` points a cell, lifted `lift` cells, at `scale`
/// device pixels a point. The rect (points) lands on whole device pixels, its size a whole number of them.
#[must_use]
pub fn placement(ch: &Character, feet: [f32; 2], cell: f32, lift: f32, scale: f32) -> ([f32; 4], [u32; 2]) {
    let scale = scale.max(0.25);
    let side_pt = ch.side() * cell;
    let px = (side_pt * scale).ceil().max(1.0);
    let side = px / scale;
    let [fx, fy] = feet;
    let bottom = fy - lift * cell + ROOM * cell;
    let x = ((fx - side * 0.5) * scale).round() / scale;
    let y = ((bottom - side) * scale).round() / scale;
    let pixels = u32::from_le_bytes(whole_bytes(px, 1.0, f64::from(u32::MAX)));
    ([x, y, side, side], [pixels; 2])
}

/// The contact shadow under feet at `feet`: an ellipse as wide as the character, smaller and fainter the higher it is.
#[must_use]
pub fn shadow(ch: &Character, feet: [f32; 2], cell: f32, lift: f32) -> ([f32; 4], f32) {
    let away = 1.0 / (1.0 + 0.12 * lift.max(0.0));
    let rx = (ch.rig.half_width + 0.5) * cell * (0.55 + 0.45 * away);
    let ry = rx * 0.32;
    let [x, y] = feet;
    ([x - rx, y - ry * 0.85, 2.0 * rx, 2.0 * ry], away)
}

/// One mascot in one frame, for a renderer: its picture's rect and size, what renders it, and how it is set in.
#[derive(Clone, PartialEq)]
pub struct MascotQuad {
    /// Which mascot (its picture is kept from frame to frame and rendered again only when `uniforms` change).
    pub id: u64,
    pub mesh_key: u64,
    pub mesh: Arc<[Vertex]>,
    pub rect: [f32; 4],
    pub pixels: [u32; 2],
    pub alpha: f32,
    pub uniforms: Uniforms,
    /// The contact shadow's rect (points) and colour (extended sRGB, alpha).
    pub shadow: [f32; 4],
    pub shadow_color: [f32; 4],
}

/// The quad of mascot `id`: `ch` in `pose`, its feet at `feet`, `height` points tall, at `alpha`.
#[must_use]
pub fn quad(id: u64, ch: &Character, pose: &Pose, look: &Look, feet: [f32; 2], height: f32, alpha: f32, dark: f32, scale: f32) -> MascotQuad {
    let cell = height / ch.rig.height.max(1.0);
    let (rect, pixels) = placement(ch, feet, cell, pose.lift, scale);
    // The picture's side in cells as it was rounded to whole pixels, so a cell is the same size on screen.
    let [_, _, width, _] = rect;
    let side = width / cell;
    let (shadow, away) = shadow(ch, feet, cell, pose.lift);
    let [r, g, b] = look.shadow.at(dark);
    let [night, day] = look.shadow_alpha;
    MascotQuad {
        id,
        mesh_key: ch.key,
        mesh: ch.mesh.clone(),
        rect,
        pixels,
        alpha,
        uniforms: uniforms(ch, pose, look, dark, side),
        shadow,
        shadow_color: [r, g, b, (day + (night - day) * dark.clamp(0.0, 1.0)) * away],
    }
}

/// Cells of room over a Kip's head in his box (a hop for joy peaks 2.2 cells up) and under his feet (his shadow), and on
/// his right for the arm he waves with (den-native's ui/kip.rs).
pub const HOP_ROOM: f32 = 2.6;
pub const FOOT_ROOM: f32 = 0.7;
pub const ARM_ROOM: f32 = 5.0;
/// How far in from the box's left edge his feet stand, past his half width (cells): the turned view brings his near
/// corner out to about here, so his body lines up with the words' left edge.
pub const LEFT_IN: f32 = 0.6;
/// The heights he may be drawn at, points.
pub const SHORTEST: f32 = 20.0;
pub const TALLEST: f32 = 160.0;

/// The box (w, h, points) of `ch` `tall` points tall: room over his head for a hop and under his feet for his shadow, and
/// for a waving arm on his right (his feet at the left, as he stands in a column of words), or on both sides when
/// `centre`.
#[must_use]
pub fn gauge(ch: &Character, tall: f32, centre: bool) -> [f32; 2] {
    let rig = &ch.rig;
    let cell = tall / rig.height.max(1.0);
    let across = if centre { 2.0 * (rig.half_width + ARM_ROOM) } else { 2.0 * rig.half_width + LEFT_IN + ARM_ROOM };
    [across * cell, (rig.height + HOP_ROOM + FOOT_ROOM) * cell]
}

/// Where his feet stand in his box `at` (x, y, w, h, points) as [`gauge`] measured it, `tall` points tall.
#[must_use]
pub fn feet(ch: &Character, at: [f32; 4], tall: f32, centre: bool) -> [f32; 2] {
    let cell = tall / ch.rig.height.max(1.0);
    let [left, top, width, height] = at;
    let x = if centre { left + width * 0.5 } else { left + (ch.rig.half_width + LEFT_IN) * cell };
    [x, top + height - FOOT_ROOM * cell]
}
