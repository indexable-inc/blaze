//! The rig: the parts the animation drives, a pose of them, and the matrices a pose puts each part at.
//!
//! The animation knows a character only by the roles of its parts, found by name in its model (`body`, `eye_l`, ...).
//! A character that has no part for a role is simply not moved there, so a plugin's creature with no antennae or no arms
//! still walks, blinks and looks. Every other part rides on its parent.
use super::model::{MAX_PARTS, Model};
use blaze_own::FixedVec;

/// What a part is to the animation, and its name in a model.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Role {
    Body,
    EyeL,
    EyeR,
    Mouth,
    AntennaL,
    AntennaR,
    ArmL,
    ArmR,
    FootL,
    FootR,
}

impl Role {
    pub const ALL: [Self; 10] = [Self::Body, Self::EyeL, Self::EyeR, Self::Mouth, Self::AntennaL, Self::AntennaR, Self::ArmL, Self::ArmR, Self::FootL, Self::FootR];

    fn select<T>(self, slots: [T; 10]) -> T {
        let [body, eye_l, eye_r, mouth, antenna_l, antenna_r, arm_l, arm_r, foot_l, foot_r] = slots;
        match self {
            Self::Body => body,
            Self::EyeL => eye_l,
            Self::EyeR => eye_r,
            Self::Mouth => mouth,
            Self::AntennaL => antenna_l,
            Self::AntennaR => antenna_r,
            Self::ArmL => arm_l,
            Self::ArmR => arm_r,
            Self::FootL => foot_l,
            Self::FootR => foot_r,
        }
    }

    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Body => "body",
            Self::EyeL => "eye_l",
            Self::EyeR => "eye_r",
            Self::Mouth => "mouth",
            Self::AntennaL => "antenna_l",
            Self::AntennaR => "antenna_r",
            Self::ArmL => "arm_l",
            Self::ArmR => "arm_r",
            Self::FootL => "foot_l",
            Self::FootR => "foot_r",
        }
    }
}

/// A part's motion over its rest: moved by `t` (cells, in its parent), turned by `r` (radians about X, Y, Z, after its
/// rest turn) and scaled by `s` about its pivot.
#[derive(Clone, Copy, PartialEq)]
pub struct Joint {
    pub t: [f32; 3],
    pub r: [f32; 3],
    pub s: [f32; 3],
}

impl Default for Joint {
    fn default() -> Self {
        Self { t: [0.0; 3], r: [0.0; 3], s: [1.0; 3] }
    }
}

pub(super) fn lerp3([x, y, z]: [f32; 3], [u, v, t]: [f32; 3], w: f32) -> [f32; 3] {
    [x + (u - x) * w, y + (v - y) * w, z + (t - z) * w]
}

impl Joint {
    #[must_use]
    pub fn lerp(&self, o: &Self, w: f32) -> Self {
        Self { t: lerp3(self.t, o.t, w), r: lerp3(self.r, o.r, w), s: lerp3(self.s, o.s, w) }
    }
}

/// A whole pose: every role's joint and the root's own motion.
#[derive(Clone, Copy, PartialEq)]
pub struct Pose {
    pub joints: [Joint; 10],
    /// Height of the feet over the ground, cells.
    pub lift: f32,
    /// The whole character's turn about the vertical (radians; positive turns its face to the right of the screen).
    pub yaw: f32,
    /// Squash (below 1) or stretch (above 1) along the vertical, about the ground; the width gives back the volume.
    pub squash: f32,
    /// How lit the antennae's tips are, 0 to 1.
    pub glow: f32,
}

impl Default for Pose {
    fn default() -> Self {
        Self { joints: [Joint::default(); 10], lift: 0.0, yaw: 0.0, squash: 1.0, glow: 0.0 }
    }
}

impl Pose {
    #[must_use]
    pub fn joint(&self, r: Role) -> &Joint {
        r.select(self.joints.each_ref())
    }

    pub fn joint_mut(&mut self, r: Role) -> &mut Joint {
        r.select(self.joints.each_mut())
    }

    #[must_use]
    pub fn lerp(&self, o: &Self, w: f32) -> Self {
        let mut joints = self.joints;
        for (j, b) in joints.iter_mut().zip(&o.joints) {
            *j = j.lerp(b, w);
        }
        let l = |a: f32, b: f32| a + (b - a) * w;
        Self { joints, lift: l(self.lift, o.lift), yaw: l(self.yaw, o.yaw), squash: l(self.squash, o.squash), glow: l(self.glow, o.glow) }
    }
}

/// An affine transform as its three rows (x, y, z of the result; the fourth column is the move).
pub type Affine = [[f32; 4]; 3];

pub const IDENTITY: Affine = [[1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0]];

#[must_use]
pub fn mul(a: &Affine, b: &Affine) -> Affine {
    let [[xx, xy, xz, xt], [yx, yy, yz, yt], [zx, zy, zz, zt]] = *b;
    a.map(|[x, y, z, t]| {
        [x * xx + y * yx + z * zx, x * xy + y * yy + z * zy, x * xz + y * yz + z * zz, x * xt + y * yt + z * zt + t]
    })
}

#[must_use]
pub fn apply(m: &Affine, p: [f32; 3]) -> [f32; 3] {
    let [x, y, z] = p;
    m.map(|[a, b, c, d]| a * x + b * y + c * z + d)
}

#[must_use]
pub fn translate(t: [f32; 3]) -> Affine {
    let [x, y, z] = t;
    [[1.0, 0.0, 0.0, x], [0.0, 1.0, 0.0, y], [0.0, 0.0, 1.0, z]]
}

#[must_use]
pub fn scale(s: [f32; 3]) -> Affine {
    let [x, y, z] = s;
    [[x, 0.0, 0.0, 0.0], [0.0, y, 0.0, 0.0], [0.0, 0.0, z, 0.0]]
}

#[must_use]
pub fn rot_x(a: f32) -> Affine {
    let (s, c) = a.sin_cos();
    [[1.0, 0.0, 0.0, 0.0], [0.0, c, -s, 0.0], [0.0, s, c, 0.0]]
}

#[must_use]
pub fn rot_y(a: f32) -> Affine {
    let (s, c) = a.sin_cos();
    [[c, 0.0, s, 0.0], [0.0, 1.0, 0.0, 0.0], [-s, 0.0, c, 0.0]]
}

#[must_use]
pub fn rot_z(a: f32) -> Affine {
    let (s, c) = a.sin_cos();
    [[c, -s, 0.0, 0.0], [s, c, 0.0, 0.0], [0.0, 0.0, 1.0, 0.0]]
}

/// Turned about X, then Y, then Z.
#[must_use]
pub fn rot(r: [f32; 3]) -> Affine {
    let [x, y, z] = r;
    mul(&rot_z(z), &mul(&rot_y(y), &rot_x(x)))
}

/// A model with its parts' roles found.
#[derive(Clone)]
pub struct Rig {
    pub model: Model,
    /// Each part's role, if the animation drives it.
    pub roles: FixedVec<Option<Role>, MAX_PARTS>,
    /// Where each role is in `model.parts`.
    pub of: [Option<usize>; 10],
    /// Height of the character at rest, cells: from the ground to its highest cell.
    pub height: f32,
    /// Half its width at rest, cells.
    pub half_width: f32,
}

impl Rig {
    #[must_use]
    pub fn new(model: Model) -> Self {
        // The parser enforces MAX_PARTS. Bound manually constructed models to the same shader table.
        let mut roles = FixedVec::new();
        for p in &model.parts {
            if roles.push(Role::ALL.into_iter().find(|r| r.name() == p.name)).is_err() {
                break;
            }
        }
        let mut of = [None; 10];
        for (i, r) in roles.iter().enumerate() {
            if let Some(r) = r {
                *r.select(of.each_mut()) = Some(i);
            }
        }
        let mut rig = Self { model, roles, of, height: 1.0, half_width: 1.0 };
        let world = rig.compose(&Pose::default());
        let (mut top, mut side) = (0.0f32, 0.0f32);
        for (p, m) in rig.model.parts.iter().zip(&world) {
            for &[x, y, z] in p.cells.keys() {
                let [x, y, z] = [x, y, z].map(super::model::coordinate);
                for corner in 0u8..8 {
                    let q = [x + f32::from(corner & 1), y + f32::from((corner >> 1) & 1), z + f32::from((corner >> 2) & 1)];
                    let [wx, wy, _] = apply(m, q);
                    top = top.max(wy);
                    side = side.max(wx.abs());
                }
            }
        }
        rig.height = top.max(1.0);
        rig.half_width = side.max(0.5);
        rig
    }

    /// Each part's transform from its own cells to the character's space (the ground point between its feet at the
    /// origin, before its root motion's lift, turn and squash, which [`Self::root`] adds).
    #[must_use]
    pub fn compose(&self, pose: &Pose) -> FixedVec<Affine, MAX_PARTS> {
        let mut out = FixedVec::<Affine, MAX_PARTS>::new();
        for (i, p) in self.model.parts.iter().enumerate() {
            // Public models may have been edited since binding. Unbound parts stay at rest,
            // and a missing or forward parent attaches to the root.
            let j = self.roles.get(i).copied().flatten().map_or(Joint::default(), |r| *pose.joint(r));
            let [x, y, z] = p.at;
            let [dx, dy, dz] = j.t;
            let at = [x + dx, y + dy, z + dz];
            let local = mul(&translate(at), &mul(&rot(p.rest), &mul(&rot(j.r), &scale(j.s))));
            let parent = p.parent.and_then(|q| out.get(q)).copied().unwrap_or(IDENTITY);
            if out.push(mul(&parent, &local)).is_err() {
                break;
            }
        }
        out
    }

    /// The root's motion: squash about the ground, turned, lifted.
    #[must_use]
    pub fn root(pose: &Pose) -> Affine {
        let sq = pose.squash.max(0.2);
        let wide = 1.0 / sq.sqrt();
        mul(&translate([0.0, pose.lift, 0.0]), &mul(&rot_y(pose.yaw), &scale([wide, sq, wide])))
    }
}
