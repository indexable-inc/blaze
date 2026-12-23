//! Furnishings in ship-local metres. Large objects follow the side walls to leave the stairs and aisle clear.
use super::{RtVertex, push_box, push_disc_cap, push_quad, push_tapered_cyl, vec3};
use core::f32::consts::{PI, TAU};
use gpu::math::to_f32;

struct Joinery<'a> {
    vertices: &'a mut Vec<RtVertex>,
    indices: &'a mut Vec<u32>,
    base: u32,
}

impl Joinery<'_> {
    fn block(&mut self, center: [f32; 3], half_size: [f32; 3]) {
        push_box(self.vertices, self.indices, self.base, center, half_size);
    }

    fn panel(&mut self, a: [f32; 3], b: [f32; 3], c: [f32; 3], d: [f32; 3]) {
        push_quad(self.vertices, self.indices, self.base, a, b, c, d);
    }

    fn spindle(&mut self, a: [f32; 3], b: [f32; 3], r: f32, s: f32, sides: u32) {
        push_tapered_cyl(
            self.vertices,
            self.indices,
            self.base,
            vec3(a[0], a[1], a[2]),
            vec3(b[0], b[1], b[2]),
            r,
            s,
            sides,
        );
    }

    // Turn the silhouette in one axial plane. Profiles may turn inward to model an open vessel.
    fn turn(&mut self, x: f32, y: f32, z: f32, profile: &[(f32, f32)], sides: u32) {
        for pair in profile.windows(2) {
            self.spindle([x, y + pair[0].0, z], [x, y + pair[1].0, z], pair[0].1, pair[1].1, sides);
        }
    }

    fn lid(&mut self, x: f32, y: f32, z: f32, radius: f32, sides: u32) {
        push_disc_cap(
            self.vertices,
            self.indices,
            self.base,
            vec3(x, y, z),
            vec3(0., 1., 0.),
            radius,
            sides,
        );
    }

    fn cask(&mut self, x: f32, z: f32) {
        self.turn(
            x,
            -1.55,
            z,
            &[
                (0., 0.27),
                (0.06, 0.30),
                (0.16, 0.31),
                (0.18, 0.332),
                (0.24, 0.342),
                (0.25, 0.324),
                (0.44, 0.35),
                (0.62, 0.325),
                (0.63, 0.345),
                (0.69, 0.334),
                (0.70, 0.31),
                (0.81, 0.29),
                (0.85, 0.30),
                (0.86, 0.27),
                (0.83, 0.26),
            ],
            14,
        );
        self.lid(x, -0.72, z, 0.27, 14);
        self.lid(x + 0.12, -0.71, z, 0.038, 8);
    }

    fn hammock(&mut self, bottom: f32) {
        let fabric = |t: f32, u: f32| {
            let belly = (PI * t).sin().max(0.);
            let width = 0.05 + 0.415 * belly.sqrt();
            [
                -1.98 + width * u,
                bottom
                    + 0.32 * (1. - belly)
                    + 0.15 * u * u * belly
                    + 0.024 * (3. * PI * u + 2. * t).sin() * belly,
                5.38 + 1.68 * t,
            ]
        };
        for i in 0..12 {
            let (t, s) = (to_f32(i) / 12., to_f32(i + 1) / 12.);
            for j in 0..8 {
                let (u, v) = (to_f32(j) / 4. - 1., to_f32(j + 1) / 4. - 1.);
                self.panel(fabric(t, u), fabric(s, u), fabric(s, v), fabric(t, v));
            }
            for u in [-1., 1.] {
                self.spindle(fabric(t, u), fabric(s, u), 0.025, 0.025, 7);
            }
        }
        for (t, z) in [(0., 5.12), (1., 7.32)] {
            for u in [-1., 0., 1.] {
                self.spindle(fabric(t, u), [-1.98, bottom + 0.52, z], 0.017, 0.017, 6);
            }
        }
    }

    fn galley(&mut self) {
        for x in [1.71, 2.24] {
            for z in [5.82, 6.70] {
                self.spindle([x, -1.55, z], [x, -1.37, z], 0.075, 0.055, 7);
            }
        }
        self.block([1.98, -1.06, 6.25], [0.37, 0.33, 0.56]);
        self.block([1.98, -0.715, 6.25], [0.41, 0.055, 0.61]);
        self.block([1.58, -1.05, 6.22], [0.035, 0.21, 0.33]);
        for z in [6.02, 6.12, 6.22, 6.32] {
            self.block([1.535, -1.14, z], [0.016, 0.05, 0.019]);
        }
        self.spindle([1.52, -0.98, 6.26], [1.52, -0.98, 6.44], 0.026, 0.026, 8);
        self.turn(
            2.21,
            -0.66,
            6.64,
            &[(0., 0.115), (0.10, 0.10), (0.12, 0.082), (1.16, 0.082)],
            10,
        );
        self.turn(
            1.9,
            -0.66,
            6.12,
            &[
                (0., 0.13),
                (0.07, 0.21),
                (0.21, 0.22),
                (0.29, 0.15),
                (0.30, 0.17),
                (0.32, 0.15),
                (0.35, 0.042),
                (0.40, 0.034),
            ],
            14,
        );
        self.lid(1.9, -0.26, 6.12, 0.034, 8);
        self.spindle([1.82, -0.53, 5.98], [1.76, -0.40, 5.84], 0.070, 0.045, 9);
        for i in 0..10 {
            let p = |i: u32| {
                let a = PI * to_f32(i) / 10.;
                [1.9 + 0.188 * a.cos(), -0.46 + 0.31 * a.sin(), 6.12]
            };
            self.spindle(p(i), p(i + 1), 0.022, 0.022, 7);
        }
        self.block([2.20, -0.13, 7.02], [0.26, 0.042, 0.45]);
        for z in [6.72, 7.30] {
            self.spindle([2.41, -0.47, z], [1.98, -0.17, z], 0.036, 0.036, 7);
        }
        for (z, h) in [(6.79, 0.32), (7.02, 0.25), (7.24, 0.34)] {
            self.turn(
                2.20,
                -0.09,
                z,
                &[
                    (0., 0.072),
                    (0.03, 0.085),
                    (0.53 * h, 0.085),
                    (0.71 * h, 0.036),
                    (0.89 * h, 0.036),
                    (0.91 * h, 0.046),
                    (h, 0.046),
                ],
                9,
            );
            self.lid(2.20, -0.09 + h, z, 0.046, 9);
        }
    }

    fn sea_chest(&mut self) {
        self.block([-1.9, -1.28, -3.15], [0.52, 0.27, 0.34]);
        for (x, w, r) in [(-1.90, 0.52, 0.34), (-2.23, 0.043, 0.354), (-1.57, 0.043, 0.354)] {
            let point = |i: u32, side: f32| {
                let a = PI * to_f32(i) / 8.;
                [x + side * w, -1.01 + 0.225 * (r / 0.34) * a.sin(), -3.15 + r * a.cos()]
            };
            for i in 0..8 {
                self.panel(point(i, -1.), point(i + 1, -1.), point(i + 1, 1.), point(i, 1.));
                if w > 0.5 {
                    for side in [-1., 1.] {
                        let a = point(i, side);
                        let b = point(i + 1, side);
                        self.panel(a, b, [b[0], -1.02, b[2]], [a[0], -1.02, a[2]]);
                    }
                }
            }
            if w < 0.1 {
                self.block([x, -1.27, -2.80], [w, 0.26, 0.022]);
            }
        }
        self.block([-1.90, -1.045, -2.78], [0.080, 0.11, 0.025]);
        self.block([-1.90, -1.06, -2.746], [0.022, 0.031, 0.014]);
    }

    fn place_settings(&mut self) {
        for z in [3.95, 4.47] {
            self.turn(
                1.48,
                -0.71,
                z,
                &[(0., 0.125), (0.026, 0.164), (0.065, 0.176), (0.068, 0.151), (0.014, 0.116)],
                12,
            );
            self.lid(1.48, -0.696, z, 0.117, 12);
            self.turn(
                1.80,
                -0.71,
                z,
                &[(0., 0.066), (0.018, 0.079), (0.16, 0.073), (0.167, 0.061), (0.026, 0.059)],
                10,
            );
            self.lid(1.80, -0.684, z, 0.060, 10);
            for i in 0..8 {
                let p = |i: u32| {
                    let a = PI * to_f32(i) / 8.;
                    [1.86 + 0.069 * a.sin(), -0.62 + 0.056 * a.cos(), z]
                };
                self.spindle(p(i), p(i + 1), 0.013, 0.013, 6);
            }
        }
    }

    fn chart_desk(&mut self) {
        // A rolled-edge chart in front of the existing lamp and a compass rose inlaid in its face.
        self.block([-1.86, 2.80, 6.04], [0.32, 0.009, 0.24]);
        for z in [5.79, 6.29] {
            self.spindle([-2.20, 2.827, z], [-1.52, 2.827, z], 0.036, 0.036, 12);
        }
        for i in 0..8 {
            let a = TAU * to_f32(i) / 8.;
            let r = if i % 2 == 0 { 0.146 } else { 0.083 };
            self.spindle(
                [-1.86, 2.815, 6.04],
                [-1.86 + r * a.cos(), 2.816, 6.04 + r * a.sin()],
                0.013,
                0.0015,
                5,
            );
        }
        // Trestle-mounted spyglass, with a telescoping drawtube and flared objective.
        self.turn(-1.83, 2.79, 6.96, &[(0., 0.14), (0.05, 0.13), (0.07, 0.05), (0.27, 0.041)], 10);
        let axis = |t: f32| [-1.83 + 0.74 * t, 3.06 + 0.17 * t, 6.96 + 0.64 * t];
        for (a, b, r, s) in [
            (-0.31, -0.22, 0.054, 0.054),
            (-0.22, -0.10, 0.038, 0.041),
            (-0.10, 0.20, 0.057, 0.070),
            (0.20, 0.34, 0.083, 0.093),
            (0.34, 0.37, 0.107, 0.107),
        ] {
            self.spindle(axis(a), axis(b), r, s, 12);
        }
    }
}

pub(super) fn furnish(vertices: &mut Vec<RtVertex>, indices: &mut Vec<u32>, base: u32) {
    let mut shop = Joinery { vertices, indices, base };
    for z in [5.12, 7.32] {
        shop.spindle([-1.98, -1.55, z], [-1.98, 0.47, z], 0.064, 0.052, 8);
    }
    shop.hammock(-1.15);
    shop.hammock(-0.40);
    shop.galley();
    shop.sea_chest();
    shop.cask(1.95, -3.15);
    shop.cask(1.98, -2.35);
    shop.place_settings();
    shop.chart_desk();
}
