//! Ship-local CAD surfaces in metres. Z increases aft and Y increases upward.
//! The body plan is lofted between cubic Bézier half-sections. Its load waterline
//! and sheer are also the paths used to sweep the longitudinal fittings.

use super::{
    RtVertex, bulwark_top_cpu, hull_half_beam_cpu, main_deck_y_cpu, make_vertex, mesh_len,
    push_disc_cap, push_quad, push_tapered_cyl,
};
use super::numeric::f32_from_usize;
use core::f32::consts::{PI, TAU};
use gpu::math::round_f32;
use gpu::prelude::{Vec3, cross, normalize, to_f32, vec3};
use gpu::vessel_blueprint::weather_deck_y;
use blaze_cad_field::BezierCurve3;
use blaze_units::Length;

fn point(v: Vec3) -> [f32; 3] {
    [v.x, v.y, v.z]
}

fn curve(points: [[f32; 3]; 4]) -> BezierCurve3 {
    let [p0, p1, p2, p3] = points.map(|p| p.map(|x| Length::m(f64::from(x))));
    BezierCurve3 { p0, p1, p2, p3 }
}

fn on_curve(curve: &BezierCurve3, t: f32) -> Vec3 {
    let p = curve.eval(f64::from(t));
    vec3(round_f32(p.x), round_f32(p.y), round_f32(p.z))
}

// Separate lower body, window belt and topsides at design waterlines so the
// trim loops of the four through-hull windows coincide with station edges.
fn section(z: f32, side: f32, band: usize) -> BezierCurve3 {
    let w = side * hull_half_beam_cpu(z);
    let fore = ((-z - 4.8) / 5.8).clamp(0.0, 1.0).powi(2);
    let aft = ((z - 5.8) / 3.0).clamp(0.0, 1.0).powi(2);
    let keel = -2.63 + 1.70 * fore + 0.44 * aft;
    let rake = 1.56 * fore - 0.89 * aft;
    let top = plating_height(z);
    curve(match band {
        0 => [
            [0.0, keel, z + rake],
            [0.75 * w, keel + 0.13, z + 0.92 * rake],
            [0.99 * w, -2.05 + fore, z + 0.24 * rake],
            [0.99 * w, -0.38, z + 0.08 * rake],
        ],
        1 => [
            [0.99 * w, -0.38, z + 0.08 * rake],
            [0.996 * w, -0.15, z + 0.05 * rake],
            [1.01 * w, 0.09, z + 0.02 * rake],
            [1.018 * w, 0.28, z],
        ],
        _ => [
            [1.018 * w, 0.28, z],
            [1.028 * w, 0.28 + 0.35 * (top - 0.28), z],
            [1.022 * w, 0.28 + 0.76 * (top - 0.28), z],
            [w, top, z],
        ],
    })
}

fn plating_height(z: f32) -> f32 {
    let bow = ((-z - 4.7) / 5.9).clamp(0.0, 1.0);
    let stern = ((z - 4.2) / 4.6).clamp(0.0, 1.0);
    main_deck_y_cpu(z) + 0.47 + 1.31 * bow * bow + 1.06 * stern * stern
}

pub(super) fn deck_height(x: f32, z: f32) -> f32 {
    weather_deck_y(x, z)
}

pub(super) fn deck_strip(
    verts: &mut Vec<RtVertex>,
    idx: &mut Vec<u32>,
    base: u32,
    z0: f32,
    z1: f32,
    bounds0: [f32; 2],
    bounds1: [f32; 2],
) {
    let deck = |bounds: [f32; 2], z, i| {
        let x = bounds[0] + (bounds[1] - bounds[0]) * to_f32(i) / 8.0;
        [x, deck_height(x, z), z]
    };
    for i in 0..8 {
        push_quad(
            verts,
            idx,
            base,
            deck(bounds0, z0, i),
            deck(bounds1, z1, i),
            deck(bounds1, z1, i + 1),
            deck(bounds0, z0, i + 1),
        );
    }
}

fn plate(
    verts: &mut Vec<RtVertex>,
    indices: &mut Vec<u32>,
    base: u32,
    z0: f32,
    z1: f32,
    side: f32,
    band: usize,
    steps: u32,
) {
    let start = mesh_len(verts) - base;
    for z in [z0, z1] {
        let c = section(z, side, band);
        let fore = section((z - 0.005).max(-10.6), side, band);
        let aft = section((z + 0.005).min(8.8), side, band);
        for i in 0..=steps {
            let t = to_f32(i) / to_f32(steps);
            let p = on_curve(&c, t);
            let d = c.derivative(f64::from(t));
            let tangent = vec3(round_f32(d.x), round_f32(d.y), round_f32(d.z));
            let n = cross(tangent, on_curve(&aft, t) - on_curve(&fore, t)) * side;
            verts.push(make_vertex(point(p), point(n)));
        }
    }
    for i in 0..steps {
        let a = start + i;
        let b = a + steps + 1;
        if side > 0.0 {
            indices.extend_from_slice(&[a, a + 1, b, a + 1, b + 1, b]);
        } else {
            indices.extend_from_slice(&[a, b, a + 1, a + 1, b, b + 1]);
        }
    }
}

// Elliptical sections transported along a longitudinal guide. The transverse
// axis stays level around the vessel so the oval cap rail always sheds rain.
fn sweep(
    verts: &mut Vec<RtVertex>,
    idx: &mut Vec<u32>,
    base: u32,
    stations: &[f32],
    center: impl Fn(f32) -> Vec3,
    width: f32,
    height: f32,
) {
    for (i, &z) in stations.iter().enumerate() {
        let ring = mesh_len(verts) - base;
        let before = stations[i.saturating_sub(1)];
        let after = stations[(i + 1).min(stations.len() - 1)];
        let tangent = normalize(center(after) - center(before));
        let across = normalize(cross(vec3(0.0, 1.0, 0.0), tangent));
        let up = cross(tangent, across);
        for k in 0..12 {
            let (s, c) = (TAU * to_f32(k) / 12.0).sin_cos();
            let p = center(z) + across * (width * c) + up * (height * s);
            verts.push(make_vertex(point(p), point(across * (c / width) + up * (s / height))));
            if i > 0 {
                let prev = ring - 12;
                let a = prev + k;
                let b = prev + (k + 1) % 12;
                idx.extend_from_slice(&[a, b, a + 12, b, b + 12, a + 12]);
            }
        }
    }
}

// A cast oval deadlight bolts over each square hull opening. The gasket and
// lip are two revolved section profiles, conformed to the hull plating.
fn deadlight(verts: &mut Vec<RtVertex>, idx: &mut Vec<u32>, base: u32, side: f32, zc: f32) {
    let rim = |angle: f32, ring: usize| {
        let (s, c) = angle.sin_cos();
        let edge = s.abs().max(c.abs());
        let (dz, dy, relief) = match ring {
            0 => (0.582 * c / edge, 0.354 * s / edge, 0.008),
            1 => (0.543 * c, 0.319 * s, 0.028),
            2 => (0.512 * c, 0.296 * s, 0.078),
            3 => (0.473 * c, 0.254 * s, 0.070),
            _ => (0.463 * c, 0.244 * s, -0.035),
        };
        let z = zc + dz;
        let y = -0.05 + dy;
        let width = hull_half_beam_cpu(z) * (1.004 + 0.044 * (y + 0.05));
        vec3(side * (width + relief), y, z)
    };
    for k in 0..48 {
        let a = TAU * to_f32(k) / 48.0;
        let b = TAU * to_f32(k + 1) / 48.0;
        for r in 0..4 {
            let [p, q, s, t] = [rim(a, r), rim(b, r), rim(b, r + 1), rim(a, r + 1)].map(point);
            if side > 0.0 {
                push_quad(verts, idx, base, t, s, q, p);
            } else {
                push_quad(verts, idx, base, p, q, s, t);
            }
        }
        if k % 6 == 3 {
            let p = rim(a, 1);
            let n = vec3(side, 0.0, 0.0);
            let q = p + n * 0.021;
            push_tapered_cyl(verts, idx, base, p, q, 0.025, 0.020, 6);
            push_disc_cap(verts, idx, base, q, n, 0.020, 6);
        }
    }
}

pub(super) fn shell(verts: &mut Vec<RtVertex>, idx: &mut Vec<u32>, base: u32, stations: &[f32]) {
    transom_badge(verts, idx, base);
    for side in [-1.0, 1.0] {
        for zc in [-1.60, 4.20] {
            deadlight(verts, idx, base, side, zc);
        }
        for span in stations.windows(2) {
            let (za, zb) = (span[0], span[1]);
            let mid = (za + zb) * 0.5;
            let window = (-2.15..-1.05).contains(&mid) || (3.65..4.75).contains(&mid);
            for (band, steps) in [12, 3, 5].into_iter().enumerate() {
                if band != 1 || !window {
                    plate(verts, idx, base, za, zb, side, band, steps);
                }
            }
            let lip = |z| vec3(side * hull_half_beam_cpu(z), plating_height(z), z);
            let inside =
                |z| vec3(side * (hull_half_beam_cpu(z) - 0.14).max(0.0), plating_height(z), z);
            let deck = |z| vec3(inside(z).x, main_deck_y_cpu(z) - 0.04, z);
            push_quad(
                verts,
                idx,
                base,
                point(lip(za)),
                point(inside(za)),
                point(inside(zb)),
                point(lip(zb)),
            );
            push_quad(
                verts,
                idx,
                base,
                point(inside(za)),
                point(deck(za)),
                point(deck(zb)),
                point(inside(zb)),
            );
        }
        // The stepped upper and lower wales are massive sacrificial timbers.
        // Their upper moulding follows the spring of the bow and stern.
        for (y, fore, aft, w, h, width_scale) in [
            (-0.80, 0.53, 0.31, 0.19, 0.145, 0.991),
            (-0.61, 0.53, 0.31, 0.11, 0.055, 0.995),
            (0.46, 0.36, 0.40, 0.21, 0.135, 1.020),
            (0.625, 0.36, 0.40, 0.14, 0.052, 1.024),
        ] {
            sweep(
                verts,
                idx,
                base,
                stations,
                |z| {
                    let bow = ((-z - 3.0) / 7.6).clamp(0.0, 1.0).powi(2);
                    let stern = ((z - 3.0) / 5.8).clamp(0.0, 1.0).powi(2);
                    // Bring the mouldings together against the raked stem rabbet.
                    let rake = ((-z - 4.8) / 5.8).clamp(0.0, 1.0).powi(2);
                    vec3(
                        side * hull_half_beam_cpu(z) * width_scale,
                        y + fore * bow + aft * stern,
                        z + 0.19 * rake,
                    )
                },
                w,
                h,
            );
        }
        for (height, radius, depth) in [(0.72, 0.087, 0.072), (1.0, 0.185, 0.108)] {
            sweep(
                verts,
                idx,
                base,
                stations,
                |z| {
                    let deck = main_deck_y_cpu(z);
                    let x = (hull_half_beam_cpu(z) - 0.06).max(0.0);
                    vec3(side * x, deck + height * (bulwark_top_cpu(z) - deck), z)
                },
                radius,
                depth,
            );
        }
    }
    // Raked transom follows the same body plan as the last loft section.
    for band in 0..3 {
        let c = section(8.8, 1.0, band);
        let mirror = |p: Vec3| point(vec3(-p.x, p.y, p.z));
        for i in 0..12 {
            let a = on_curve(&c, to_f32(i) / 12.0);
            let b = on_curve(&c, to_f32(i + 1) / 12.0);
            push_quad(verts, idx, base, point(a), point(b), mirror(b), mirror(a));
        }
    }
    let w = hull_half_beam_cpu(8.8) - 0.06;
    for (f, r) in [(0.72, 0.087), (1.0, 0.15)] {
        let y = main_deck_y_cpu(8.8) + f * (bulwark_top_cpu(8.8) - main_deck_y_cpu(8.8));
        push_tapered_cyl(verts, idx, base, vec3(-w, y, 8.8), vec3(w, y, 8.8), r, r, 8);
    }
    for n in 0..=19 {
        let z = -10.36 + 19.16 * to_f32(n) / 19.0;
        for side in [-1.0, 1.0] {
            let x = side * (hull_half_beam_cpu(z) - 0.06).max(0.0);
            let y = plating_height(z);
            push_tapered_cyl(
                verts,
                idx,
                base,
                vec3(x, y, z),
                vec3(x, bulwark_top_cpu(z), z),
                0.125,
                0.095,
                8,
            );
            push_tapered_cyl(
                verts,
                idx,
                base,
                vec3(x, y, z),
                vec3(x, y + 0.12, z),
                0.164,
                0.126,
                8,
            );
        }
    }
}

/// Carved leaf, scroll or moulding with a tapered, faceted section normal to a
/// cubic spine. The two section dimensions independently control the relief.
fn carving(
    verts: &mut Vec<RtVertex>,
    idx: &mut Vec<u32>,
    base: u32,
    controls: [[f32; 3]; 4],
    plane: Vec3,
    breadth: [f32; 3],
    relief: f32,
) {
    let c = curve(controls);
    let first = mesh_len(verts) - base;
    for i in 0..=16 {
        let t = to_f32(i) / 16.0;
        let u = 1.0 - t;
        let p = on_curve(&c, t);
        let d = c.derivative(f64::from(t));
        let tangent = normalize(vec3(round_f32(d.x), round_f32(d.y), round_f32(d.z)));
        let wide = normalize(cross(plane, tangent));
        let out = normalize(cross(tangent, wide));
        let r = u * u * breadth[0] + 2.0 * u * t * breadth[1] + t * t * breadth[2];
        for j in 0..8 {
            let (s, k) = (TAU * to_f32(j) / 8.0).sin_cos();
            let v = p + wide * (r * k) + out * (r * relief * s);
            verts.push(make_vertex(point(v), point(wide * k + out * (s / relief))));
            if i > 0 {
                let prev = first + (i - 1) * 8;
                let a = prev + j;
                let b = prev + (j + 1) % 8;
                idx.extend_from_slice(&[a, b, a + 8, b, b + 8, a + 8]);
            }
        }
    }
    for (i, end) in [(0, false), (16, true)] {
        let root = first + i * 8;
        for j in 1..7 {
            let [a, b, c] = [root, root + j, root + j + 1];
            idx.extend_from_slice(&if end { [a, b, c] } else { [c, b, a] });
        }
    }
}

/// A broad relief beneath the transom gallery echoes the carved bird at the bow.
fn transom_badge(verts: &mut Vec<RtVertex>, idx: &mut Vec<u32>, base: u32) {
    let face = vec3(0.0, 0.0, 1.0);
    let hub = vec3(0.0, 1.08, 8.96);
    push_tapered_cyl(verts, idx, base, hub - face * 0.17, hub, 0.71, 0.65, 32);
    push_disc_cap(verts, idx, base, hub, face, 0.65, 32);
    for k in 0..8 {
        let (s, c) = (to_f32(k) * PI * 0.25).sin_cos();
        let radial = vec3(s, c, 0.0);
        let across = vec3(c, -s, 0.0);
        let tip = hub + radial * if k % 2 == 0 { 0.99 } else { 0.64 } + face * 0.033;
        let ridge = hub + face * 0.195;
        for side in [-1.0, 1.0] {
            let shoulder = hub + radial * 0.13 + across * (side * 0.175) + face * 0.015;
            let tri = if side > 0.0 { [ridge, shoulder, tip] } else { [ridge, tip, shoulder] };
            let n = normalize(cross(tri[1] - tri[0], tri[2] - tri[0]));
            let start = mesh_len(verts) - base;
            for p in tri {
                verts.push(make_vertex(point(p), point(n)));
            }
            idx.extend_from_slice(&[start, start + 1, start + 2]);
        }
    }
    for side in [-1.0, 1.0] {
        for k in 0..4 {
            let t = to_f32(k) / 3.0;
            carving(
                verts,
                idx,
                base,
                [
                    [side * (0.43 + t * 0.31), 1.03 - t * 0.28, 8.94],
                    [side * (1.12 + t * 0.22), 1.32 - t * 0.72, 8.97],
                    [side * (1.89 + t * 0.23), 1.24 - t * 0.38, 8.98],
                    [side * (2.84 - t * 0.65), 1.89 - t * 0.82, 8.92],
                ],
                face,
                [0.11, 0.17, 0.022],
                0.84,
            );
        }
    }
}

/// The prow is a carved sea bird with swept pinions. Its breast follows the
/// stem knee; the pale beak, brow and raised feather quills read from either side.
fn figurehead(verts: &mut Vec<RtVertex>, idx: &mut Vec<u32>, base: u32) {
    let plane = vec3(1.0, 0.0, 0.0);
    carving(
        verts,
        idx,
        base,
        [[0.0, -0.65, -9.98], [0.0, 0.20, -10.51], [0.0, 0.95, -11.96], [0.0, 2.18, -11.95]],
        plane,
        [0.25, 0.66, 0.29],
        0.85,
    );
    carving(
        verts,
        idx,
        base,
        [[0.0, 1.95, -11.84], [0.0, 2.45, -11.87], [0.0, 2.51, -12.30], [0.0, 2.27, -12.48]],
        plane,
        [0.28, 0.42, 0.18],
        0.94,
    );
    carving(
        verts,
        idx,
        base,
        [[0.0, 2.37, -12.29], [0.0, 2.43, -12.64], [0.0, 2.27, -12.91], [0.0, 2.05, -12.86]],
        plane,
        [0.155, 0.16, 0.018],
        1.28,
    );
    for side in [-1.0, 1.0] {
        let normal = plane * side;
        let eye = vec3(side * 0.306, 2.36, -12.16);
        push_tapered_cyl(verts, idx, base, eye, eye + normal * 0.05, 0.083, 0.057, 10);
        push_disc_cap(verts, idx, base, eye + normal * 0.05, normal, 0.057, 10);
        for i in 0..4 {
            let f = to_f32(i) / 3.0;
            carving(
                verts,
                idx,
                base,
                [
                    [side * 0.19, 1.40 + f * 0.12, -11.51],
                    [side * (0.39 + f * 0.11), 1.38 + f * 0.24, -11.17],
                    [side * (0.50 + f * 0.14), 1.49 + f * 0.46, -10.90],
                    [side * (0.59 + f * 0.13), 1.55 + f * 0.90, -10.16 - f * 0.27],
                ],
                normal,
                [0.105, 0.17, 0.014],
                0.86,
            );
        }
        // The trailboards tie the figurehead to the bow wales.
        carving(
            verts,
            idx,
            base,
            [
                [side * 0.22, 0.12, -10.52],
                [side * 0.95, 0.25, -10.26],
                [side * 1.50, 0.90, -9.48],
                [side * hull_half_beam_cpu(-8.66), 1.24, -8.66],
            ],
            normal,
            [0.11, 0.24, 0.090],
            0.66,
        );
    }
}

/// A bent laminated davit carries the working lantern. The two knees share a
/// horizontal tangent at the crown. The bowsprit's paired whisker stays and
/// bobstay lead the headstay loads back into the hull.
pub(super) fn bow_fittings(verts: &mut Vec<RtVertex>, idx: &mut Vec<u32>, base: u32) {
    figurehead(verts, idx, base);
    let span = hull_half_beam_cpu(-7.3) - 0.22;
    let samples: [f32; 17] = std::array::from_fn(|i| f32_from_usize(i) / 16.0);
    for side in [-1.0, 1.0] {
        let x = side * span;
        let davit = curve([
            [x, 1.25, -7.30],
            [x * 0.88, 2.45, -7.48],
            [x * 0.70, 3.74, -7.60],
            [0.0, 3.74, -7.60],
        ]);
        sweep(verts, idx, base, &samples, |t| on_curve(&davit, t), 0.09, 0.067);
        push_tapered_cyl(
            verts,
            idx,
            base,
            vec3(x, 1.24, -7.30),
            on_curve(&davit, 0.09),
            0.138,
            0.108,
            12,
        );
        let stay = curve([
            [side * hull_half_beam_cpu(-8.1), 1.49, -8.1],
            [side * span * 0.68, 1.82, -10.16],
            [side * span * 0.24, 2.55, -12.43],
            [0.0, 3.17, -13.49],
        ]);
        sweep(verts, idx, base, &samples, |t| on_curve(&stay, t), 0.021, 0.021);
    }
    let heel = vec3(0.0, 1.85, -8.20);
    let tip = vec3(0.0, 3.35, -14.20);
    push_tapered_cyl(verts, idx, base, heel, tip, 0.17, 0.074, 20);
    push_disc_cap(verts, idx, base, tip, tip - heel, 0.074, 20);
    for f in [0.04, 0.12, 0.52, 0.89, 0.975] {
        let p = heel + (tip - heel) * f;
        let r = 0.182 - 0.096 * f;
        push_tapered_cyl(verts, idx, base, p, p + (tip - heel) * 0.014, r, r, 16);
    }
    push_tapered_cyl(
        verts,
        idx,
        base,
        vec3(0.0, -0.45, -10.31),
        heel + (tip - heel) * 0.90,
        0.031,
        0.025,
        8,
    );
}

// The aft cabin is a transom gallery with a rising poop deck. The roof and
// gallery are planked ruled surfaces, with projecting cornices at every edge.
pub(super) fn sterncastle(verts: &mut Vec<RtVertex>, idx: &mut Vec<u32>, base: u32) {
    let aft = |z: f32| ((z - 4.85) / 4.1).clamp(0.0, 1.0);
    let half = |z: f32| 2.66 + 0.39 * aft(z);
    let roof = |x: f32, z: f32| {
        let u = (x / half(z)).clamp(-1.0, 1.0);
        4.43 + 0.79 * aft(z).powi(2) + 0.24 * (1.0 - u * u)
    };
    let zs: [f32; 25] = std::array::from_fn(|i| 3.16 + 5.79 * f32_from_usize(i) / 24.0);
    for span in zs.windows(2) {
        let [a, b] = [span[0], span[1]];
        for j in 0..12 {
            let at = |i, z| {
                let x = half(z) * (to_f32(i) / 6.0 - 1.0);
                [x, roof(x, z), z]
            };
            push_quad(verts, idx, base, at(j, a), at(j, b), at(j + 1, b), at(j + 1, a));
        }
        let soffit = |z| 4.30 + 0.65 * aft(z).powi(2);
        push_quad(
            verts,
            idx,
            base,
            [-half(a), soffit(a), a],
            [half(a), soffit(a), a],
            [half(b), soffit(b), b],
            [-half(b), soffit(b), b],
        );
        for side in [-1.0, 1.0] {
            let x = |z| side * half(z);
            push_quad(
                verts,
                idx,
                base,
                [x(a), soffit(a), a],
                [x(b), soffit(b), b],
                [x(b), roof(x(b), b), b],
                [x(a), roof(x(a), a), a],
            );
            // Transom side frieze fills the rising space above the windows.
            push_quad(
                verts,
                idx,
                base,
                [side * 2.39, 4.29, a],
                [side * 2.39, 4.29, b],
                [side * 2.39, soffit(b), b],
                [side * 2.39, soffit(a), a],
            );
        }
    }
    for z in [3.16, 8.95] {
        let low = 4.30 + 0.65 * aft(z).powi(2);
        for j in 0..12 {
            let a = half(z) * (to_f32(j) / 6.0 - 1.0);
            let b = half(z) * (to_f32(j + 1) / 6.0 - 1.0);
            push_quad(
                verts,
                idx,
                base,
                [a, low, z],
                [b, low, z],
                [b, roof(b, z), z],
                [a, roof(a, z), z],
            );
        }
    }
    for side in [-1.0, 1.0] {
        let x = |z| side * half(z);
        for (off, r, h) in [(0.01, 0.12, 0.09), (-0.15, 0.085, 0.055)] {
            sweep(verts, idx, base, &zs, |z| vec3(x(z), roof(x(z), z) + off, z), r, h);
        }
        // Three glazed broadside bays share the existing refraction panes.
        // Carved eyebrows and swept half-arches replace the boxy window bands.
        for (za, zb) in [(3.54, 5.08), (5.08, 6.52), (6.52, 8.08)] {
            let xc = side * 2.51;
            let mid = (za + zb) * 0.5;
            for (end, inner) in [(za, za + 0.12), (zb, zb - 0.12)] {
                carving(
                    verts,
                    idx,
                    base,
                    [
                        [xc, 3.54, end],
                        [xc, 3.97, inner],
                        [xc, 4.065, mid],
                        [xc, 4.075, mid + 0.012],
                    ],
                    vec3(side, 0.0, 0.0),
                    [0.092, 0.087, 0.067],
                    0.67,
                );
            }
            push_tapered_cyl(
                verts,
                idx,
                base,
                vec3(xc, 2.85, za),
                vec3(xc, 4.20, za),
                0.112,
                0.081,
                8,
            );
        }
        // Knuckled timber gallery brackets carry the cantilever at the stern.
        for (x, z) in [(2.25, 8.22), (1.24, 8.30)] {
            carving(
                verts,
                idx,
                base,
                [
                    [side * x, 1.21, z],
                    [side * (x + 0.12), 1.85, z + 0.18],
                    [side * (x + 0.28), 2.52, 9.12],
                    [side * (x + 0.31), 2.69, 9.32],
                ],
                vec3(side, 0.0, 0.0),
                [0.10, 0.24, 0.16],
                0.85,
            );
        }
    }
    // A convex projecting gallery runs around the aft lookout window.
    let xs: [f32; 33] = std::array::from_fn(|i| -2.95 + 5.9 * f32_from_usize(i) / 32.0);
    let bulge = |x: f32| 9.40 - 0.52 * (x / 2.95).powi(2);
    for s in xs.windows(2) {
        let (a, b) = (s[0], s[1]);
        push_quad(
            verts,
            idx,
            base,
            [a, 2.78, 8.12],
            [a, 2.78, bulge(a)],
            [b, 2.78, bulge(b)],
            [b, 2.78, 8.12],
        );
        push_quad(
            verts,
            idx,
            base,
            [b, 2.78, bulge(b)],
            [a, 2.78, bulge(a)],
            [a, 2.51, bulge(a)],
            [b, 2.51, bulge(b)],
        );
        push_quad(
            verts,
            idx,
            base,
            [b, 2.51, 8.12],
            [b, 2.51, bulge(b)],
            [a, 2.51, bulge(a)],
            [a, 2.51, 8.12],
        );
    }
    for side in [-1.0, 1.0] {
        let x = side * 2.95;
        push_quad(
            verts,
            idx,
            base,
            [x, 2.51, 8.12],
            [x, 2.78, 8.12],
            [x, 2.78, bulge(x)],
            [x, 2.51, bulge(x)],
        );
        push_tapered_cyl(
            verts,
            idx,
            base,
            vec3(x, 3.52, 8.12),
            vec3(x, 3.52, bulge(x)),
            0.093,
            0.093,
            8,
        );
        for z in [8.14, 8.48] {
            push_tapered_cyl(verts, idx, base, vec3(x, 2.78, z), vec3(x, 3.52, z), 0.079, 0.063, 8);
        }
    }
    for (y, r, h) in [(2.53, 0.10, 0.07), (2.80, 0.12, 0.06), (3.52, 0.103, 0.074)] {
        sweep(verts, idx, base, &xs, |x| vec3(x, y, bulge(x)), r, h);
    }
    for j in 0..=14 {
        let x = -2.95 + 5.9 * to_f32(j) / 14.0;
        let z = bulge(x);
        for (bottom, top, r0, r1) in
            [(2.77, 2.94, 0.095, 0.068), (2.94, 3.18, 0.066, 0.102), (3.18, 3.51, 0.102, 0.064)]
        {
            push_tapered_cyl(verts, idx, base, vec3(x, bottom, z), vec3(x, top, z), r0, r1, 8);
        }
    }
    // Gilded quarter scrolls follow the rising transom into the central crest.
    let face = vec3(0.0, 0.0, 1.0);
    for side in [-1.0, 1.0] {
        let s = side;
        for (rise, w) in [(0.0, 0.16), (-0.22, 0.089)] {
            carving(
                verts,
                idx,
                base,
                [
                    [s * 3.00, 5.13 + rise, 8.94],
                    [s * 2.21, 4.75 + rise, 9.08],
                    [s * 1.03, 4.89 + rise, 9.10],
                    [s * 0.27, 5.62 + rise, 9.05],
                ],
                face,
                [w, w * 1.20, w * 0.52],
                0.82,
            );
        }
        carving(
            verts,
            idx,
            base,
            [
                [s * 2.76, 4.09, 8.26],
                [s * 3.16, 4.24, 8.54],
                [s * 3.20, 5.12, 8.99],
                [s * 2.94, 5.51, 8.95],
            ],
            face,
            [0.15, 0.23, 0.036],
            0.83,
        );
        for j in 0..3 {
            let t = to_f32(j) / 2.0;
            carving(
                verts,
                idx,
                base,
                [
                    [s * (0.39 + t * 0.14), 5.24 - t * 0.24, 9.09],
                    [s * (0.62 + t * 0.18), 5.20 + t * 0.12, 9.12],
                    [s * (0.80 + t * 0.40), 5.37 + t * 0.12, 9.10],
                    [s * (0.96 + t * 0.58), 5.51 + t * 0.10, 9.07],
                ],
                face,
                [0.065, 0.158, 0.012],
                0.65,
            );
        }
    }
    // Eight-point compass rose on a turned backplate, visible astern.
    let hub = vec3(0.0, 5.35, 9.075);
    push_tapered_cyl(verts, idx, base, hub - face * 0.13, hub, 0.416, 0.395, 24);
    push_disc_cap(verts, idx, base, hub, face, 0.395, 24);
    for k in 0..8 {
        let (s, c) = (to_f32(k) * PI * 0.25).sin_cos();
        let d = vec3(s, c, 0.0);
        let t = vec3(c, -s, 0.0);
        let root = hub + face * 0.13;
        let tip = hub + d * (if k % 2 == 0 { 0.64 } else { 0.43 }) + face * 0.01;
        for side in [-1.0, 1.0] {
            let p = hub + t * (0.125 * side) + d * 0.09;
            let n = normalize(cross(tip - root, p - root)) * side;
            let start = mesh_len(verts) - base;
            for q in [root, tip, p] {
                verts.push(make_vertex(point(q), point(n)));
            }
            idx.extend_from_slice(&[start, start + 1, start + 2]);
        }
    }
}
