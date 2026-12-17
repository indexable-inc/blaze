//! The renderer's promise, an oracle over drawn models and views, and the planted bug it must
//! catch:
//!
//! - THE SILHOUETTE AGREES WITH POINT MEMBERSHIP along each ray within the step tolerance:
//!   (a) no point of a ray before its hit (or anywhere, for a background pixel) is inside the
//!   solid, sampled at a quarter of the thinnest wall; (b) at a hit, the field is at most four
//!   step tolerances (the field is 1-Lipschitz, so the surface is that near). Models are unions of
//!   boxes and spheres with, half the time, a wall thinner than a pixel's step. Planted:
//!   `PointStep` (the tracer trusts the field at a segment's end instead of its interval: it steps
//!   past the thin wall, or stops short of a surface), caught as `Inside` or `FarHit`.

use core::fmt;

use blaze_cad_field::{BoxOpts, CompileOpts, Graph, GraphOpts, Outside, Placement, Scratch, Solid, SphereOpts, compile, eval_point};
use blaze_cad_out::PngOpts;
use blaze_own::{Alloc, LinearGuard, cap};
use blaze_sim::{Broken, Config, NoPlant, Planted, Tape, check, controls};
use blaze_units::{Angle, Length};

use crate::{
    Camera, GBufferPixel, HighlightStyle, MaterialLook, MaterialMaps, MeshHighlight, MeshNormalSource,
    MeshPictureOpts, MeshPicturePlant, MeshScenePart, PANEL_BORDER_PX, PbrOpts, PbrRenderParams, Picture,
    PictureError, PictureOpts, PicturePlant, PreparedMeshScene, Projection, QuadOpts, RenderMode, Shading,
    SmartMaterial, StripLight, StudioOpts, TextureMap, View, Wireframe, ZebraOpts, compose_grid,
    compose_side_by_side, diff_pictures, finish_pbr_frame, quad_preview, render, render_mesh,
    render_mesh_scene, render_mesh_scene_planted, render_planted, render_untiled, work_vec,
};

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn harness(e: impl fmt::Debug) -> Broken<PictureBroken> {
    let mut message = Default::default();
    let Ok(()) = fmt::write(&mut message, format_args!("{e:?}")) else { panic!("format harness error") };
    Broken::Harness(message)
}

#[derive(Clone, PartialEq, Debug)]
enum PictureBroken {
    /// A point before the hit (or on a background ray) is inside.
    Inside { x: u32, y: u32, t: f64, hit: f64 },
    /// The field at a hit is farther than the bound.
    FarHit { x: u32, y: u32, value: f64, bound: f64 },
    Wrong { why: &'static str },
    WrongLengths { bytes: usize, depths: usize },
    PngHeader { head: Option<[u8; 8]> },
    RayCount { tiled: u64, untiled: u64 },
    DepthMismatch { x: u32, y: u32, tiled: f64, untiled: f64, tolerance: f64, field: Option<f64> },
    CenterDepth { got: f64, want: f64 },
}

impl fmt::Display for PictureBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl blaze_sim::Plant<PictureBroken> for PicturePlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::PointStep];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::PointStep => "PointStep",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<PictureBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::PointStep => blaze_sim::Expect::new(
                stringify!(PictureBroken::Inside { .. } | PictureBroken::FarHit { .. }),
                |broken| matches!(broken, PictureBroken::Inside { .. } | PictureBroken::FarHit { .. }),
            ),
        }
    }
}

/// The model: one to three blobs (spheres or cubes, millimetres) and maybe a thin square wall
/// through the origin; returns the tape and the thinnest wall in metres.
fn model(tape: &Tape) -> Result<(blaze_cad_field::Tape<'static>, f64), Broken<PictureBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let mut acc: Option<Solid<Outside>> = None;
    let mut thinnest = 0.024f64;
    for _ in 0..tape.int_in(1..=3usize, "blobs") {
        let size = f64::from(tape.int_in(12..=40i32, "size"));
        let s = if tape.coin("sphere") {
            g.sphere(SphereOpts { radius: Length::mm(size), .. })
        } else {
            g.cuboid(BoxOpts { size: [Length::mm(2.0 * size); 3], .. })
        }
        .map_err(harness)?;
        let mut at = [0.0f64; 3];
        for c in &mut at {
            *c = f64::from(tape.int_in(-60..=60i32, "at"));
        }
        let s = g.place(s, Placement::shift(Length::mm(at[0]), Length::mm(at[1]), Length::mm(at[2]))).map_err(harness)?;
        acc = Some(match acc {
            None => s.weaken::<Outside>(),
            Some(a) => g.union(a, s).map_err(harness)?,
        });
    }
    if tape.coin("wall") {
        let thickness = f64::from(tape.int_in(4..=10i32, "thickness")) / 10.0;
        let axis = tape.index(3, "wall axis");
        let mut size = [Length::mm(120.0); 3];
        size[axis] = Length::mm(thickness);
        let wall = g.cuboid(BoxOpts { size, .. }).map_err(harness)?;
        thinnest = thinnest.min(thickness / 1000.0);
        acc = Some(match acc {
            None => wall.weaken::<Outside>(),
            Some(a) => g.union(a, wall).map_err(harness)?,
        });
    }
    let root = acc.ok_or_else(|| harness("no solid"))?;
    let t = compile(&g, root.id(), CompileOpts { alloc: heap(), .. }).map_err(harness)?;
    Ok((t, thinnest))
}

fn view(tape: &Tape) -> View {
    // An eye 400 mm out, never straight above or below (the up direction is +z).
    let turn = f64::from(tape.int_in(0..=359i32, "azimuth"));
    let rise = f64::from(tape.int_in(-60..=60i32, "elevation"));
    let (st, ct) = blaze_math::sin_cos(turn * (core::f64::consts::PI / 180.0));
    let (sr, cr) = blaze_math::sin_cos(rise * (core::f64::consts::PI / 180.0));
    let r = 400.0;
    let eye = [Length::mm(r * cr * ct), Length::mm(r * cr * st), Length::mm(r * sr)];
    let projection = if tape.coin("perspective") {
        Projection::Perspective { fov: Angle::degrees(f64::from(tape.int_in(20..=60i32, "fov"))) }
    } else {
        Projection::Orthographic { height: Length::mm(f64::from(tape.int_in(150..=300i32, "height"))) }
    };
    View { eye, target: [Length::ZERO; 3], projection, width: 24, height: 24, .. }
}

fn silhouette_case(tape: &Tape, plant: impl Planted<PicturePlant>) -> Result<(), Broken<PictureBroken>> {
    let (t, thinnest) = model(tape)?;
    let v = view(tape);
    let o = PictureOpts { alloc: heap(), scratch: heap(), .. };
    let pic = render_planted(&t, v, o, plant).map_err(harness)?;
    let cam = Camera::new(&v).map_err(harness)?;
    let mut sc = Scratch::new(heap());
    let (w, h) = (v.width, v.height);
    if pic.pixels().len() != crate::idx(w * h * 4) || pic.depth().len() != crate::idx(w * h) {
        return Err(Broken::Oracle(PictureBroken::WrongLengths { bytes: pic.pixels().len(), depths: pic.depth().len() }));
    }

    // (b) every hit is near the surface.
    for y in 0..h {
        for x in 0..w {
            let hit = pic.depth()[crate::idx(y * w + x)];
            if !hit.is_finite() {
                continue;
            }
            let (origin, dir) = cam.ray(x, y);
            let value = eval_point(&t, origin + dir * hit, &mut sc).map_err(harness)?;
            // The hit segment is at most a tolerance long and its interval reaches zero; the
            // interval of these fields over so small a box is within a few lengths of exact.
            let bound = 4.0 * cam.tolerance_at(hit, o.pixel_fraction);
            if !(value <= bound) {
                return Err(Broken::Oracle(PictureBroken::FarHit { x, y, value, bound }));
            }
        }
    }

    // (a) along drawn rays, nothing inside before the hit.
    let box_ = t.aabb();
    let spacing = thinnest / 4.0;
    for _ in 0..8 {
        let (x, y) = (tape.int_in(0..=w - 1, "x"), tape.int_in(0..=h - 1, "y"));
        let hit = pic.depth()[crate::idx(y * w + x)];
        let (origin, dir) = cam.ray(x, y);
        let Some((t0, t1)) = crate::slab(&box_, origin, dir) else { continue };
        let end = if hit.is_finite() { hit } else { t1 };
        let mut s = t0;
        let mut samples = 0u32;
        while s < end && samples < 100_000 {
            if eval_point(&t, origin + dir * s, &mut sc).map_err(harness)? < 0.0 {
                return Err(Broken::Oracle(PictureBroken::Inside { x, y, t: s, hit }));
            }
            s += spacing;
            samples += 1;
        }
    }
    Ok(())
}

#[test]
fn silhouette_agrees_with_membership() {
    check(Config::cases(60), |tape| silhouette_case(tape, NoPlant));
}

#[test]
fn picture_plants_are_caught() {
    controls::<_, PicturePlant>(Config::cases(120), silhouette_case);
}

fn png_opts() -> PngOpts<'static, 'static> {
    PngOpts {
        level: blaze_deflate::Level::Fast,
        limits: blaze_cad_out::Limits::SHIPPED,
        alloc: heap(),
        scratch: heap(),
    }
}

/// The bytes are a function of the inputs: two renders of one view are equal, and the PNG of one
/// starts with the signature.
#[test]
fn render_is_deterministic() {
    check(Config::cases(10), |tape| {
        let (t, _) = model(tape)?;
        let v = view(tape);
        let o = PictureOpts { alloc: heap(), scratch: heap(), .. };
        let a = render(&t, v, o).map_err(harness)?;
        let b = render(&t, v, o).map_err(harness)?;
        if a.pixels() != b.pixels() {
            return Err(Broken::Oracle(PictureBroken::Wrong { why: "two renders differ" }));
        }
        let png = a.png(png_opts()).map_err(harness)?;
        let head = png.first_chunk::<8>().copied();
        if head != Some(*b"\x89PNG\r\n\x1a\n") {
            return Err(Broken::Oracle(PictureBroken::PngHeader { head }));
        }
        Ok(())
    });
}

fn luma(px: &[u8]) -> f64 {
    0.2126 * f64::from(px[0]) + 0.7152 * f64::from(px[1]) + 0.0722 * f64::from(px[2])
}

/// Tiled frustum culling and per-tile tape simplification agree with the untiled reference across
/// random models and perspective/orthographic views, and actively cull & simplify multi-part models.
#[test]
fn tiled_matches_untiled_parity() {
    check(Config::cases(40), |tape| {
        let (t, _) = model(tape)?;
        let mut v = view(tape);
        v.width = 48;
        v.height = 48;
        let o = PictureOpts { alloc: heap(), scratch: heap(), .. };
        let tiled = render(&t, v, o).map_err(harness)?;
        let untiled = render_untiled(&t, v, o).map_err(harness)?;
        let cam = Camera::new(&v).map_err(harness)?;
        if tiled.stats.rays != untiled.stats.rays {
            return Err(Broken::Oracle(PictureBroken::RayCount { tiled: tiled.stats.rays, untiled: untiled.stats.rays }));
        }
        let mut sc = Scratch::new(heap());
        for y in 0..v.height {
            for x in 0..v.width {
                let idx = crate::idx(y * v.width + x);
                let (dt, du) = (tiled.depth()[idx], untiled.depth()[idx]);
                match (dt.is_finite(), du.is_finite()) {
                    (true, true) => {
                        let tol = 2.0 * cam.tolerance_at(dt.max(du), o.pixel_fraction);
                        if (dt - du).abs() > tol {
                            return Err(Broken::Oracle(PictureBroken::DepthMismatch {
                                x, y, tiled: dt, untiled: du, tolerance: tol, field: None,
                            }));
                        }
                    }
                    (false, false) => {}
                    (true, false) | (false, true) => {
                        // Only possible at a grazing edge within step tolerance; verify the hit
                        // point is genuinely near zero and never falsely culled inside.
                        let d = if dt.is_finite() { dt } else { du };
                        let (origin, dir) = cam.ray(x, y);
                        let val = eval_point(&t, origin + dir * d, &mut sc).map_err(harness)?;
                        let tol = 4.0 * cam.tolerance_at(d, o.pixel_fraction);
                        if !(val.abs() <= tol) {
                            return Err(Broken::Oracle(PictureBroken::DepthMismatch {
                                x, y, tiled: dt, untiled: du, tolerance: tol, field: Some(val),
                            }));
                        }
                    }
                }
            }
        }
        Ok(())
    });

    // Multi-part model exercises both tile culling and per-tile tape simplification.
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let mut acc: Option<Solid<Outside>> = None;
    for i in 0..8 {
        let Ok(s) = g.sphere(SphereOpts { radius: Length::mm(14.0), .. }) else { panic!("sphere") };
        let Ok(s) = g.place(s, Placement::shift(Length::mm(45.0 * f64::from(i) - 157.5), Length::ZERO, Length::ZERO)) else { panic!("place") };
        acc = Some(match acc {
            None => s.weaken::<Outside>(),
            Some(a) => match g.union(a, s) {
                Ok(joined) => joined,
                Err(error) => panic!("union failed: {error:?}"),
            },
        });
    }
    let Some(solid) = acc else { panic!("empty multi-part model") };
    let Ok(tape) = compile(&g, solid.id(), CompileOpts { alloc: heap(), .. }) else { panic!("tape") };
    let v = View {
        eye: [Length::mm(0.0), Length::mm(-500.0), Length::mm(120.0)],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(40.0) },
        width: 96,
        height: 96,
        ..
    };
    let Ok(pic) = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), .. }) else { panic!("render") };
    assert!(pic.stats.tiles_culled > 0, "expected empty tiles to be culled");
    assert!(pic.stats.tiles_simplified > 0, "expected non-empty tiles to simplify the tape");
    assert!(pic.stats.hits > 0);
}

/// Distance-bound stride acceleration never skips past an ultra-thin (50 µm) wall in front of a
/// larger solid, from both head-on and oblique perspective/orthographic views.
#[test]
fn thin_wall_never_skipped_by_stride_acceleration() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(wall) = g
        .cuboid(BoxOpts { size: [Length::mm(0.05), Length::mm(120.0), Length::mm(120.0)], .. }) else { panic!("thin wall") };
    let Ok(back) = g.cuboid(BoxOpts { size: [Length::mm(40.0), Length::mm(120.0), Length::mm(120.0)], .. }) else { panic!("back") };
    let Ok(back) = g.place(back, Placement::shift(Length::mm(-40.0), Length::ZERO, Length::ZERO)) else { panic!("place back") };
    let Ok(solid) = g.union(wall, back) else { panic!("union") };
    let Ok(tape) = compile(&g, solid.id(), CompileOpts { alloc: heap(), .. }) else { panic!("tape") };

    let views = [
        View {
            eye: [Length::mm(300.0), Length::ZERO, Length::ZERO],
            target: [Length::ZERO; 3],
            projection: Projection::Perspective { fov: Angle::degrees(35.0) },
            width: 32,
            height: 32,
            ..
        },
        View {
            eye: [Length::mm(240.0), Length::mm(180.0), Length::mm(40.0)],
            target: [Length::ZERO; 3],
            projection: Projection::Orthographic { height: Length::mm(100.0) },
            width: 32,
            height: 32,
            ..
        },
    ];

    for v in views {
        let Ok(pic) = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), .. }) else { panic!("render") };
        let Ok(cam) = Camera::new(&v) else { panic!("cam") };
        // Centre pixel must hit the front face of the thin wall at x = +0.025 mm, never the box at x = -20 mm.
        let (cx, cy) = (v.width / 2, v.height / 2);
        let d = pic.depth()[crate::idx(cy * v.width + cx)];
        assert!(d.is_finite(), "centre ray must hit the thin wall");
        let (o, dir) = cam.ray(cx, cy);
        let p = o + dir * d;
        assert!(
            p.x > -0.0005 && p.x < 0.002,
            "ray skipped the 50 µm wall at x=0: hit at x={} m (back box is at x=-0.02 m)",
            p.x
        );
    }
}

/// Studio SDF ambient occlusion darkens concave 90° corners relative to AO-off while leaving
/// exposed exterior faces unaffected.
#[test]
fn studio_ao_darkens_concave_corner() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(floor) = g.cuboid(BoxOpts { size: [Length::mm(120.0), Length::mm(120.0), Length::mm(10.0)], .. }) else { panic!("floor") };
    let Ok(floor) = g.place(floor, Placement::shift(Length::mm(50.0), Length::ZERO, Length::mm(-5.0))) else { panic!("place floor") };
    let Ok(wall) = g.cuboid(BoxOpts { size: [Length::mm(10.0), Length::mm(120.0), Length::mm(120.0)], .. }) else { panic!("wall") };
    let Ok(wall) = g.place(wall, Placement::shift(Length::mm(-5.0), Length::ZERO, Length::mm(55.0))) else { panic!("place wall") };
    let Ok(bracket) = g.union(floor, wall) else { panic!("bracket") };
    let Ok(tape) = compile(&g, bracket.id(), CompileOpts { alloc: heap(), .. }) else { panic!("tape") };

    let v = View {
        eye: [Length::mm(140.0), Length::ZERO, Length::mm(140.0)],
        target: [Length::mm(35.0), Length::ZERO, Length::ZERO],
        projection: Projection::Orthographic { height: Length::mm(110.0) },
        width: 64,
        height: 64,
        ..
    };
    let studio = |opts| render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), shading: Shading::Studio(opts), .. });
    let Ok(no_ao) = studio(StudioOpts { ao_strength: 0.0, shadow_strength: 0.0, .. }) else { panic!("no_ao") };
    let Ok(with_ao) = studio(StudioOpts { ao_strength: 0.85, ao_steps: 5, shadow_strength: 0.0, .. }) else { panic!("with_ao") };

    let Ok(cam) = Camera::new(&v) else { panic!("cam") };
    let mut corner_delta = 0.0f64;
    let mut exposed_delta = f64::INFINITY;
    let mut corner_hits = 0u32;
    let mut exposed_hits = 0u32;
    for y in 0..v.height {
        for x in 0..v.width {
            let idx = crate::idx(y * v.width + x);
            let d = with_ao.depth()[idx];
            if !d.is_finite() {
                continue;
            }
            let (o, dir) = cam.ray(x, y);
            let p = o + dir * d;
            // Floor pixels (`z ≈ 0`): compare near the vertical wall (`x ∈ 1..8 mm`) vs exposed (`x > 55 mm`).
            if p.z.abs() < 0.001 && p.y.abs() < 0.02 {
                let l_off = luma(&no_ao.pixels()[idx * 4..idx * 4 + 4]);
                let l_on = luma(&with_ao.pixels()[idx * 4..idx * 4 + 4]);
                let delta = l_off - l_on;
                if p.x > 0.001 && p.x < 0.008 {
                    corner_hits += 1;
                    corner_delta = corner_delta.max(delta);
                } else if p.x > 0.055 && p.x < 0.095 {
                    exposed_hits += 1;
                    exposed_delta = exposed_delta.min(delta.abs());
                }
            }
        }
    }
    assert!(corner_hits > 0 && exposed_hits > 0, "expected both corner ({corner_hits}) and exposed ({exposed_hits}) floor hits");
    assert!(corner_delta > 12.0, "AO should darken concave corner noticeably, got delta={corner_delta}");
    assert!(exposed_delta < 2.0, "AO should not darken exposed open floor, got delta={exposed_delta}");
}

/// Studio soft SDF shadows darken the floor region occluded from the key light while leaving
/// unoccluded floor pixels bright.
#[test]
fn studio_soft_shadows_darken_occluded_floor() {
    let v = View {
        eye: [Length::mm(0.0), Length::mm(-220.0), Length::mm(180.0)],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(40.0) },
        width: 64,
        height: 64,
        ..
    };
    let Ok(cam) = Camera::new(&v) else { panic!("cam") };
    let Some(key_dir) = (cam.up * 0.72 - cam.right * 0.45 - cam.forward * 0.52).normalized() else { panic!("key_dir") };

    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(floor) = g.cuboid(BoxOpts { size: [Length::mm(240.0), Length::mm(240.0), Length::mm(10.0)], .. }) else { panic!("floor") };
    let Ok(floor) = g.place(floor, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(-5.0))) else { panic!("place floor") };
    // Place an occluder sphere directly along `key_dir` from the floor centre `(0, 0, 0)`.
    let Ok(occluder) = g.sphere(SphereOpts { radius: Length::mm(20.0), .. }) else { panic!("occluder") };
    let Ok(occluder) = g
        .place(
            occluder,
            Placement::shift(Length::m(key_dir.x * 0.07), Length::m(key_dir.y * 0.07), Length::m(key_dir.z * 0.07)),
        ) else { panic!("place occluder") };
    let Ok(scene) = g.union(floor, occluder) else { panic!("scene") };
    let Ok(tape) = compile(&g, scene.id(), CompileOpts { alloc: heap(), .. }) else { panic!("tape") };

    let studio = |opts| render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), shading: Shading::Studio(opts), .. });
    let Ok(unshadowed) = studio(StudioOpts { ao_strength: 0.0, shadow_strength: 0.0, .. }) else { panic!("unshadowed") };
    let Ok(shadowed) = studio(StudioOpts { ao_strength: 0.0, shadow_strength: 0.80, shadow_softness: 12.0, shadow_steps: 48, .. }) else { panic!("shadowed") };

    // Centre pixel hits `(0, 0, 0)` on the floor directly beneath the key-light occluder.
    let centre_idx = crate::idx((v.height / 2) * v.width + (v.width / 2));
    let l_unshadowed = luma(&unshadowed.pixels()[centre_idx * 4..centre_idx * 4 + 4]);
    let l_shadowed = luma(&shadowed.pixels()[centre_idx * 4..centre_idx * 4 + 4]);
    assert!(
        l_unshadowed - l_shadowed > 25.0,
        "occluded floor pixel should be much darker with shadows enabled: unshadowed={l_unshadowed}, shadowed={l_shadowed}"
    );

    // An unoccluded floor pixel on the far right should match closely.
    let lit_idx = crate::idx((v.height / 2) * v.width + (v.width - 8));
    assert!(shadowed.depth()[lit_idx].is_finite(), "far-right pixel should hit floor");
    let l_lit_off = luma(&unshadowed.pixels()[lit_idx * 4..lit_idx * 4 + 4]);
    let l_lit_on = luma(&shadowed.pixels()[lit_idx * 4..lit_idx * 4 + 4]);
    assert!(
        (l_lit_off - l_lit_on).abs() < 2.0,
        "unoccluded floor pixel should stay bright: off={l_lit_off}, on={l_lit_on}"
    );
}

fn sphere_view() -> View {
    View {
        eye: [Length::mm(180.0), Length::ZERO, Length::ZERO],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(38.0) },
        width: 48,
        height: 48,
        ..
    }
}

/// 2×2 RGSS supersampling traces 4 rays per pixel and produces smooth intermediate edge colors
/// along curved silhouettes.
#[test]
fn supersample_2x2_smooths_silhouettes() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(ball) = g.sphere(SphereOpts { radius: Length::mm(40.0), .. }) else { panic!("sphere") };
    let Ok(tape) = compile(&g, ball.id(), CompileOpts { alloc: heap(), .. }) else { panic!("tape") };

    let v = sphere_view();
    let bg = [255, 255, 255, 255];
    let col = [20, 40, 80];

    let Ok(s1) = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), background: bg, colour: col, supersample: 1, .. }) else { panic!("1x") };
    let Ok(s2) = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), background: bg, colour: col, supersample: 2, .. }) else { panic!("2x") };

    assert_eq!(s1.stats.rays, u64::from(v.width * v.height));
    assert_eq!(s2.stats.rays, 4 * u64::from(v.width * v.height));

    let intermediate = |p: &Picture<'_>| {
        p.pixels().chunks_exact(4).filter(|px| px[0] >= 60 && px[0] <= 240).count()
    };
    assert_eq!(intermediate(&s1), 0, "1x1 classic render of dark solid on white bg has no blended silhouette pixels");
    assert!(intermediate(&s2) >= 20, "2x2 RGSS should produce smooth intermediate silhouette pixels, got {}", intermediate(&s2));

    // PNG stores straight alpha. The RGB of an invisible background must not
    // contaminate partially covered pixels, even when the background is white.
    let clear = [255, 255, 255, 0];
    let Ok(transparent) = render(&tape, v, PictureOpts {
        alloc: heap(), scratch: heap(), background: clear, colour: [0; 3], supersample: 2, ..
    }) else { panic!("transparent silhouette") };
    assert_eq!(&transparent.pixels()[..4], &clear);
    let mut edges = 0;
    for px in transparent.pixels().chunks_exact(4) {
        if px[3] > 0 && px[3] < 255 {
            assert_eq!(&px[..3], &[0, 0, 0]);
            edges += 1;
        }
    }
    assert!(edges > 0);

    // Invalid supersample values return typed errors.
    for supersample in [0, 3] {
        let invalid = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), supersample, .. });
        let Err(error) = invalid else { panic!("accepted supersample {supersample}") };
        assert_eq!(error, PictureError::BadSupersample { supersample });
    }
}

/// Normal, Depth, and Matcap render modes produce accurate visual encodings.
#[test]
fn normals_depth_and_matcap_modes() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(ball) = g.sphere(SphereOpts { radius: Length::mm(40.0), .. }) else { panic!("sphere") };
    let Ok(tape) = compile(&g, ball.id(), CompileOpts { alloc: heap(), .. }) else { panic!("tape") };

    let v = View {
        eye: [Length::mm(200.0), Length::ZERO, Length::ZERO],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(35.0) },
        width: 48,
        height: 48,
        ..
    };
    let bg = [10, 20, 30, 255];

    let Ok(normals) = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), background: bg, mode: RenderMode::Normals, .. }) else { panic!("normals") };
    let c = crate::idx((v.height / 2) * v.width + (v.width / 2));
    let cpx = &normals.pixels()[c * 4..c * 4 + 4];
    // Front of sphere faces +X -> RGB ≈ [255, 128, 128, 255].
    assert!(cpx[0] >= 250, "front normal R should be ~255, got {}", cpx[0]);
    assert!((i32::from(cpx[1]) - 128).abs() <= 8, "front normal G should be ~128, got {}", cpx[1]);
    assert!((i32::from(cpx[2]) - 128).abs() <= 8, "front normal B should be ~128, got {}", cpx[2]);
    assert_eq!(&normals.pixels()[0..4], &bg, "background pixel must stay background");

    let Ok(depth) = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), background: bg, mode: RenderMode::Depth, .. }) else { panic!("depth") };
    assert_eq!(depth.stats.grads, 0, "depth mode should not evaluate gradients");
    let near_val = depth.pixels()[c * 4];
    // Find a hit pixel farther from centre (greater depth -> darker).
    let mut far_val = near_val;
    for x in 0..v.width / 2 {
        let idx = crate::idx((v.height / 2) * v.width + x);
        if depth.depth()[idx].is_finite() {
            far_val = depth.pixels()[idx * 4];
            break;
        }
    }
    assert!(near_val > far_val + 30, "nearer sphere centre ({near_val}) must be brighter than limb ({far_val})");

    let Ok(matcap) = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), background: bg, mode: RenderMode::Matcap, .. }) else { panic!("matcap") };
    assert_eq!(&matcap.pixels()[0..4], &bg);
    assert_ne!(&matcap.pixels()[c * 4..c * 4 + 4], &bg);
}

/// Studio shading with 2×2 RGSS and all render modes are strictly bit-for-bit deterministic.
#[test]
fn studio_and_modes_are_bit_deterministic() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(box_) = g.cuboid(BoxOpts { size: [Length::mm(60.0), Length::mm(60.0), Length::mm(20.0)], round: Length::mm(3.0), .. }) else { panic!("box") };
    let Ok(ball) = g.sphere(SphereOpts { radius: Length::mm(22.0), .. }) else { panic!("ball") };
    let Ok(ball) = g.place(ball, Placement::shift(Length::mm(10.0), Length::mm(-8.0), Length::mm(20.0))) else { panic!("place") };
    let Ok(solid) = g.union(box_, ball) else { panic!("union") };
    let Ok(tape) = compile(&g, solid.id(), CompileOpts { alloc: heap(), .. }) else { panic!("tape") };

    let v = View {
        eye: [Length::mm(140.0), Length::mm(-120.0), Length::mm(100.0)],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(38.0) },
        width: 36,
        height: 36,
        ..
    };

    let configs = [
        (RenderMode::Shaded, Shading::Studio(StudioOpts::DEFAULT), 2u8),
        (RenderMode::Normals, Shading::Classic, 2u8),
        (RenderMode::Depth, Shading::Classic, 1u8),
        (RenderMode::Matcap, Shading::Classic, 2u8),
    ];

    for (mode, shading, supersample) in configs {
        let o = PictureOpts { alloc: heap(), scratch: heap(), mode, shading, supersample, .. };
        let Ok(a) = render(&tape, v, o) else { panic!("render a") };
        let Ok(b) = render(&tape, v, o) else { panic!("render b") };
        assert_eq!(a.pixels(), b.pixels(), "pixels differ for {mode:?}");
        assert_eq!(a.stats, b.stats, "stats differ for {mode:?}");
        for (da, db) in a.depth().iter().zip(b.depth().iter()) {
            assert_eq!(da.to_bits(), db.to_bits(), "depth bits differ for {mode:?}");
        }
    }
}

impl blaze_sim::Plant<PictureBroken> for MeshPicturePlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[
        Self::IgnoreTransform,
        Self::FlatOnly,
        Self::IgnoreHighlights,
        Self::IgnoreTextures,
    ];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::IgnoreTransform => "IgnoreTransform",
            Self::FlatOnly => "FlatOnly",
            Self::IgnoreHighlights => "IgnoreHighlights",
            Self::IgnoreTextures => "IgnoreTextures",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<PictureBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::IgnoreTransform => blaze_sim::Expect::new(
                stringify!(PictureBroken::Wrong { .. } | PictureBroken::CenterDepth { .. }),
                |broken| matches!(broken, PictureBroken::Wrong { .. } | PictureBroken::CenterDepth { .. }),
            ),
            Self::FlatOnly => blaze_sim::Expect::new(
                stringify!(PictureBroken::Wrong { .. }),
                |broken| matches!(broken, PictureBroken::Wrong { .. }),
            ),
            Self::IgnoreHighlights => blaze_sim::Expect::new(
                stringify!(PictureBroken::Wrong { .. }),
                |broken| matches!(broken, PictureBroken::Wrong { .. }),
            ),
            Self::IgnoreTextures => blaze_sim::Expect::new(
                stringify!(PictureBroken::Wrong { .. }),
                |broken| matches!(broken, PictureBroken::Wrong { .. }),
            ),
        }
    }
}

fn mesh_preview_case(tape: &Tape, plant: impl Planted<MeshPicturePlant>) -> Result<(), Broken<PictureBroken>> {
    use blaze_cad_mesh::{FeatureRegion, MeshOpts, ShadeOpts, mesh, shade};
    use blaze_cad_out::{Material, Matrix, Transform};
    use blaze_math::Vec3;

    let radius_mm = f64::from(tape.int_in(22..=34i32, "radius mm"));
    let shift_x_mm = f64::from(tape.int_in(40..=70i32, "shift x mm"));
    let shift_z_mm = f64::from(tape.int_in(-12..=12i32, "shift z mm"));

    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let ball = g.sphere(SphereOpts { radius: Length::mm(radius_mm), .. }).map_err(harness)?;
    let tape_s = compile(&g, ball.id(), CompileOpts { alloc: heap(), .. }).map_err(harness)?;
    let meshed = mesh(&tape_s, MeshOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(1.5), .. }).map_err(harness)?;
    // Re-shade with smooth normals (`cos_crease = 0.0` so sphere normals interpolate smoothly).
    let smooth = shade(&meshed.mesh.view(), ShadeOpts { cos_crease: 0.0, alloc: heap(), scratch: heap() }).map_err(harness)?;

    // Shift the sphere so IgnoreTransform fails to hit at the shifted target.
    let shifted = Transform::Matrix(Matrix {
        linear: [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        translation: [shift_x_mm / 1000.0, 0.0, shift_z_mm / 1000.0],
    });
    let parts = [MeshScenePart { mesh: smooth.view(), parent: None, transform: shifted, tint_override: None }];
    const MAT: [Material<'static>; 1] = [Material {
        name: "wood",
        base_colour: [0.55, 0.35, 0.18, 1.0],
        metallic: 0.0,
        roughness: 0.7,
        ..
    }];
    let v = View {
        eye: [Length::mm(shift_x_mm), Length::mm(-140.0), Length::mm(shift_z_mm)],
        target: [Length::mm(shift_x_mm), Length::ZERO, Length::mm(shift_z_mm)],
        projection: Projection::Orthographic { height: Length::mm(radius_mm * 2.8) },
        width: 32,
        height: 32,
        ..
    };

    let shaded = render_mesh_scene_planted(
        &parts,
        &MAT,
        v,
        MeshPictureOpts {
            alloc: heap(),
            scratch: heap(),
            mode: RenderMode::Normals,
            normal_source: MeshNormalSource::Shading,
            ..
        },
        plant,
    )
    .map_err(harness)?;

    let flat = render_mesh_scene_planted(
        &parts,
        &MAT,
        v,
        MeshPictureOpts {
            alloc: heap(),
            scratch: heap(),
            mode: RenderMode::Normals,
            normal_source: MeshNormalSource::Geometric,
            ..
        },
        plant,
    )
    .map_err(harness)?;

    let center = 16usize * 32 + 16;
    if !shaded.depth()[center].is_finite() {
        return Err(Broken::Oracle(PictureBroken::Wrong {
            why: "center ray missed shifted sphere",
        }));
    }
    let want_t = (140.0 - radius_mm) / 1000.0;
    let got_t = shaded.depth()[center];
    if (got_t - want_t).abs() > 0.005 {
        return Err(Broken::Oracle(PictureBroken::CenterDepth { got: got_t, want: want_t }));
    }
    // Smooth shading normals must differ from flat geometric triangle normals on a coarse sphere.
    if shaded.pixels() == flat.pixels() {
        return Err(Broken::Oracle(PictureBroken::Wrong {
            why: "Shading normals matched Geometric normals on sphere",
        }));
    }

    // Highlight in part-local coordinates (front pole of the shifted sphere) must visibly alter
    // pixels under the shifted transform.
    let hl = [MeshHighlight {
        part_index: 0,
        region: FeatureRegion::Ball {
            center: Vec3::new(0.0, -radius_mm / 1000.0, 0.0),
            radius: Length::mm(radius_mm * 0.45),
        },
        style: HighlightStyle::Missed { colour: [250, 32, 64] },
    }];
    let highlighted = render_mesh_scene_planted(
        &parts,
        &MAT,
        v,
        MeshPictureOpts {
            alloc: heap(),
            scratch: heap(),
            mode: RenderMode::Normals,
            normal_source: MeshNormalSource::Shading,
            highlights: &hl,
            ..
        },
        plant,
    )
    .map_err(harness)?;
    if highlighted.pixels() == shaded.pixels() {
        return Err(Broken::Oracle(PictureBroken::Wrong {
            why: "missed-feature highlight left rendered pixels unchanged",
        }));
    }

    // Baked PBR base-colour texture on a UV-mapped quad must visibly alter rendered pixels
    // (catches `MeshPicturePlant::IgnoreTextures`).
    let quad_pos: [[f32; 3]; 4] = [[-0.05, 0.05, 0.0], [-0.05, -0.05, 0.0], [0.05, -0.05, 0.0], [0.05, 0.05, 0.0]];
    let quad_nrm: [[f32; 3]; 4] = [[0.0, 0.0, 1.0]; 4];
    let quad_uvs: [[f32; 2]; 4] = [[0.0, 0.0], [0.0, 1.0], [1.0, 1.0], [1.0, 0.0]];
    let quad_tris: [[u32; 3]; 2] = [[0, 1, 2], [0, 2, 3]];
    let quad_parts = [blaze_cad_mesh::PartId(0); 2];
    let quad_roles = [blaze_cad_mesh::MaterialRole(0); 2];
    let quad_view = blaze_cad_mesh::MeshView::new(blaze_cad_mesh::Columns {
        positions: &quad_pos,
        normals: &quad_nrm,
        tangents: &[],
        uvs: &quad_uvs,
        colours: &[],
        triangles: &quad_tris,
        parts: &quad_parts,
        roles: &quad_roles,
        creases: &[],
    })
    .map_err(harness)?;
    let quad_part = [MeshScenePart { mesh: quad_view, parent: None, transform: Transform::IDENTITY, tint_override: None }];
    const WHITE_MAT: [Material<'static>; 1] = [Material {
        name: "white",
        base_colour: [1.0, 1.0, 1.0, 1.0],
        metallic: 0.0,
        roughness: 0.6,
        ..
    }];
    let tex_rgba: [u8; 16] = [
        240, 20, 20, 255, 20, 40, 240, 255,
        240, 20, 20, 255, 20, 40, 240, 255,
    ];
    let maps = [MaterialMaps {
        base_colour: Some(TextureMap { width: 2, height: 2, rgba: &tex_rgba }),
        metallic_roughness: None,
        normal: None,
        normal_scale: 1.0,
    }];
    let qv = View {
        eye: [Length::ZERO, Length::ZERO, Length::mm(180.0)],
        target: [Length::ZERO; 3],
        up: [0.0, 1.0, 0.0],
        projection: Projection::Orthographic { height: Length::mm(80.0) },
        width: 16,
        height: 16,
        ..
    };
    let untextured = render_mesh_scene_planted(
        &quad_part,
        &WHITE_MAT,
        qv,
        MeshPictureOpts { alloc: heap(), scratch: heap(), shading: Shading::Classic, .. },
        plant,
    )
    .map_err(harness)?;
    let textured = render_mesh_scene_planted(
        &quad_part,
        &WHITE_MAT,
        qv,
        MeshPictureOpts { alloc: heap(), scratch: heap(), shading: Shading::Classic, material_maps: &maps, .. },
        plant,
    )
    .map_err(harness)?;
    if textured.pixels() == untextured.pixels() {
        return Err(Broken::Oracle(PictureBroken::Wrong {
            why: "material_maps left rendered pixels unchanged",
        }));
    }
    Ok(())
}

#[test]
fn mesh_preview_plants_are_caught() {
    controls::<_, MeshPicturePlant>(Config::cases(4), mesh_preview_case);
}

#[test]
fn mesh_preview_matches_sdf_silhouette_and_draws_wireframe() {
    use blaze_cad_mesh::{MeshOpts, mesh};
    use blaze_cad_out::Material;

    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(cube) = g.cuboid(BoxOpts { size: [Length::mm(50.0); 3], round: Length::mm(4.0), .. }) else { panic!("cube") };
    let Ok(tape) = compile(&g, cube.id(), CompileOpts { alloc: heap(), .. }) else { panic!("compile") };
    let Ok(meshed) = mesh(&tape, MeshOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(1.0), .. }) else { panic!("mesh") };

    let v = View {
        eye: [Length::mm(110.0), Length::mm(-110.0), Length::mm(90.0)],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(35.0) },
        width: 48,
        height: 48,
        ..
    };

    const MAT: [Material<'static>; 1] = [Material {
        name: "steel",
        base_colour: [0.62, 0.64, 0.68, 1.0],
        metallic: 0.85,
        roughness: 0.35,
        emissive: [0.0; 3],
        emissive_strength: None,
        clearcoat: None,
        double_sided: false,
        ..
    }];

    let Ok(sdf_pic) = render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), .. }) else { panic!("sdf render") };
    let preview = |supersample, wireframe| {
        render_mesh(meshed.mesh.view(), &MAT, v, MeshPictureOpts { alloc: heap(), scratch: heap(), supersample, wireframe, .. })
    };
    let Ok(mesh_pic1) = preview(2, Wireframe::Off) else { panic!("mesh render 1") };
    let Ok(mesh_pic2) = preview(2, Wireframe::Off) else { panic!("mesh render 2") };
    assert_eq!(mesh_pic1.pixels(), mesh_pic2.pixels(), "mesh preview must be bit-deterministic");

    // Silhouette hit agreement with the exact SDF render (interior pixels agree within tolerance).
    let mut both_hit = 0usize;
    for i in 0..(48 * 48) {
        if sdf_pic.depth()[i].is_finite() && mesh_pic1.depth()[i].is_finite() {
            both_hit += 1;
            let diff = (sdf_pic.depth()[i] - mesh_pic1.depth()[i]).abs();
            assert!(diff < 0.008, "pixel {i} depth diff {diff} too large");
        }
    }
    assert!(both_hit > 300, "expected substantial overlap with SDF render, got {both_hit}");

    // Wireframe overlay must visibly alter pixels relative to solid shading.
    let Ok(wire_pic) = preview(1, Wireframe::Overlay { width_px: 1.2, colour: [20, 20, 25] }) else { panic!("wireframe render") };
    let Ok(solid_1x) = preview(1, Wireframe::Off) else { panic!("solid 1x") };
    assert_ne!(wire_pic.pixels(), solid_1x.pixels(), "wireframe overlay must draw visible triangle edges");
}

/// Zebra reflection stripes produce smooth alternating bands on a curved sphere, shift with phase,
/// match deterministically on both SDF and mesh tracers, and exhibit a sharp step kink across a
/// 90° creased box edge.
#[test]
fn zebra_mode_shows_smooth_stripes_on_sphere_and_kink_on_creased_box() {
    use blaze_cad_mesh::{MeshOpts, ShadeOpts, mesh, shade};
    use blaze_cad_out::Material;

    let mut gs = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(ball) = gs.sphere(SphereOpts { radius: Length::mm(45.0), .. }) else { panic!("sphere") };
    let Ok(sphere_tape) = compile(&gs, ball.id(), CompileOpts { alloc: heap(), .. }) else { panic!("sphere tape") };

    let mut gb = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(cube) = gb.cuboid(BoxOpts { size: [Length::mm(80.0); 3], .. }) else { panic!("box") };
    let Ok(box_tape) = compile(&gb, cube.id(), CompileOpts { alloc: heap(), .. }) else { panic!("box tape") };

    // Oblique view looking directly across the sharp 90° vertical edge between the -Y and +X faces.
    let v = View {
        eye: [Length::mm(160.0), Length::mm(-160.0), Length::mm(40.0)],
        target: [Length::ZERO; 3],
        projection: Projection::Orthographic { height: Length::mm(120.0) },
        width: 48,
        height: 48,
        ..
    };

    let zebra = ZebraOpts { stripes: 12.0, axis: [1.0, 0.0, 0.0], phase: 0.0, .. };
    let stripes = |tape: &blaze_cad_field::Tape<'_>, opts| {
        render(tape, v, PictureOpts { alloc: heap(), scratch: heap(), mode: RenderMode::Zebra(opts), .. })
    };
    let Ok(z_sphere_1) = stripes(&sphere_tape, zebra) else { panic!("zebra sphere 1") };
    let Ok(z_sphere_2) = stripes(&sphere_tape, zebra) else { panic!("zebra sphere 2") };
    assert_eq!(z_sphere_1.pixels(), z_sphere_2.pixels(), "SDF zebra render must be bit-deterministic");

    // Across the sphere's centre row, reflection stripes must alternate between dark and light bands.
    let row_y = v.height / 2;
    let mut transitions = 0u32;
    let mut prev_bright: Option<bool> = None;
    let mut min_luma = f64::INFINITY;
    let mut max_luma = 0.0f64;
    for x in 0..v.width {
        let idx = crate::idx(row_y * v.width + x);
        if !z_sphere_1.depth()[idx].is_finite() {
            continue;
        }
        let l = luma(&z_sphere_1.pixels()[idx * 4..idx * 4 + 4]);
        min_luma = min_luma.min(l);
        max_luma = max_luma.max(l);
        let bright = l > 128.0;
        if prev_bright.is_some_and(|pb| pb != bright) {
            transitions += 1;
        }
        prev_bright = Some(bright);
    }
    assert!(max_luma - min_luma > 180.0, "sphere zebra stripes should span dark to light: min={min_luma}, max={max_luma}");
    assert!(transitions >= 6, "sphere centre scanline should show multiple zebra bands, got {transitions}");

    // Shifting phase or switching to world space must visibly move the reflected stripes.
    let Ok(z_shifted) = stripes(&sphere_tape, ZebraOpts { phase: 0.35, ..zebra }) else { panic!("zebra shifted") };
    assert_ne!(z_shifted.pixels(), z_sphere_1.pixels(), "zebra phase shift must roll stripes");

    let Ok(z_world) = stripes(&sphere_tape, ZebraOpts { stripes: 12.0, axis: [0.0, 0.0, 1.0], world_space: true, .. }) else { panic!("zebra world") };
    assert_ne!(z_world.pixels(), z_sphere_1.pixels(), "world-space zebra axis must differ from camera-space");

    // Creased sharp box: the -Y face (left of centre) and +X face (right of centre) have opposite
    // reflection projections along camera-right, creating a sharp 1-pixel discontinuity at the crease.
    let Ok(z_box) = stripes(&box_tape, zebra) else { panic!("zebra box") };
    let mut max_crease_jump = 0.0f64;
    let mut prev_hit_luma: Option<f64> = None;
    for x in 0..v.width {
        let idx = crate::idx(row_y * v.width + x);
        if z_box.depth()[idx].is_finite() {
            let l = luma(&z_box.pixels()[idx * 4..idx * 4 + 4]);
            if let Some(pl) = prev_hit_luma {
                max_crease_jump = max_crease_jump.max((l - pl).abs());
            }
            prev_hit_luma = Some(l);
        } else {
            prev_hit_luma = None;
        }
    }
    assert!(
        max_crease_jump > 180.0,
        "sharp 90° box crease must create a discontinuous zebra stripe kink/jump, got {max_crease_jump}"
    );

    // Exported mesh tracer also supports deterministic zebra reflection mode.
    let Ok(meshed) = mesh(&sphere_tape, MeshOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(1.5), .. }) else { panic!("mesh") };
    let Ok(smooth) = shade(&meshed.mesh.view(), ShadeOpts { cos_crease: 0.0, alloc: heap(), scratch: heap() }) else { panic!("shade") };
    const MAT: [Material<'static>; 1] = [Material {
        name: "body",
        base_colour: [0.6, 0.6, 0.6, 1.0],
        metallic: 0.5,
        roughness: 0.3,
        ..
    }];
    let mesh_stripes = || {
        render_mesh(smooth.view(), &MAT, v, MeshPictureOpts { alloc: heap(), scratch: heap(), mode: RenderMode::Zebra(zebra), .. })
    };
    let Ok(mesh_z1) = mesh_stripes() else { panic!("mesh zebra 1") };
    let Ok(mesh_z2) = mesh_stripes() else { panic!("mesh zebra 2") };
    assert_eq!(mesh_z1.pixels(), mesh_z2.pixels(), "mesh zebra render must be bit-deterministic");

    let mut mesh_min = f64::INFINITY;
    let mut mesh_max = 0.0f64;
    for i in 0..crate::idx(v.width * v.height) {
        if mesh_z1.depth()[i].is_finite() {
            let l = luma(&mesh_z1.pixels()[i * 4..i * 4 + 4]);
            mesh_min = mesh_min.min(l);
            mesh_max = mesh_max.max(l);
        }
    }
    assert!(mesh_max - mesh_min > 180.0, "mesh zebra must show high-contrast bands: min={mesh_min}, max={mesh_max}");
}

/// Movable studio strip lights add deterministic specular reflection ribbons on both SDF and mesh
/// studio renders, move when repositioned, and leave default `StudioOpts::DEFAULT` bit-identical.
#[test]
fn strip_lights_add_grazing_reflection_ribbons_deterministically() {
    use blaze_cad_mesh::{MeshOpts, ShadeOpts, mesh, shade};
    use blaze_cad_out::Material;

    assert_eq!(StudioOpts::DEFAULT.strip_lights, [None; 4]);

    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(ball) = g.sphere(SphereOpts { radius: Length::mm(42.0), .. }) else { panic!("sphere") };
    let Ok(tape) = compile(&g, ball.id(), CompileOpts { alloc: heap(), .. }) else { panic!("tape") };

    let v = sphere_view();

    // Baseline StudioOpts::DEFAULT (no strip lights).
    let sdf = |studio| {
        render(&tape, v, PictureOpts { alloc: heap(), scratch: heap(), colour: [80, 90, 105], shading: Shading::Studio(studio), .. })
    };
    let Ok(base_sdf) = sdf(StudioOpts::DEFAULT) else { panic!("base sdf") };
    let Ok(explicit_none) = sdf(StudioOpts { strip_lights: [None; 4], .. }) else { panic!("explicit none") };
    assert_eq!(base_sdf.pixels(), explicit_none.pixels(), "all-None strip lights must be bit-identical to default");

    // Overhead horizontal strip light vs grazing side strip light on SDF.
    let strip_horiz_opts = StudioOpts {
        strip_lights: [Some(StripLight::OVERHEAD_HORIZONTAL), None, None, None],
        ..
    };
    let strip_side_opts = StudioOpts {
        strip_lights: [Some(StripLight::GRAZING_SIDE), None, None, None],
        ..
    };

    let Ok(horiz_1) = sdf(strip_horiz_opts) else { panic!("horiz 1") };
    let Ok(horiz_2) = sdf(strip_horiz_opts) else { panic!("horiz 2") };
    assert_eq!(horiz_1.pixels(), horiz_2.pixels(), "strip light render must be bit-deterministic");

    let Ok(side_sdf) = sdf(strip_side_opts) else { panic!("side sdf") };
    assert_ne!(horiz_1.pixels(), side_sdf.pixels(), "repositioning strip light must move the reflection ribbon");

    let max_hit_delta = |a: &Picture<'_>, b: &Picture<'_>| -> f64 {
        let mut best = 0.0f64;
        for i in 0..crate::idx(v.width * v.height) {
            if a.depth()[i].is_finite() {
                let d = luma(&b.pixels()[i * 4..i * 4 + 4]) - luma(&a.pixels()[i * 4..i * 4 + 4]);
                best = best.max(d);
            }
        }
        best
    };
    let sdf_boost = max_hit_delta(&base_sdf, &horiz_1);
    assert!(sdf_boost > 35.0, "strip light should add bright specular ribbon on SDF sphere, got max delta={sdf_boost}");

    // Same verification on exported mesh studio PBR path.
    let Ok(meshed) = mesh(&tape, MeshOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(1.5), .. }) else { panic!("mesh") };
    let Ok(smooth) = shade(&meshed.mesh.view(), ShadeOpts { cos_crease: 0.0, alloc: heap(), scratch: heap() }) else { panic!("shade") };
    const MAT: [Material<'static>; 1] = [Material {
        name: "brushed_metal",
        base_colour: [0.22, 0.25, 0.30, 1.0],
        metallic: 0.75,
        roughness: 0.22,
        ..
    }];
    let preview = |studio| {
        render_mesh(smooth.view(), &MAT, v, MeshPictureOpts { alloc: heap(), scratch: heap(), shading: Shading::Studio(studio), .. })
    };
    let Ok(base_mesh) = preview(StudioOpts::DEFAULT) else { panic!("base mesh") };
    let Ok(strip_mesh_1) = preview(strip_side_opts) else { panic!("strip mesh 1") };
    let Ok(strip_mesh_2) = preview(strip_side_opts) else { panic!("strip mesh 2") };
    assert_eq!(strip_mesh_1.pixels(), strip_mesh_2.pixels(), "mesh strip light render must be bit-deterministic");

    let mesh_boost = max_hit_delta(&base_mesh, &strip_mesh_1);
    assert!(mesh_boost > 30.0, "grazing strip light should create bright ribbon on metallic mesh, got max delta={mesh_boost}");
}

/// Exported mesh renderer samples baked base-colour, metallic-roughness, and tangent-space normal
/// maps deterministically and catches `MeshPicturePlant::IgnoreTextures`.
#[test]
fn mesh_renderer_samples_baked_base_roughness_and_normal_maps_and_catches_plant() {
    use blaze_cad_mesh::{Columns, MaterialRole, MeshView, PartId};
    use blaze_cad_out::{Material, Transform};

    // Front-facing 100×100 mm quad in the z = 0 plane with unit +Z normals, +X tangents (w = +1),
    // and [0, 1]² UVs.
    let positions: [[f32; 3]; 4] = [[-0.05, 0.05, 0.0], [-0.05, -0.05, 0.0], [0.05, -0.05, 0.0], [0.05, 0.05, 0.0]];
    let normals: [[f32; 3]; 4] = [[0.0, 0.0, 1.0]; 4];
    let tangents: [[f32; 4]; 4] = [[1.0, 0.0, 0.0, 1.0]; 4];
    let uvs: [[f32; 2]; 4] = [[0.0, 0.0], [0.0, 1.0], [1.0, 1.0], [1.0, 0.0]];
    let triangles: [[u32; 3]; 2] = [[0, 1, 2], [0, 2, 3]];
    let parts_col = [PartId(0); 2];
    let roles_col = [MaterialRole(0); 2];

    let Ok(quad) = MeshView::new(Columns {
        positions: &positions,
        normals: &normals,
        tangents: &tangents,
        uvs: &uvs,
        colours: &[],
        triangles: &triangles,
        parts: &parts_col,
        roles: &roles_col,
        creases: &[],
    }) else { panic!("quad view") };
    let scene_parts = [MeshScenePart { mesh: quad, parent: None, transform: Transform::IDENTITY, tint_override: None }];

    const MAT: [Material<'static>; 1] = [Material {
        name: "baked_pbr",
        base_colour: [0.95, 0.95, 0.95, 1.0],
        metallic: 1.0,
        roughness: 1.0,
        ..
    }];

    // 4×4 base-colour map: left 2 columns vivid red, right 2 columns vivid blue.
    let mut base_rgba = [0u8; 4 * 4 * 4];
    // 4×4 metallic-roughness map: top 2 rows smooth metallic (G=25, B=230), bottom 2 rows rough dielectric (G=240, B=10).
    let mut mr_rgba = [0u8; 4 * 4 * 4];
    // 4×4 tangent-space normal map: left 2 columns tilted -X (R=35, G=128, B=220), right 2 columns tilted +X (R=220, G=128, B=220).
    let mut normal_rgba = [0u8; 4 * 4 * 4];

    for y in 0..4usize {
        for x in 0..4usize {
            let off = (y * 4 + x) * 4;
            let bc = if x < 2 { [240, 28, 28, 255] } else { [28, 52, 240, 255] };
            base_rgba[off..off + 4].copy_from_slice(&bc);

            let mr = if y < 2 { [0, 25, 230, 255] } else { [0, 240, 10, 255] };
            mr_rgba[off..off + 4].copy_from_slice(&mr);

            let nm = if x < 2 { [35, 128, 220, 255] } else { [220, 128, 220, 255] };
            normal_rgba[off..off + 4].copy_from_slice(&nm);
        }
    }

    let v = View {
        eye: [Length::ZERO, Length::ZERO, Length::mm(200.0)],
        target: [Length::ZERO; 3],
        up: [0.0, 1.0, 0.0],
        projection: Projection::Orthographic { height: Length::mm(80.0) },
        width: 32,
        height: 32,
        ..
    };

    // 1. Base-colour map sampling (left red, right blue).
    let base_maps = [MaterialMaps {
        base_colour: Some(TextureMap { width: 4, height: 4, rgba: &base_rgba }),
        metallic_roughness: None,
        normal: None,
        normal_scale: 1.0,
    }];
    let Ok(pic_base) = render_mesh_scene(
        &scene_parts,
        &MAT,
        v,
        MeshPictureOpts { alloc: heap(), scratch: heap(), shading: Shading::Classic, material_maps: &base_maps, .. },
    ) else { panic!("base map render") };
    let left_idx = (16 * 32 + 6) * 4;
    let right_idx = (16 * 32 + 25) * 4;
    assert!(
        pic_base.pixels()[left_idx] > pic_base.pixels()[left_idx + 2] + 80,
        "left half should sample red texels, got {:?}",
        &pic_base.pixels()[left_idx..left_idx + 4]
    );
    assert!(
        pic_base.pixels()[right_idx + 2] > pic_base.pixels()[right_idx] + 80,
        "right half should sample blue texels, got {:?}",
        &pic_base.pixels()[right_idx..right_idx + 4]
    );

    // 2. Tangent-space normal map sampling (visualized directly via RenderMode::Normals).
    let normal_maps = [MaterialMaps {
        base_colour: None,
        metallic_roughness: None,
        normal: Some(TextureMap { width: 4, height: 4, rgba: &normal_rgba }),
        normal_scale: 1.0,
    }];
    let Ok(pic_norm) = render_mesh_scene(
        &scene_parts,
        &MAT,
        v,
        MeshPictureOpts { alloc: heap(), scratch: heap(), mode: RenderMode::Normals, material_maps: &normal_maps, .. },
    ) else { panic!("normal map render") };
    let left_nx = pic_norm.pixels()[left_idx];
    let right_nx = pic_norm.pixels()[right_idx];
    assert!(
        right_nx > left_nx + 80,
        "tangent-space normal map should tilt left normal -X ({left_nx}) and right normal +X ({right_nx})"
    );

    // 3. Metallic-roughness map sampling (top smooth metallic vs bottom rough dielectric under studio + strip light).
    let mr_maps = [MaterialMaps {
        base_colour: None,
        metallic_roughness: Some(TextureMap { width: 4, height: 4, rgba: &mr_rgba }),
        normal: None,
        normal_scale: 1.0,
    }];
    let mr_studio = StudioOpts {
        ao_strength: 0.0,
        shadow_strength: 0.0,
        strip_lights: [
            Some(StripLight {
                direction: [0.0, 0.35, 0.94],
                tangent: [1.0, 0.0, 0.0],
                half_length: 0.12,
                half_width: 0.05,
                intensity: 1.8,
                ..
            }),
            None,
            None,
            None,
        ],
        ..
    };
    let Ok(pic_mr) = render_mesh_scene(
        &scene_parts,
        &MAT,
        v,
        MeshPictureOpts { alloc: heap(), scratch: heap(), shading: Shading::Studio(mr_studio), material_maps: &mr_maps, .. },
    ) else { panic!("metallic_roughness render") };
    let top_luma = luma(&pic_mr.pixels()[(6 * 32 + 16) * 4..(6 * 32 + 16) * 4 + 4]);
    let bot_luma = luma(&pic_mr.pixels()[(25 * 32 + 16) * 4..(25 * 32 + 16) * 4 + 4]);
    assert!(
        (bot_luma - top_luma).abs() > 25.0,
        "metallic-roughness map must produce distinct shading on top ({top_luma}) vs bottom ({bot_luma})"
    );

    // 4. Planted bug `MeshPicturePlant::IgnoreTextures` suppresses all baked maps and is caught.
    let full_maps = [MaterialMaps {
        base_colour: Some(TextureMap { width: 4, height: 4, rgba: &base_rgba }),
        metallic_roughness: Some(TextureMap { width: 4, height: 4, rgba: &mr_rgba }),
        normal: Some(TextureMap { width: 4, height: 4, rgba: &normal_rgba }),
        normal_scale: 1.0,
    }];
    let Ok(unplanted) = render_mesh_scene_planted(
        &scene_parts,
        &MAT,
        v,
        MeshPictureOpts { alloc: heap(), scratch: heap(), material_maps: &full_maps, .. },
        NoPlant,
    ) else { panic!("unplanted") };
    let Ok(planted) = render_mesh_scene_planted(
        &scene_parts,
        &MAT,
        v,
        MeshPictureOpts { alloc: heap(), scratch: heap(), material_maps: &full_maps, .. },
        MeshPicturePlant::IgnoreTextures,
    ) else { panic!("planted") };
    let Ok(no_maps) = render_mesh_scene(
        &scene_parts,
        &MAT,
        v,
        MeshPictureOpts { alloc: heap(), scratch: heap(), .. },
    ) else { panic!("no maps") };
    assert_eq!(planted.pixels(), no_maps.pixels(), "IgnoreTextures plant should match untextured render");
    assert_ne!(unplanted.pixels(), planted.pixels(), "baked PBR maps must alter output vs IgnoreTextures plant");

    // HDR previews use the same maps. Inspect the G-buffer before lighting or
    // tone mapping can hide an inverted axis, a dropped map or a channel swap.
    let pbr = PbrOpts {
        ground_plane: false, env_background: false, denoise: false, reflection_bounces: 0,
        ao_steps: 0, shadow_samples: 0, bloom_strength: 0.0, ..PbrOpts::STUDIO
    };
    let opts = MeshPictureOpts {
        alloc: heap(), scratch: heap(), shading: Shading::Pbr(pbr), material_maps: &full_maps,
        background: [255, 255, 255, 0], ..
    };
    let Ok(scene) = PreparedMeshScene::new(&scene_parts, &MAT, opts.fallback_colour, heap()) else { panic!("prepared quad") };
    let mut hdr = [[0.0; 3]; 4];
    let mut gbuf = [GBufferPixel::SKY; 4];
    let mut depth = [0.0; 4];
    let Ok(_) = scene.render_pbr_rows(
        View { width: 2, height: 2, ..v }, &opts, &pbr, 0, 2, &mut hdr, &mut gbuf, &mut depth,
    ) else { panic!("textured HDR") };
    assert!((f64::from(gbuf[0].albedo[0]) - 0.95 * crate::shade::srgb_to_linear(240)).abs() < 1e-6);
    assert!(gbuf[0].albedo[2] < 0.02 && gbuf[1].albedo[2] > 0.8);
    assert!(gbuf[0].normal[0] < -0.5 && gbuf[1].normal[0] > 0.5);
    assert!(gbuf[0].preserve > 0.5 && gbuf[2].preserve == 0.0);
    let Ok(stored) = scene.with_baked_maps(&full_maps) else { panic!("retain atlas") };
    let expected = gbuf;
    let small = View { width: 2, height: 2, ..v };
    let params = PbrRenderParams { supersample: 1, .. };
    gbuf = [GBufferPixel::SKY; 4];
    let Ok(_) = stored.as_ref().render_pbr_rows(small, &params, &pbr, 0, 2, &mut hdr, &mut gbuf, &mut depth)
        else { panic!("borrowed band uses retained atlas") };
    assert_eq!(gbuf, expected);
    let disabled = MeshPictureOpts { material_maps: &[MaterialMaps::NONE], ..opts };
    let Ok(_) = stored.render_pbr_rows(small, &disabled, &pbr, 0, 2, &mut hdr, &mut gbuf, &mut depth)
        else { panic!("explicit map override") };
    assert_eq!(gbuf[0].albedo, [0.95; 3]);
    let invalid = [MaterialMaps { normal_scale: f64::NAN, ..full_maps[0] }];
    let Err(error) = render_mesh_scene(&scene_parts, &MAT, v, MeshPictureOpts { material_maps: &invalid, ..opts })
        else { panic!("accepted non-finite normal scale") };
    assert_eq!(error, PictureError::Unbounded);

    let wide = View {
        width: 4, height: 4, projection: Projection::Orthographic { height: Length::mm(160.0) }, ..v
    };
    let Ok(rgba) = render_mesh_scene(&scene_parts, &MAT, wide, MeshPictureOpts { supersample: 2, ..opts }) else { panic!("transparent HDR") };
    assert_eq!(&rgba.pixels()[..4], &opts.background);
    assert_eq!(rgba.pixels()[7], 64, "one of four rotated samples hits the quad");
    assert_eq!(rgba.pixels()[5 * 4 + 3], 255);

    // The same quad spans 10 nanometres after scaling. Its face area is
    // below 1e-15 m², yet it still covers the entire camera aperture.
    let tiny = MeshScenePart {
        transform: Transform::Trs(blaze_cad_out::Trs { scale: [1e-7; 3], ..blaze_cad_out::Trs::IDENTITY }),
        ..scene_parts[0]
    };
    let close = View {
        width: 2, height: 2, projection: Projection::Orthographic { height: Length::m(8e-9) }, ..v
    };
    let Ok(detail) = render_mesh_scene(&[tiny], &MAT, close, MeshPictureOpts {
        alloc: heap(), scratch: heap(), mode: RenderMode::Normals, ..
    }) else { panic!("nanoscale quad") };
    assert_eq!(detail.stats.hits, 4);
}

#[test]
fn frame_planes_release_on_every_refusal() {
    use blaze_own::{Erased, testing::every_failure};

    let mut graph = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(sphere) = graph.sphere(SphereOpts { radius: Length::mm(32.0), .. }) else { panic!("sphere") };
    let Ok(tape) = compile(&graph, sphere.id(), CompileOpts { alloc: heap(), .. }) else { panic!("compile") };
    let view = View {
        eye: [Length::mm(180.0), Length::ZERO, Length::ZERO],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(38.0) },
        width: 4,
        height: 4,
        ..
    };
    let Ok(events) = every_failure(&heap(), |allocator| -> Result<(), PictureError> {
        let erased = Erased::new(allocator);
        let alloc = erased.handle();
        let pic = render(&tape, view, PictureOpts { alloc, scratch: alloc, .. })?;
        let diff = diff_pictures(&pic, &pic, 0, 1.0, alloc)?;
        compose_side_by_side(&[&pic, &diff.heatmap], 1, [0; 4], alloc)?;
        Ok(())
    }) else { panic!("a failed plane or scratch allocation must propagate without leaking") };
    assert!(events >= 6);
}

/// Revision diff computes exact zero/non-zero metrics and heatmap, rejects mismatched sizes, and
/// `compose_side_by_side` / `compose_grid` place panels verbatim inside 1 px border frames.
#[test]
fn compare_diff_and_compose_side_by_side_and_grid() {
    let mut g1 = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(s1) = g1.sphere(SphereOpts { radius: Length::mm(32.0), .. }) else { panic!("s1") };
    let Ok(t1) = compile(&g1, s1.id(), CompileOpts { alloc: heap(), .. }) else { panic!("t1") };

    let mut g2 = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(s2) = g2.sphere(SphereOpts { radius: Length::mm(44.0), .. }) else { panic!("s2") };
    let Ok(t2) = compile(&g2, s2.id(), CompileOpts { alloc: heap(), .. }) else { panic!("t2") };

    let v = View {
        eye: [Length::mm(180.0), Length::ZERO, Length::ZERO],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(38.0) },
        width: 24,
        height: 24,
        ..
    };
    let Ok(pic_a) = render(&t1, v, PictureOpts { alloc: heap(), scratch: heap(), .. }) else { panic!("pic_a") };
    let Ok(pic_b) = render(&t2, v, PictureOpts { alloc: heap(), scratch: heap(), .. }) else { panic!("pic_b") };
    let v_small = View { eye: v.eye, target: v.target, projection: v.projection, width: 16, height: 16, .. };
    let Ok(pic_small) = render(&t1, v_small, PictureOpts { alloc: heap(), scratch: heap(), .. }) else { panic!("small") };

    // Identical pictures produce exact zero diff.
    let Ok(same) = diff_pictures(&pic_a, &pic_a, 0, 4.0, heap()) else { panic!("same diff") };
    assert_eq!(same.rms_error, 0.0);
    assert_eq!(same.max_channel_delta, 0);
    assert_eq!(same.changed_pixels, 0);
    assert_eq!(same.total_pixels, 24 * 24);
    assert_eq!(same.changed_fraction, 0.0);
    assert_eq!((same.heatmap.width, same.heatmap.height), (24, 24));

    // Edited radius produces positive RMS, changed pixel count, and warm amber/crimson heatmap pixels.
    let Ok(edited) = diff_pictures(&pic_a, &pic_b, 2, 4.0, heap()) else { panic!("edited diff") };
    assert!(edited.rms_error > 0.01, "expected non-zero RMS error, got {}", edited.rms_error);
    assert!(edited.max_channel_delta > 20, "expected large channel delta, got {}", edited.max_channel_delta);
    assert!(edited.changed_pixels > 20, "expected many changed pixels, got {}", edited.changed_pixels);
    assert!(edited.changed_fraction > 0.03 && edited.changed_fraction < 1.0);
    // Corner (0, 0) is background in both renders -> muted dark slate in heatmap.
    let bg_hm = &edited.heatmap.pixels()[0..4];
    assert!(bg_hm[0] < 60 && bg_hm[1] < 70 && bg_hm[2] < 85 && bg_hm[3] == 255, "unchanged pixel should be dark slate: {bg_hm:?}");
    let hot_pixels = edited
        .heatmap
        .pixels()
        .chunks_exact(4)
        .filter(|px| px[0] > 150 && px[0] > px[2] + 80)
        .count();
    assert_eq!(u64::try_from(hot_pixels), Ok(edited.changed_pixels), "every changed pixel should be highlighted in amber/crimson");

    // Dimension mismatch returns typed error.
    let Err(error) = diff_pictures(&pic_a, &pic_small, 0, 1.0, heap()) else { panic!("accepted mismatched pictures") };
    assert_eq!(error, PictureError::DimensionMismatch { left: (24, 24), right: (16, 16) });

    // Empty panel slice returns typed Empty error.
    let Err(error) = compose_side_by_side(&[], 4, [20, 20, 24, 255], heap()) else { panic!("accepted empty panel list") };
    assert_eq!(error, PictureError::Empty { width: 0, height: 0 });

    // Side-by-side composition places panels verbatim inside 1 px border frames with exact dimensions.
    let gap = 6u32;
    let bg = [240, 242, 244, 255];
    let Ok(sbs) = compose_side_by_side(&[&pic_a, &pic_b], gap, bg, heap()) else { panic!("sbs") };
    let cell_w = 24 + 2 * PANEL_BORDER_PX;
    let cell_h = 24 + 2 * PANEL_BORDER_PX;
    assert_eq!(sbs.width, 2 * cell_w + gap);
    assert_eq!(sbs.height, cell_h);

    let px_at = |pic: &Picture<'_>, x: u32, y: u32| -> [u8; 4] {
        let off = crate::idx((y * pic.width + x) * 4);
        [pic.pixels()[off], pic.pixels()[off + 1], pic.pixels()[off + 2], pic.pixels()[off + 3]]
    };
    for y in 0..24 {
        for x in 0..24 {
            assert_eq!(px_at(&sbs, PANEL_BORDER_PX + x, PANEL_BORDER_PX + y), px_at(&pic_a, x, y));
            assert_eq!(px_at(&sbs, cell_w + gap + PANEL_BORDER_PX + x, PANEL_BORDER_PX + y), px_at(&pic_b, x, y));
        }
    }
    // Gutter pixel equals background.
    assert_eq!(px_at(&sbs, cell_w + 2, cell_h / 2), bg);

    // 2×2 contact sheet grid places all four panels at exact grid coordinates.
    let grid_gap = 4u32;
    let grid_bg = [24, 26, 30, 255];
    let Ok(grid) = compose_grid(&[&pic_a, &pic_b, &edited.heatmap, &pic_a], 2, grid_gap, grid_bg, heap()) else { panic!("grid") };
    assert_eq!(grid.width, 2 * cell_w + grid_gap);
    assert_eq!(grid.height, 2 * cell_h + grid_gap);
    // Panel 2 (`edited.heatmap`) sits at row 1, col 0.
    let p2_x0 = PANEL_BORDER_PX;
    let p2_y0 = cell_h + grid_gap + PANEL_BORDER_PX;
    for y in 0..24 {
        for x in 0..24 {
            assert_eq!(px_at(&grid, p2_x0 + x, p2_y0 + y), px_at(&edited.heatmap, x, y));
        }
    }
    // Centre cross-gutter pixel equals grid background.
    assert_eq!(px_at(&grid, cell_w + 1, cell_h + 1), grid_bg);
}

#[test]
fn pbr_shading_with_cc0_textures_smart_wear_and_ground_is_deterministic() {
    use blaze_cad_mesh::{
        BakeSurfaceOpts, MeshLimits, MeshOpts, ProjectUvOpts, TangentOpts, UvGrainAxis, UvMode, attach_tangents, auto_grid,
        bake_sdf_surface, mesh, project_uvs,
    };
    use blaze_cad_out::Material;
    use blaze_pbr::{ProceduralKind, synthesize_cc0_pack};

    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(s) = g
        .cuboid(BoxOpts { size: [Length::mm(120.0), Length::mm(80.0), Length::mm(60.0)], round: Length::mm(8.0), .. }) else { panic!("failed to build s") };
    let Ok(tape) = compile(&g, s.id(), CompileOpts { alloc: heap(), .. }) else { panic!("failed to build tape") };
    let grid = auto_grid(&tape.aabb(), Length::mm(3.0), None);
    let Ok(meshed) = mesh(
        &tape,
        MeshOpts {
            tolerance: Length::mm(3.0),
            piece: grid.piece,
            feature: grid.feature,
            limits: MeshLimits::SHIPPED,
            alloc: heap(),
            scratch: heap(),
            ..
        },
    ) else { panic!("failed to build meshed") };
    let Ok(uvd) = project_uvs(
        &meshed.mesh.view(),
        ProjectUvOpts { mode: UvMode::BoxMetric { tile_size: Length::mm(80.0), grain: UvGrainAxis::Longest }, alloc: heap(), scratch: heap() },
    ) else { panic!("failed to build uvd") };
    let Ok(tanned) = attach_tangents(&uvd.view(), TangentOpts { alloc: heap(), scratch: heap() }) else { panic!("failed to build tanned") };
    let Ok(baked) = bake_sdf_surface(
        &tanned.view(),
        &tape,
        BakeSurfaceOpts { ao_radius: Length::mm(30.0), curvature_radius: Length::mm(4.0), cavity_radius: Length::mm(6.0), alloc: heap(), scratch: heap(), .. },
    ) else { panic!("failed to build baked") };

    let Ok(pack) = synthesize_cc0_pack(
        ProceduralKind::HullPlating { base_rgb: [0.35, 0.42, 0.50], metallic: 0.75, roughness: 0.35, panels: 2 },
        64,
        heap(),
        heap(),
    ) else { panic!("failed to build pack") };
    let look = [MaterialLook { textures: pack.view(1.0, false), smart: SmartMaterial::PAINTED_METAL }];
    let mat = [Material { name: "hull", base_colour: [1.0, 1.0, 1.0, 1.0], metallic: 1.0, roughness: 1.0, .. }];
    let view = View {
        eye: [Length::mm(180.0), Length::mm(-180.0), Length::mm(130.0)],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(40.0) },
        width: 40,
        height: 40,
        ..
    };

    let render_hull = |pbr| {
        render_mesh(
            baked.view(),
            &mat,
            view,
            MeshPictureOpts { alloc: heap(), scratch: heap(), shading: Shading::Pbr(pbr), material_looks: &look, .. },
        )
    };
    let Ok(p1) = render_hull(PbrOpts::HANGAR) else { panic!("pbr render 1") };
    let Ok(p2) = render_hull(PbrOpts::HANGAR) else { panic!("pbr render 2") };
    assert_eq!(p1.pixels(), p2.pixels(), "PBR render must be byte-for-byte deterministic");

    let Ok(p_clean) = render_hull(PbrOpts { instance_wear: 0.0, ..PbrOpts::HANGAR }) else { panic!("pbr clean") };
    assert_ne!(p1.pixels(), p_clean.pixels(), "SDF smart-material wear must visibly modulate shaded pixels");
}

#[test]
fn prepared_scene_tiled_bands_match_full_frame_bit_for_bit() {
    use blaze_cad_mesh::{MeshOpts, mesh};
    use blaze_cad_out::Material;

    fn plane<T: Copy + 'static>(n: usize, value: T) -> LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>)> {
        let Ok(mut data) = work_vec(n, heap()) else { panic!("reserve frame plane") };
        let filled = with alloc = heap() { data.try_resize(n, value) };
        let Ok(()) = filled else { panic!("fill frame plane") };
        data
    }

    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(cube) = g.cuboid(BoxOpts { size: [Length::mm(70.0); 3], round: Length::mm(8.0), .. }) else { panic!("cube") };
    let Ok(tape) = compile(&g, cube.id(), CompileOpts { alloc: heap(), .. }) else { panic!("compile") };
    let Ok(meshed) = mesh(&tape, MeshOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(1.2), .. }) else { panic!("mesh") };

    const MAT: [Material<'static>; 1] = [Material {
        name: "titanium",
        base_colour: [0.76, 0.78, 0.82, 1.0],
        metallic: 0.90,
        roughness: 0.28,
        ..
    }];
    let parts = [MeshScenePart {
        mesh: meshed.mesh.view(),
        transform: blaze_cad_out::Transform::IDENTITY,
        parent: None,
        tint_override: None,
    }];
    let Ok(scene) = PreparedMeshScene::new(&parts, &MAT, [180, 185, 192], heap()) else { panic!("prepare scene") };
    let scene_ref = scene.as_ref();

    let view = View {
        eye: [Length::mm(170.0), Length::mm(-160.0), Length::mm(120.0)],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(38.0) },
        width: 32,
        height: 24,
        ..
    };
    let params = PbrRenderParams { supersample: 2, .. };
    let pbr = PbrOpts { aperture_radius_mm: 2.5, denoise: true, ao_steps: 4, shadow_samples: 2, ..PbrOpts::STUDIO };
    let n = crate::idx(view.width * view.height);

    let alloc = heap();
    let render_both = |hdr: &mut [[f64; 3]], gbuf: &mut [GBufferPixel], depth: &mut [f64]| -> Result<_, PictureError> {
        let st_full = scene_ref.render_pbr_rows(view, &params, &pbr, 0, view.height, hdr, gbuf, depth)?;
        let full = finish_pbr_frame(hdr, gbuf, depth, view.width, view.height, &pbr, st_full, alloc, alloc)?;
        let full_depth_matches = full.depth() == &*depth;

        hdr.fill([0.0; 3]);
        gbuf.fill(GBufferPixel::SKY);
        depth.fill(f64::INFINITY);
        let mid = view.height / 2;
        let split = crate::idx(mid * view.width);
        let (h0, h1) = hdr.split_at_mut(split);
        let (g0, g1) = gbuf.split_at_mut(split);
        let (d0, d1) = depth.split_at_mut(split);
        let mut sum = scene_ref.render_pbr_rows(view, &params, &pbr, 0, mid, h0, g0, d0)?;
        let second = scene_ref.render_pbr_rows(view, &params, &pbr, mid, view.height, h1, g1, d1)?;
        sum.rays += second.rays;
        sum.hits += second.hits;
        let tiled = finish_pbr_frame(hdr, gbuf, depth, view.width, view.height, &pbr, sum, alloc, alloc)?;
        let tiled_depth_matches = tiled.depth() == &*depth;
        Ok((full, tiled, full_depth_matches, tiled_depth_matches))
    };
    let result = {
        let mut hdr = plane(n, [0.0f64; 3]);
        let mut gbuf = plane(n, GBufferPixel::SKY);
        let mut depth = plane(n, f64::INFINITY);
        render_both(&mut hdr, &mut gbuf, &mut depth)
    };
    let (pic_full, pic_tiled, full_depth_matches, tiled_depth_matches) = match result {
        Ok(frames) => frames,
        Err(error) => panic!("render frame: {error:?}"),
    };
    assert_eq!(pic_full.pixels(), pic_tiled.pixels(), "tiled parallel bands must match full frame bit-for-bit");
    assert!(full_depth_matches);
    assert!(tiled_depth_matches);
}

#[test]
fn quad_preview_deterministic_and_ink_overlay() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let Ok(body) = g
        .cuboid(BoxOpts {
            size: [Length::mm(40.0), Length::mm(30.0), Length::mm(24.0)],
            round: Length::mm(2.0),
            ..
        }) else { panic!("failed to build body") };
    let Ok(hole) = g
        .cylinder(blaze_cad_field::CylinderOpts {
            radius: Length::mm(7.0),
            height: Length::mm(30.0),
            ..
        }) else { panic!("failed to build hole") };
    let Ok(part) = g.difference(body, hole) else { panic!("failed to build part") };
    let Ok(tape) = compile(&g, part.id(), CompileOpts { alloc: heap(), .. }) else { panic!("failed to build tape") };

    let opts = QuadOpts {
        panel_width: 48,
        panel_height: 48,
        gap_px: 6,
        ink_edges: true,
        ..
    };
    let Ok(pic_a) = quad_preview(&tape, opts, heap(), heap()) else { panic!("quad_preview a") };
    let Ok(pic_b) = quad_preview(&tape, opts, heap(), heap()) else { panic!("quad_preview b") };

    let expected_dim = 2 * (48 + 2 * PANEL_BORDER_PX) + 6;
    assert_eq!(pic_a.width, expected_dim);
    assert_eq!(pic_a.height, expected_dim);
    assert_eq!(pic_a.pixels(), pic_b.pixels(), "quad_preview must be byte-for-byte deterministic");

    let Ok(png_a) = pic_a.png(png_opts()) else { panic!("encode png a") };
    let Ok(png_b) = pic_b.png(png_opts()) else { panic!("encode png b") };
    assert_eq!(&*png_a, &*png_b, "quad_preview PNG output must be deterministic");
    assert_eq!(&png_a[..8], b"\x89PNG\r\n\x1a\n");

    // Verify ink overlay visibly adds crisp dark edges compared to `ink_edges: false`.
    let Ok(no_ink) = quad_preview(
        &tape,
        QuadOpts {
            panel_width: 48,
            panel_height: 48,
            gap_px: 6,
            ink_edges: false,
            ..
        },
        heap(),
        heap(),
    ) else { panic!("quad_preview without ink") };
    let Ok(diff) = diff_pictures(&no_ink, &pic_a, 8, 2.0, heap()) else { panic!("diff ink vs no-ink") };
    assert!(diff.changed_pixels > 50, "ink overlay must draw silhouette/crease edges: {} px", diff.changed_pixels);
}
