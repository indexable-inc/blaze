//! Mechanical and multi-loop CAD primitives built over [`Graph`]:
//!
//! - [`Graph::involute_gear`]: ISO 53 involute spur gear with analytical involute flanks,
//!   optional root fillet, and optional center bore (`Solid<Inside>`, exact inside, 1-Lipschitz).
//! - [`Graph::helical_thread`]: ISO metric 60° or trapezoidal helical screw thread built as an
//!   exact extruded cross-section twisted by `2π / pitch` with analytical Lipschitz scaling and
//!   optional 45° lead-in chamfers (`Solid<Bound>`, 1-Lipschitz).
//! - [`Graph::extrude_profile_with_holes`]: multi-loop 2D [`ProfileWithHoles`] (outer closed loop
//!   plus zero or more inner hole loops) extruded cleanly along `z` (`Solid<Inside>`).

#![blaze::sans_io]

use core::f64::consts::PI;

use blaze_own::planted::Planted;
use blaze_own::{Alloc, cap::Vec};
use blaze_units::{Angle, Length};

use crate::error::{CadError, NodeKind, Value, positive};
use crate::graph::{
    ConeOpts, CylinderOpts, ExtrudeOpts, Graph, ProfileOpts, Solid, TwistOpts,
};
use crate::level::{Bound, Exact, Inside};
use crate::placement::Placement;
use crate::plant::CadPlant;
use crate::profile::{Point2, Profile};

/// Standard 20° ISO pressure angle (`20 * 3_600_000_000` micro-arcseconds).
const DEFAULT_PRESSURE_ANGLE: Angle = Angle::microarcsec(72_000_000_000);

/// Minimum pressure angle (5°).
const MIN_PRESSURE_UAS: i64 = 5 * 3_600_000_000;

/// Maximum pressure angle (45°).
const MAX_PRESSURE_UAS: i64 = 45 * 3_600_000_000;

/// Options for [`Graph::involute_gear`] (rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct GearOpts<'n> {
    /// Number of teeth (`>= 4`).
    pub teeth: u32,
    /// Metric module `m = pitch_diameter / teeth` (`> 0`).
    pub module: Length,
    /// Face width (extrusion height along `z`, `> 0`).
    pub height: Length,
    /// Pressure angle (default `20°`, accepted `(5°, 45°)`).
    pub pressure_angle: Angle = DEFAULT_PRESSURE_ANGLE,
    /// Optional center bore radius (`0 < bore < root_radius`).
    pub bore: Option<Length> = None,
    /// Optional root fillet radius at the base of each tooth valley (clamped to fit the root).
    pub root_fillet: Length = Length::ZERO,
    /// Involute curve samples per tooth flank (`>= 2`, default `8`).
    pub samples_per_flank: u32 = 8,
    /// Author's name for the node (never hashed).
    pub name: Option<&'n str> = None,
}

/// Thread cross-section form for [`Graph::helical_thread`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ThreadProfile {
    /// ISO metric 60° triangular thread (flat crest `P/8`, flat root `P/4`, symmetric 60° flanks).
    IsoMetric60,
    /// Symmetric trapezoidal (ACME / ISO Tr) thread (flat crest `0.366 P`, flat root `0.366 P`).
    Trapezoidal,
}

/// Options for [`Graph::helical_thread`] (rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct ThreadOpts<'n> {
    /// Minor (root) radius (`> 0`).
    pub minor_r: Length,
    /// Major (crest) radius (`> minor_r`).
    pub major_r: Length,
    /// Axial pitch per revolution (`> 0`).
    pub pitch: Length,
    /// Number of turns (`> 0.0`, finite; total length = `turns * pitch`).
    pub turns: f64,
    /// Optional 45° lead-in chamfer length at both ends (`>= 0`, `< turns * pitch / 2`).
    pub lead_chamfer: Length = Length::ZERO,
    /// Cross-section profile (`IsoMetric60` by default, or `Trapezoidal`).
    pub profile: ThreadProfile = ThreadProfile::IsoMetric60,
    /// Number of starts (`>= 1`, default `1` single-start).
    pub starts: u32 = 1,
    /// Angular samples per revolution for the cross-section polygon (`>= 16`, default `64`).
    pub angular_samples: u32 = 64,
    /// Author's name for the node (never hashed).
    pub name: Option<&'n str> = None,
}

/// A multi-loop 2D profile: one closed outer boundary and zero or more inner hole loops.
///
/// Feeds [`Graph::extrude_profile_with_holes`]. All holes are cut cleanly through the extruded
/// outer body with no coplanar cap artifacts.
#[derive(Clone, Copy, PartialEq)]
pub struct ProfileWithHoles<'s> {
    pub outer: Profile<'s>,
    pub holes: &'s [Profile<'s>],
}

// A u32 tooth count plus an i8 correction takes at most 34 bits after doubling.
// Multiplication by an i64 module and the rounding bias fit comfortably in i128.
fn gear_radius(teeth: u32, module: Length, quarter_adjustment: i8) -> Length {
    let quarters = (2 * i128::from(teeth) + i128::from(quarter_adjustment)) * i128::from(module.as_nm());
    let nm = if quarters < 0 { quarters - 2 } else { quarters + 2 } / 4;
    Length::nm(i64::try_from(nm).unwrap_or(if nm < 0 { i64::MIN } else { i64::MAX }))
}

/// Pitch radius `m * z / 2` of an ISO spur gear.
/// Rounds to nearest nanometre, ties away from zero, saturating at the length limits.
pub fn gear_pitch_radius(teeth: u32, module: Length) -> Length {
    gear_radius(teeth, module, 0)
}

/// Addendum (tip / outer) radius `r_p + m` of an ISO spur gear.
/// Rounds to nearest nanometre, ties away from zero, saturating at the length limits.
pub fn gear_outer_radius(teeth: u32, module: Length) -> Length {
    gear_radius(teeth, module, 4)
}

/// Dedendum (root) radius `r_p - 1.25 * m` of an ISO spur gear.
/// Rounds to nearest nanometre, ties away from zero, saturating at the length limits.
pub fn gear_root_radius(teeth: u32, module: Length) -> Length {
    gear_radius(teeth, module, -5)
}

fn push_polar(pts: &mut Vec<Point2>, r_m: f64, theta: f64, kind: NodeKind, name: Option<&str>) -> Result<(), CadError> using alloc: Alloc<'_> {
    let (s, c) = blaze_math::sin_cos(theta);
    let (x, y) = (r_m * c, r_m * s);
    if !crate::placement::fits_grid(x * 1e9) || !crate::placement::fits_grid(y * 1e9) {
        return Err(CadError::argument(kind, name, "radius", Value::Ratio(r_m), "profile points within the nanometre grid"));
    }
    pts.try_push([Length::m(x), Length::m(y)]).map_err(|err| err.why)?;
    Ok(())
}

/// Evaluate thread radius `R(u)` for normalized phase `u in [0, 1)` along one thread pitch.
fn thread_radius_at(u_raw: f64, minor_m: f64, major_m: f64, profile: ThreadProfile) -> f64 {
    let mut u = u_raw - blaze_math::floor(u_raw);
    if u < 0.0 {
        u += 1.0;
    }
    let (crest_end, flank_down_end, root_end) = match profile {
        ThreadProfile::IsoMetric60 => (0.125, 0.4375, 0.6875),
        ThreadProfile::Trapezoidal => (0.366, 0.500, 0.866),
    };
    if u <= crest_end {
        major_m
    } else if u <= flank_down_end {
        let t = (u - crest_end) / (flank_down_end - crest_end);
        major_m + (minor_m - major_m) * t
    } else if u <= root_end {
        minor_m
    } else {
        let t = (u - root_end) / (1.0 - root_end);
        minor_m + (major_m - minor_m) * t
    }
}

impl<'a, P: Planted<CadPlant>> Graph<'a, P> {
    /// Builds an involute spur gear centred at the origin along `z` (`[-height/2, +height/2]`),
    /// with exact analytical involute flanks, optional root fillet, and optional center bore.
    ///
    /// Returns [`Solid<Inside>`] (exact inside, 1-Lipschitz everywhere, directly compatible with
    /// `min_wall` and weakens cleanly to `Solid<Bound>`).
    pub fn involute_gear(&mut self, o: GearOpts<'_>) -> Result<Solid<Inside>, CadError> {
        let kind = NodeKind::Gear;
        let bad = |arg, value, accepted| CadError::argument(kind, o.name, arg, value, accepted);
        if o.teeth < 4 || o.teeth > 512 {
            return Err(bad("teeth", Value::Count(u64::from(o.teeth)), "4 to 512"));
        }
        positive(kind, o.name, "module", o.module)?;
        positive(kind, o.name, "height", o.height)?;
        let pa_uas = o.pressure_angle.as_microarcsec();
        if pa_uas <= MIN_PRESSURE_UAS || pa_uas >= MAX_PRESSURE_UAS {
            return Err(bad(
                "pressure_angle",
                Value::Angle(o.pressure_angle),
                "strictly between 5 and 45 degrees",
            ));
        }
        if o.samples_per_flank < 2 || o.samples_per_flank > 64 {
            return Err(bad(
                "samples_per_flank",
                Value::Count(u64::from(o.samples_per_flank)),
                "2 to 64",
            ));
        }
        if o.root_fillet.as_nm() < 0 {
            return Err(bad("root_fillet", Value::Length(o.root_fillet), "zero or more"));
        }

        let m_val = o.module.as_m();
        let z_f = f64::from(o.teeth);
        let r_pitch = 0.5 * m_val * z_f;
        let r_outer = r_pitch + m_val;
        let r_root = r_pitch - 1.25 * m_val;
        if !(r_root > 0.0) {
            return Err(bad("teeth", Value::Count(u64::from(o.teeth)), "enough teeth for a positive root radius"));
        }
        if let Some(bore_r) = o.bore {
            if bore_r.as_nm() <= 0 || bore_r.as_m() >= r_root {
                return Err(bad(
                    "bore",
                    Value::Length(bore_r),
                    "strictly above zero and below root radius",
                ));
            }
        }

        let alpha = o.pressure_angle.as_radians();
        let r_base = r_pitch * blaze_math::cos(alpha);
        let inv_alpha = blaze_math::tan(alpha) - alpha;
        let half_pitch_angle = PI / (2.0 * z_f);
        let half_base_angle = half_pitch_angle + inv_alpha;
        let tooth_pitch_angle = (2.0 * PI) / z_f;

        let t_end = blaze_math::sqrt(((r_outer / r_base) * (r_outer / r_base) - 1.0).max(0.0));
        let t_start = if r_root > r_base {
            blaze_math::sqrt(((r_root / r_base) * (r_root / r_base) - 1.0).max(0.0))
        } else {
            0.0
        };

        // Clamp root fillet radially and angularly so adjacent teeth never collide.
        let max_fillet = (r_base.max(r_root) - r_root).max(0.2 * m_val).min(0.35 * m_val);
        let fillet_r = o.root_fillet.as_m().min(max_fillet);

        // One valley plus both flanks and their transitions, at most 135 points per tooth.
        let transition = if fillet_r > 0.0 { 2u64 } else if r_root < r_base { 1 } else { 0 };
        let per_tooth = 2 * (u64::from(o.samples_per_flank) + 1 + transition) + 1;
        let est_total = per_tooth * u64::from(o.teeth);
        if est_total > u64::from(self.limits().most_profile_points) {
            return Err(bad(
                "teeth",
                Value::Count(est_total),
                "gear polygon points within Limits::most_profile_points",
            ));
        }

        let Ok(cap) = usize::try_from(est_total) else {
            return Err(bad("teeth", Value::Count(est_total), "addressable gear polygon"));
        };
        let mut pts = with alloc = self.alloc() { crate::work_vec::<Point2>(cap)? };
        let samples = o.samples_per_flank;
        let samples_f = f64::from(samples);

        // Build closed CCW involute polygon tooth by tooth.
        for k in 0..o.teeth {
            let center_ang = f64::from(k) * tooth_pitch_angle;

            // Root transition before right flank (when root circle is below base circle, or with fillet).
            let psi_start = t_start - blaze_math::atan(t_start);
            let right_start_ang = center_ang - half_base_angle + psi_start;
            let left_start_ang = center_ang + half_base_angle - psi_start;

            // Root valley midpoint leading into tooth `k`.
            let valley_prev = center_ang - 0.5 * tooth_pitch_angle;
            with alloc = self.alloc() { push_polar(&mut pts, r_root, valley_prev, kind, o.name)? };

            if fillet_r > 0.0 {
                let ang_span = (right_start_ang - valley_prev).max(0.0);
                let fillet_ang = (fillet_r / r_root).min(0.45 * ang_span);
                let a_mid = right_start_ang - fillet_ang * 0.5;
                let r_mid = r_root + fillet_r * 0.293;
                with alloc = self.alloc() { push_polar(&mut pts, r_root, right_start_ang - fillet_ang, kind, o.name)? };
                with alloc = self.alloc() { push_polar(&mut pts, r_mid, a_mid, kind, o.name)? };
            } else if r_root < r_base {
                with alloc = self.alloc() { push_polar(&mut pts, r_root, right_start_ang, kind, o.name)? };
            }

            // Right flank: root/base -> tip (increasing `t`).
            for s in 0..=samples {
                let u = f64::from(s) / samples_f;
                let t = t_start + (t_end - t_start) * u;
                let r = r_base * blaze_math::sqrt(1.0 + t * t);
                let psi = t - blaze_math::atan(t);
                let ang = center_ang - half_base_angle + psi;
                with alloc = self.alloc() { push_polar(&mut pts, r, ang, kind, o.name)? };
            }

            // Left flank: tip -> root/base (decreasing `t`).
            for s in 0..=samples {
                let u = f64::from(samples - s) / samples_f;
                let t = t_start + (t_end - t_start) * u;
                let r = r_base * blaze_math::sqrt(1.0 + t * t);
                let psi = t - blaze_math::atan(t);
                let ang = center_ang + half_base_angle - psi;
                with alloc = self.alloc() { push_polar(&mut pts, r, ang, kind, o.name)? };
            }

            if fillet_r > 0.0 {
                let valley_next = center_ang + 0.5 * tooth_pitch_angle;
                let ang_span = (valley_next - left_start_ang).max(0.0);
                let fillet_ang = (fillet_r / r_root).min(0.45 * ang_span);
                let a_mid = left_start_ang + fillet_ang * 0.5;
                let r_mid = r_root + fillet_r * 0.293;
                with alloc = self.alloc() { push_polar(&mut pts, r_mid, a_mid, kind, o.name)? };
                with alloc = self.alloc() { push_polar(&mut pts, r_root, left_start_ang + fillet_ang, kind, o.name)? };
            } else if r_root < r_base {
                with alloc = self.alloc() { push_polar(&mut pts, r_root, left_start_ang, kind, o.name)? };
            }
        }

        let prof = self.profile(ProfileOpts {
            profile: Profile::Polygon { points: &pts },
            name: o.name,
        })?;
        let body = self.extrude(
            prof,
            ExtrudeOpts {
                height: o.height,
                name: if o.bore.is_none() { o.name } else { None },
            },
        )?;

        if let Some(bore_r) = o.bore {
            let bore_h = Length::nm(o.height.as_nm().checked_add(o.height.as_nm().max(2_000_000))
                .ok_or_else(|| bad("height", Value::Length(o.height), "room for an extended bore cutter"))?);
            let hole = self.cylinder(CylinderOpts {
                radius: bore_r,
                height: bore_h,
                name: None,
            })?;
            let with_bore = self.difference(body, hole)?;
            Ok(with_bore)
        } else {
            Ok(body.weaken::<Inside>())
        }
    }

    /// Builds a helical screw thread centred along `z` (`[-turns*pitch/2, +turns*pitch/2]`).
    ///
    /// Constructs the exact 2D helical polar cross-section polygon for `o.profile` (`IsoMetric60`
    /// or `Trapezoidal`) and `o.starts`, extrudes it along `z`, twists it by `2π / pitch` per
    /// metre (guaranteed 1-Lipschitz via `Graph::twist`), and optionally intersects with a 45°
    /// lead-in chamfered envelope at both ends.
    pub fn helical_thread(&mut self, o: ThreadOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let kind = NodeKind::Thread;
        let bad = |arg, value, accepted| CadError::argument(kind, o.name, arg, value, accepted);
        positive(kind, o.name, "minor_r", o.minor_r)?;
        if o.major_r.as_nm() <= o.minor_r.as_nm() {
            return Err(bad("major_r", Value::Length(o.major_r), "strictly greater than minor_r"));
        }
        positive(kind, o.name, "pitch", o.pitch)?;
        if !(o.turns > 0.0 && o.turns.is_finite() && o.turns <= 10_000.0) {
            return Err(bad("turns", Value::Ratio(o.turns), "a finite count in (0, 10000]"));
        }
        if o.starts == 0 || o.starts > 16 {
            return Err(bad("starts", Value::Count(u64::from(o.starts)), "1 to 16"));
        }
        if o.angular_samples < 16 || o.angular_samples > 2048 {
            return Err(bad(
                "angular_samples",
                Value::Count(u64::from(o.angular_samples)),
                "16 to 2048",
            ));
        }

        let total_h_m = o.turns * o.pitch.as_m();
        if !crate::placement::fits_grid(total_h_m * 1e9) {
            return Err(bad("turns", Value::Ratio(o.turns), "a thread length within the nanometre grid"));
        }
        let total_h = Length::m(total_h_m);
        if total_h.as_nm() <= 0 {
            return Err(bad("turns", Value::Ratio(o.turns), "turns * pitch at least 1 nm"));
        }
        let chamfer_nm = o.lead_chamfer.as_nm();
        if chamfer_nm < 0 || chamfer_nm > (total_h.as_nm() - 1) / 2 {
            return Err(bad(
                "lead_chamfer",
                Value::Length(o.lead_chamfer),
                "from zero to strictly less than half the thread length",
            ));
        }

        let minor_m = o.minor_r.as_m();
        let major_m = o.major_r.as_m();
        let n = o.angular_samples;
        let n_f = f64::from(n);
        let starts_f = f64::from(o.starts);
        let Ok(cap) = usize::try_from(n) else {
            return Err(bad("angular_samples", Value::Count(u64::from(n)), "addressable sample count"));
        };
        let lead_m = o.pitch.as_m() * starts_f;
        let rate = (2.0 * PI) / lead_m;
        if rate >= Angle::<blaze_units::Plain>::microarcsec(i64::MAX).as_radians() {
            return Err(bad("pitch", Value::Length(o.pitch), "a lead representable as microarcseconds per metre"));
        }
        if !crate::placement::fits_grid(major_m * 1e9) {
            return Err(bad("major_r", Value::Length(o.major_r), "a sampled radius within the nanometre grid"));
        }
        let mut pts = with alloc = self.alloc() { crate::work_vec::<Point2>(cap)? };

        for k in 0..n {
            let frac = f64::from(k) / n_f;
            let theta = 2.0 * PI * frac;
            // Right-hand thread: at fixed theta, increasing z by `pitch` rotates local angle by
            // `-2π` in `Node::Twist`, so sampling at `frac * starts` makes the crest advance by
            // `+pitch` per turn along `+z`.
            let r = thread_radius_at(frac * starts_f, minor_m, major_m, o.profile);
            with alloc = self.alloc() { push_polar(&mut pts, r, theta, kind, o.name)? };
        }

        let prof = self.profile(ProfileOpts {
            profile: Profile::Polygon { points: &pts },
            name: None,
        })?;
        let extruded = self.extrude(prof, ExtrudeOpts { height: total_h, name: None })?;

        // Twist rate: one full revolution (`2π`) per `o.pitch * o.starts` (the lead).
        let per_metre = Angle::radians(rate);
        let twisted = self.twist(
            extruded,
            TwistOpts {
                per_metre,
                name: if chamfer_nm == 0 { o.name } else { None },
            },
        )?;

        if chamfer_nm == 0 {
            return Ok(twisted);
        }

        // Build a 45° double-ended chamfered cylinder envelope and intersect with the twisted thread.
        let ch = o.lead_chamfer;
        let tip_r_m = (major_m - ch.as_m()).max(minor_m * 0.5);
        let tip_r = Length::m(tip_r_m);
        let mid_h = Length::nm(total_h.as_nm() - 2 * chamfer_nm);
        let half_total_m = 0.5 * total_h_m;
        let ch_half_m = 0.5 * ch.as_m();

        let mid = self.cylinder(CylinderOpts { radius: o.major_r, height: mid_h, name: None })?;
        let top_cone_raw = self.cone(ConeOpts {
            bottom: o.major_r,
            top: tip_r,
            height: ch,
            name: None,
        })?;
        let top_cone = self.place(
            top_cone_raw,
            Placement::shift(Length::ZERO, Length::ZERO, Length::m(half_total_m - ch_half_m)),
        )?;
        let bot_cone_raw = self.cone(ConeOpts {
            bottom: tip_r,
            top: o.major_r,
            height: ch,
            name: None,
        })?;
        let bot_cone = self.place(
            bot_cone_raw,
            Placement::shift(Length::ZERO, Length::ZERO, Length::m(-(half_total_m - ch_half_m))),
        )?;

        let env = self.union_all(&[bot_cone, mid, top_cone])?;
        let chamfered = self.intersect(twisted, env)?;
        Ok(chamfered)
    }

    /// Extrudes a multi-loop 2D [`ProfileWithHoles`] (outer closed boundary minus all inner hole
    /// loops) centred along `z` (`[-height/2, +height/2]`).
    ///
    /// Returns [`Solid<Inside>`] (exact inside, 1-Lipschitz everywhere).
    pub fn extrude_profile_with_holes(
        &mut self,
        p: ProfileWithHoles<'_>,
        o: ExtrudeOpts<'_>,
    ) -> Result<Solid<Inside>, CadError> {
        let kind = NodeKind::ProfileWithHoles;
        positive(kind, o.name, "height", o.height)?;
        let Ok(hole_count) = u64::try_from(p.holes.len()) else {
            return Err(CadError::argument(kind, o.name, "holes", Value::Count(u64::MAX), "addressable hole count"));
        };
        if hole_count > u64::from(self.limits().most_copies) {
            return Err(CadError::argument(kind, o.name, "holes", Value::Count(hole_count), "at most Limits::most_copies hole loops"));
        }

        let outer_prof = self.profile(ProfileOpts { profile: p.outer, name: o.name })?;
        let outer_solid = self.extrude(
            outer_prof,
            ExtrudeOpts {
                height: o.height,
                name: if p.holes.is_empty() { o.name } else { None },
            },
        )?;

        if p.holes.is_empty() {
            return Ok(outer_solid.weaken::<Inside>());
        }

        // Extrude every hole cutter strictly past both caps to avoid coplanar z-fighting.
        let cut_h = Length::nm(o.height.as_nm().checked_add(o.height.as_nm().max(2_000_000))
            .ok_or_else(|| CadError::argument(kind, o.name, "height", Value::Length(o.height), "room for extended hole cutters"))?);
        let mut hole_solids = with alloc = self.alloc() { crate::work_vec::<Solid<Exact>>(p.holes.len())? };
        for hole_profile in p.holes {
            let hp = self.profile(ProfileOpts { profile: *hole_profile, name: None })?;
            let hs = self.extrude(hp, ExtrudeOpts { height: cut_h, name: None })?;
            with alloc = self.alloc() { hole_solids.try_push(hs).map_err(|err| err.why)? };
        }
        let holes_union = self.union_all(&hole_solids)?;
        self.difference(outer_solid, holes_union)
    }
}
