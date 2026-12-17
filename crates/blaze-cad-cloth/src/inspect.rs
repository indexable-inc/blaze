//! Interactive ray-click panel inspector for named CAD garment pieces (`inspect_garment_ray`).
//!
//! Clicking any triangle on a draped or posed garment returns every intersected layer sorted
//! deterministically front-to-back, identifying:
//! - The `visible` surface panel, its material (`fabric_name`), and its CAD pattern piece name
//! - The triangle directly `underneath` along the viewing ray and their exact `separation`
//! - `layer_inversion` when an inner garment layer (e.g. undershirt or rim lining) pokes in front
//!   of an outer shell
//! - `source_pattern_piece` jumping directly from a clicked pocket, flap, rim lining, or hardware
//!   piece back to its parent CAD [`PanelSpec`](crate::pattern::PanelSpec) piece!

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::{Vec2, Vec3};
use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec};
use blaze_units::Length;

use crate::detail::{GarmentMesh, PanelKind};
use crate::fabric::Fabric;
use crate::push;

/// One ray-triangle intersection hit on a named garment panel.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PanelHit {
    pub tri: u32,
    pub panel_id: u16,
    pub panel_name: &'static str,
    pub kind: PanelKind,
    pub host_panel: Option<&'static str>,
    pub fabric_idx: u16,
    pub fabric_name: &'static str,
    pub layer: u8,
    /// Distance along the normalized ray from `origin` to `position` in metres.
    pub depth_m: f64,
    pub position: Vec3,
    pub normal: Vec3,
    /// Interpolated grain-aligned physical rest coordinate `(weft_m, warp_m)` in metres.
    pub rest_pos_m: Vec2,
    pub barycentric: [f64; 3],
}

/// Complete ray-click inspection report identifying visible material, triangle underneath,
/// separation distance, layer inversion, and jump-to CAD pattern piece name.
#[blaze::linear]
pub struct PanelClickReport {
    pub hits: Vec<PanelHit>,
    pub visible: Option<PanelHit>,
    pub underneath: Option<PanelHit>,
    pub separation: Option<Length>,
    /// `true` when `underneath.layer > visible.layer` (an inner layer or lining poked in front of
    /// an outer garment shell!).
    pub layer_inversion: bool,
    /// Parent CAD pattern piece name (`visible.host_panel.unwrap_or(visible.panel_name)`).
    pub source_pattern_piece: Option<&'static str>,
}

impl DropWith<Alloc<'_>> for PanelClickReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.hits.drop_with(alloc);
    }
}

/// Cast a ray `(origin, dir)` through `garment` (using `posed_positions` when provided, else bind
/// `garment.get().positions`), returning all positive-`t` intersections sorted deterministically
/// front-to-back with visible/underneath layer separation and source CAD pattern piece lookup.
/// Invalid topology, inconsistent metadata or an invalid direction produce no hits.
/// An empty fabric catalog leaves fabric names unknown.
pub fn inspect_garment_ray<'a>(
    garment: &GarmentMesh<'_>,
    posed_positions: Option<&[Vec3]>,
    fabrics: &[Fabric],
    origin: Vec3,
    dir: Vec3,
    alloc: Alloc<'a>,
) -> Result<PanelClickReport, AllocFailure> {
    let geometry = garment.get();
    let positions = posed_positions.unwrap_or(&geometry.positions);
    let n = geometry.triangles.len();
    // A partial table or pose must never alias another panel or fabric.
    let valid = garment.valid_topology() && garment.valid_panel_assignments()
        && positions.len() == geometry.positions.len()
        && (geometry.rest_pos_m.is_empty() || geometry.rest_pos_m.len() == positions.len())
        && geometry.tri_layer.len() == n && geometry.tri_fabric.len() == n
        && (fabrics.is_empty() || geometry.tri_fabric.iter().all(|&f| usize::from(f) < fabrics.len()));
    let empty = || PanelClickReport {
        hits: Vec::new(),
        visible: None,
        underneath: None,
        separation: None,
        layer_inversion: false,
        source_pattern_piece: None,
    };
    let Some(d_hat) = dir.normalized().filter(|_| valid) else { return Ok(empty()) };

    let mut hits = crate::Scratch::new(alloc);
    let has_rest = geometry.rest_pos_m.len() == positions.len();

    // Exact double-sided Möller-Trumbore ray-triangle intersection across all garment triangles.
    const EPS_DET: f64 = 1e-12;
    const EPS_BARY: f64 = 1e-9;
    const EPS_T: f64 = 1e-9;

    for (ti, &[ia, ib, ic]) in geometry.triangles.iter().enumerate() {
        let [a, b, c] = [ia, ib, ic].map(idx);
        let (Some(&v0), Some(&v1), Some(&v2)) = (positions.get(a), positions.get(b), positions.get(c)) else {
            return Ok(empty());
        };
        let e1 = v1 - v0;
        let e2 = v2 - v0;
        let pvec = d_hat.cross(e2);
        let det = e1.dot(pvec);
        if !det.is_finite() || det.abs() <= EPS_DET {
            continue;
        }
        let inv_det = 1.0 / det;
        let tvec = origin - v0;
        let u = tvec.dot(pvec) * inv_det;
        if !u.is_finite() || u < -EPS_BARY || u > 1.0 + EPS_BARY {
            continue;
        }
        let qvec = tvec.cross(e1);
        let v = d_hat.dot(qvec) * inv_det;
        if !v.is_finite() || v < -EPS_BARY || u + v > 1.0 + EPS_BARY {
            continue;
        }
        let t = e2.dot(qvec) * inv_det;
        if !t.is_finite() || t <= EPS_T {
            continue;
        }

        let w1 = u.clamp(0.0, 1.0);
        let w2 = v.clamp(0.0, 1.0);
        let w0 = (1.0 - w1 - w2).clamp(0.0, 1.0);
        let wsum = w0 + w1 + w2;
        let bary = [w0 / wsum, w1 / wsum, w2 / wsum];

        let position = origin + d_hat * t;
        let Some(normal) = e1.cross(e2).normalized() else { continue };
        let rest_pos_m = if has_rest {
            let rest = &geometry.rest_pos_m;
            let (Some(&r0), Some(&r1), Some(&r2)) = (rest.get(a), rest.get(b), rest.get(c)) else {
                return Ok(empty());
            };
            let [ba, bb, bc] = bary;
            r0 * ba + r1 * bb + r2 * bc
        } else {
            Vec2::new(0.0, 0.0)
        };

        if !position.x.is_finite() || !position.y.is_finite() || !position.z.is_finite()
            || !rest_pos_m.x.is_finite() || !rest_pos_m.y.is_finite()
        {
            continue;
        }
        let (Some(&panel_id), Some(&fabric_idx), Some(&layer)) =
            (geometry.tri_panel.get(ti), geometry.tri_fabric.get(ti), geometry.tri_layer.get(ti))
        else {
            return Ok(empty());
        };
        let Some(panel) = geometry.panels.get(usize::from(panel_id)) else { return Ok(empty()) };
        let (panel_name, kind, host_panel) = (panel.name, panel.kind, panel.host_panel);
        let fabric_name = fabrics.get(usize::from(fabric_idx)).map_or("unknown", |f| f.name);
        let Ok(tri) = u32::try_from(ti) else { return Ok(empty()) };

        push(
            &mut hits,
            PanelHit {
                tri,
                panel_id,
                panel_name,
                kind,
                host_panel,
                fabric_idx,
                fabric_name,
                layer,
                depth_m: t,
                position,
                normal,
                rest_pos_m,
                barycentric: bary,
            },
        )?;
    }

    // Sort deterministically front-to-back by (depth_m, tri), then collapse shared-edge/vertex
    // double hits on the same panel sheet (within 1 µm) while preserving distinct panels even at
    // zero separation and genuine self-folds > 1 µm apart.
    hits.as_mut_slice().sort_unstable_by(|x, y| x.depth_m.total_cmp(&y.depth_m).then_with(|| x.tri.cmp(&y.tri)));
    const SAME_SHEET_EPS_M: f64 = 1e-6;
    let mut previous = None;
    hits.0.0.retain_mut(|hit| {
        let duplicate = previous.is_some_and(|(id, depth): (u16, f64)| {
            id == hit.panel_id && (hit.depth_m - depth).abs() <= SAME_SHEET_EPS_M
        });
        if !duplicate {
            previous = Some((hit.panel_id, hit.depth_m));
        }
        !duplicate
    });

    let visible = hits.as_slice().first().copied();
    let underneath = hits.as_slice().get(1).copied();
    // Length stores signed integer nanometres. A separation outside this grid has no value.
    let layers = visible.zip(underneath);
    let separation = layers.and_then(|(vis, under)| {
        let gap = under.depth_m - vis.depth_m;
        (gap * 1e9 < 9.223_372_036_854_775e18).then(|| Length::m(gap))
    });
    let layer_inversion = layers.is_some_and(|(vis, under)| under.layer > vis.layer);
    let source_pattern_piece = visible.map(|vis| vis.host_panel.unwrap_or(vis.panel_name));

    Ok(PanelClickReport {
        hits: hits.into_vec(),
        visible,
        underneath,
        separation,
        layer_inversion,
        source_pattern_piece,
    })
}
