//! Relational ECS WebGPU graph & spatial scene engine built directly on [`World`].
//!
//! Every remote entity is mirrored as a real [`Entity`] in a client-side [`World`]
//! with [`RemoteSlot`], [`GraphNode`], and [`SpatialBody`] components plus real `ChildOf` and
//! `IsA` relational pairs. [`step_and_pack`] runs deterministic physics (or projects live
//! `Transform`/`Velocity` coordinates) and writes tightly packed `f32` WebGPU instance buffers
//! directly for zero-copy upload from WASM linear memory.

use core::fmt::Write as _;

use blaze_ecs::guarded::{CapStringWriter, Release, f64_to_f32_no_cast, guard};
use blaze_ecs::{EcsError, Entity, World};
use blaze_int::Int as _;
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

/// Client-side ECS component linking a UI entity to its server entity slot.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct RemoteSlot(pub u32);

/// Force-directed relational graph node stored inside [`World`].
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug))]
pub struct GraphNode {
    pub x: f32,
    pub y: f32,
    pub vx: f32,
    pub vy: f32,
    pub radius: f32,
    pub pinned: bool,
    pub is_prefab: bool,
    pub comp_count: u16,
}

/// Largest drawable radius in world units, including the selection highlight.
pub const MAX_NODE_RADIUS: f32 = 1.0e6;

/// Live spatial transform & velocity mirrored from the server's `Transform`/`Velocity` components.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug))]
pub struct SpatialBody {
    pub x: f32,
    pub y: f32,
    pub z: f32,
    pub dx: f32,
    pub dy: f32,
    pub dz: f32,
    pub has_transform: bool,
    pub has_velocity: bool,
    pub active: bool,
}

/// WebGPU viewport visualization mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GraphMode {
    /// Force-directed relational ECS graph (`ChildOf` hierarchy + `IsA` prefab inheritance).
    Relational,
    /// Live world-space `Transform (x, y, z)` + `Velocity (dx, dy, dz)` vectors.
    Spatial,
}

/// Snapshot metadata for one synced node (kept beside `World` for label lookup). Zero stored
/// allocator bytes: `name_start..name_end` indexes into `ExplorerApp::entry_names`.
#[cfg_attr(not(blaze), derive(Clone, Copy))]
pub struct NodeEntry {
    pub entity: Entity,
    pub slot: u32,
    pub name_start: usize,
    pub name_end: usize,
    pub parent_slot: Option<u32>,
    pub prefab_slot: Option<u32>,
}

/// Packed GPU buffers and label JSON emitted by [`step_and_pack`].
#[blaze::linear]
pub struct GraphBuffers {
    /// 8 floats per node: `[x, y, radius, flags, r, g, b, a]`. The CPU slice
    /// is f32-aligned. After upload WGSL reads a vec4 color at byte offset 16.
    pub nodes: CapVec<f32>,
    /// 8 floats per edge: `[x0, y0, x1, y1, r, g, b, a]`.
    pub edges: CapVec<f32>,
    /// Compact JSON array `[[slot, x, y, "Name", flags], ...]` for crisp 2D canvas labels.
    pub labels: CapString,
}

impl GraphBuffers {
    #[inline]
    pub const fn new() -> Self {
        Self { nodes: CapVec::new(), edges: CapVec::new(), labels: CapString::new() }
    }

    /// Free the backing buffers with the active allocator.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<C: Release> DropWith<C> for GraphBuffers {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: C) {
        let Self { nodes, edges, labels, .. } = self;
        cx.buffer(nodes);
        cx.buffer(edges);
        cx.buffer(labels.into_bytes());
    }
}

#[derive(Clone, Copy)]
struct SimNode {
    entity: Entity,
    slot: u32,
    x: f32,
    y: f32,
    vx: f32,
    vy: f32,
    fx: f32,
    fy: f32,
    radius: f32,
    pinned: bool,
    is_prefab: bool,
    px: f32,
    py: f32,
    visible: bool,
    neighbor: bool,
}

/// Deterministic initial position on a golden-angle spiral so fresh graphs open balanced.
pub fn initial_spiral_pos(index: usize) -> (f32, f32) {
    let idx_u32 = index.truncate_to::<u32>();
    let k = f64::from(idx_u32) + 1.0;
    let r = 34.0 * blaze_math::sqrt(k);
    let theta = k * 2.399_963_229_728_653;
    let x = f64_to_f32(r * blaze_math::cos(theta));
    let y = f64_to_f32(r * blaze_math::sin(theta));
    (x, y)
}

#[inline]
pub fn f64_to_f32(v: f64) -> f32 {
    f64_to_f32_no_cast(v).unwrap_or(0.0)
}

// Leave room for vector projection, pair differences, squaring and force accumulation.
pub(super) fn valid_position(v: f32) -> bool {
    v.is_finite() && v.abs() <= 1.0e12
}

fn displayed_position(
    world: &World<'_>,
    entity: Entity,
    mode: GraphMode,
    x: f32,
    y: f32,
) -> Option<(f32, f32)> {
    match mode {
        GraphMode::Relational => (valid_position(x) && valid_position(y)).then_some((x, y)),
        GraphMode::Spatial => {
            let Ok(Some(body)) = world.get::<SpatialBody>(entity) else { return None };
            if !body.has_transform || ![body.x, body.y, body.z].iter().all(|&v| valid_position(v)) {
                return None;
            }
            Some((body.x * 2.4 + body.z * 0.65, -body.y * 2.4 - body.z * 0.45))
        }
    }
}

fn displayed_radius(radius: f32, selected: bool, hovered: bool) -> f32 {
    if !radius.is_finite() || radius <= 0.0 {
        return 0.0;
    }
    let extra = if selected { 2.2 } else if hovered { 1.2 } else { 0.0 };
    (radius + extra).min(MAX_NODE_RADIUS)
}

/// Advance the `World`-backed force-directed layout (or project live `SpatialBody` coordinates)
/// and pack WebGPU instance buffers directly in WASM memory (zero unchecked indexing).
/// On failure all output buffers are empty and allocation errors retain their cause.
pub fn step_and_pack(
    world: &mut World<'_>,
    entries: &[NodeEntry],
    entry_names: &str,
    mode: GraphMode,
    dt_raw: f32,
    selected_slot: Option<u32>,
    hovered_slot: Option<u32>,
    find_hits: &[u32],
    find_cur_slot: Option<u32>,
    light_theme: bool,
    out: &mut GraphBuffers,
) -> Result<(), EcsError> using alloc: Alloc<'_> {
    out.nodes.clear();
    out.edges.clear();
    out.labels.clear();
    let dt = if !dt_raw.is_finite() {
        0.016
    } else if dt_raw > 0.05 {
        0.05
    } else if dt_raw < 0.001 {
        0.016
    } else {
        dt_raw
    };

    let mut sim = guard(CapVec::<SimNode>::new(), alloc);
    let mut index = guard(CapVec::<(Entity, usize)>::new(), alloc);
    for (i, e) in entries.iter().enumerate() {
        let gb = world.get::<GraphNode>(e.entity)?
            .ok_or(EcsError::InvalidSnapshot { reason: "missing graph node" })?;
        if mode == GraphMode::Relational
            && ![gb.x, gb.y, gb.vx, gb.vy].iter().all(|&v| valid_position(v))
        {
            return Err(EcsError::InvalidSnapshot { reason: "invalid graph position or velocity" });
        }
        index.0.try_push((e.entity, i)).map_err(|r| r.why)?;
        sim.0.try_push(SimNode {
            entity: e.entity,
            slot: e.slot,
            x: gb.x,
            y: gb.y,
            vx: gb.vx,
            vy: gb.vy,
            fx: 0.0,
            fy: 0.0,
            radius: displayed_radius(gb.radius, selected_slot == Some(e.slot), hovered_slot == Some(e.slot)),
            pinned: gb.pinned,
            is_prefab: gb.is_prefab,
            px: gb.x,
            py: gb.y,
            visible: true,
            neighbor: false,
        }).map_err(|r| r.why)?;
    }

    // Collect relational edges straight from `World` via real `ChildOf` and `IsA` pairs.
    let mut rel_edges = guard(CapVec::<(usize, usize, bool)>::new(), alloc);
    index.0.as_mut_slice().sort_unstable();
    for (j, target) in entries.iter().enumerate() {
        for (sources, isa) in [
            (world.children_slice(target.entity), false),
            (world.parent_children_slice(target.entity), false),
            (world.isa_dependents_slice(target.entity), true),
        ] {
            for source in sources {
                if let Some((_, i)) = super::lookup_sorted(index.0.as_slice(), *source, |p| p.0) {
                    if i != j {
                        rel_edges.0.try_push((i, j, isa)).map_err(|r| r.why)?;
                    }
                }
            }
        }
    }
    // Reserve full records before publishing any element. Each spatial node adds at
    // most one velocity edge in addition to the relational edges.
    let node_words = entries.len().checked_mul(8).ok_or(AllocFailure::CapacityOverflow {
        what: "graph node records", len: 0, additional: entries.len(),
    })?;
    let velocity_edges = if mode == GraphMode::Spatial { entries.len() } else { 0 };
    let edge_words = rel_edges.0.len().checked_add(velocity_edges)
        .and_then(|n| n.checked_mul(8)).ok_or(AllocFailure::CapacityOverflow {
            what: "graph edge records", len: rel_edges.0.len(), additional: velocity_edges,
        })?;
    out.nodes.try_reserve(node_words)?;
    out.edges.try_reserve(edge_words)?;

    let stride = core::num::NonZeroUsize::new(sim.0.len().div_ceil(256));
    if let (GraphMode::Relational, Some(stride)) = (mode, stride) {
        // Exact for small graphs. Sample evenly spaced pairs for large graphs,
        // staggering the offset per row and weighting each sampled interaction.
        let repel = 22_000.0f32 * f32::from(stride.get().min(65535).truncate_to::<u16>());
        let len = sim.0.len();
        for (i, end) in (1..=len).enumerate() {
            let (left, right) = sim.0.as_mut_slice().split_at_mut(end);
            let Some(ni) = left.last_mut() else { continue };
            ni.fx -= ni.x * 0.35;
            ni.fy -= ni.y * 0.35;
            for nj in right.iter_mut().skip((i / stride) % stride).step_by(stride.get()) {
                let mut dx = nj.x - ni.x;
                let mut dy = nj.y - ni.y;
                let d2 = dx * dx + dy * dy + 24.0;
                let dist = blaze_math::sqrtf(d2);
                if dist > 0.001 {
                    dx /= dist;
                    dy /= dist;
                }
                let f = repel / d2;
                ni.fx -= dx * f;
                ni.fy -= dy * f;
                nj.fx += dx * f;
                nj.fy += dy * f;
            }
        }

        // Hooke springs along relational ECS edges (`ChildOf` tighter, `IsA` looser)
        for &(a, b, is_isa) in rel_edges.0.as_slice() {
            let (Some(na), Some(nb)) =
                (sim.0.as_slice().get(a).copied(), sim.0.as_slice().get(b).copied())
            else {
                continue;
            };
            let dx = nb.x - na.x;
            let dy = nb.y - na.y;
            let dist = blaze_math::sqrtf(dx * dx + dy * dy + 0.01);
            let rest = if is_isa { 140.0f32 } else { 88.0f32 };
            let k = if is_isa { 1.4f32 } else { 3.2f32 };
            let force = (dist - rest) * k;
            let ux = dx / dist;
            let uy = dy / dist;
            if let Some(sa) = sim.0.as_mut_slice().get_mut(a) {
                sa.fx += ux * force;
                sa.fy += uy * force;
            }
            if let Some(sb) = sim.0.as_mut_slice().get_mut(b) {
                sb.fx -= ux * force;
                sb.fy -= uy * force;
            }
        }

        // Semi-implicit Euler integration with smooth damping
        let damp = 0.84f32;
        for s in sim.0.as_mut_slice() {
            if s.pinned {
                s.vx = 0.0;
                s.vy = 0.0;
            } else {
                s.vx = (s.vx + s.fx * dt) * damp;
                s.vy = (s.vy + s.fy * dt) * damp;
                let speed = blaze_math::sqrtf(s.vx * s.vx + s.vy * s.vy);
                if speed > 420.0 {
                    let scale = 420.0 / speed;
                    s.vx *= scale;
                    s.vy *= scale;
                }
                s.x += s.vx * dt;
                s.y += s.vy * dt;
            }
        }
    }

    // Compute displayed (px, py) positions based on mode
    for s in sim.0.as_mut_slice() {
        if let Some((x, y)) = displayed_position(world, s.entity, mode, s.x, s.y) {
            s.px = x;
            s.py = y;
            s.visible = s.radius > 0.0;
        } else {
            s.visible = false;
        }
    }

    // Highlight hovered node & relational neighbors
    let hover_idx = hovered_slot.and_then(|hs| sim.0.as_slice().iter().position(|s| s.visible && s.slot == hs));
    if let Some(hi) = hover_idx {
        if let Some(sh) = sim.0.as_mut_slice().get_mut(hi) {
            sh.neighbor = true;
        }
        for &(a, b, _) in rel_edges.0.as_slice() {
            if a == hi {
                if let Some(sb) = sim.0.as_mut_slice().get_mut(b) {
                    sb.neighbor = true;
                }
            } else if b == hi {
                if let Some(sa) = sim.0.as_mut_slice().get_mut(a) {
                    sa.neighbor = true;
                }
            }
        }
    }

    // Do not expose partial records or incomplete label JSON on a late failure.
    let mut pending = LinearGuard::new(out, |frame: &mut GraphBuffers| {
        frame.nodes.clear();
        frame.edges.clear();
        frame.labels.clear();
    });
    let out = &mut **pending;
    // Pack WebGPU edge instances
    if mode == GraphMode::Relational {
        for &(a, b, is_isa) in rel_edges.0.as_slice() {
            let (Some(na), Some(nb)) = (sim.0.as_slice().get(a), sim.0.as_slice().get(b)) else {
                continue;
            };
            if !na.visible || !nb.visible {
                continue;
            }
            let lit = hover_idx.is_none() || hover_idx == Some(a) || hover_idx == Some(b);
            let sel_touch = selected_slot == Some(na.slot) || selected_slot == Some(nb.slot);
            let (r, g, bl, al) = if is_isa {
                if lit || sel_touch {
                    (0.878f32, 0.275f32, 0.102f32, 0.52f32)
                } else {
                    (0.878f32, 0.275f32, 0.102f32, 0.10f32)
                }
            } else if light_theme {
                if sel_touch {
                    (0.15, 0.15, 0.16, 0.45)
                } else if lit {
                    (0.20, 0.20, 0.22, 0.22)
                } else {
                    (0.20, 0.20, 0.22, 0.06)
                }
            } else if sel_touch {
                (0.92, 0.91, 0.89, 0.42)
            } else if lit {
                (0.75, 0.74, 0.72, 0.20)
            } else {
                (0.75, 0.74, 0.72, 0.05)
            };
            out.edges.try_extend_from_slice(&[na.px, na.py, nb.px, nb.py, r, g, bl, al])?;
        }
    } else {
        for &(a, b, is_isa) in rel_edges.0.as_slice() {
            let (Some(na), Some(nb)) = (sim.0.as_slice().get(a), sim.0.as_slice().get(b)) else {
                continue;
            };
            if !is_isa && na.visible && nb.visible {
                let (r, g, bl, al) = if light_theme {
                    (0.20, 0.20, 0.22, 0.16)
                } else {
                    (0.80, 0.79, 0.77, 0.14)
                };
                out.edges.try_extend_from_slice(&[na.px, na.py, nb.px, nb.py, r, g, bl, al])?;
            }
        }
        for s in sim.0.as_slice() {
            if !s.visible {
                continue;
            }
            if let Some(sb) = world.get::<SpatialBody>(s.entity)? {
                if sb.has_velocity && [sb.dx, sb.dy, sb.dz].iter().all(|&v| valid_position(v))
                    && (sb.dx * sb.dx + sb.dy * sb.dy + sb.dz * sb.dz) > 0.001 {
                    let vx_end = s.px + (sb.dx * 2.4 + sb.dz * 0.65) * 1.4;
                    let vy_end = s.py + (-sb.dy * 2.4 - sb.dz * 0.45) * 1.4;
                    let edge = [s.px, s.py, vx_end, vy_end, 0.878, 0.275, 0.102, 0.78];
                    out.edges.try_extend_from_slice(&edge)?;
                }
            }
        }
    }

    // Pack WebGPU node instances + JSON labels
    let mut sorted_hits = guard(CapVec::<u32>::new(), alloc);
    let hits = if find_hits.iter().zip(find_hits.iter().skip(1)).all(|(a, b)| a <= b) {
        find_hits
    } else {
        sorted_hits.0.try_extend_from_slice(find_hits)?;
        sorted_hits.0.as_mut_slice().sort_unstable();
        sorted_hits.0.as_slice()
    };
    let mut lw = CapStringWriter::new(&mut out.labels, alloc);
    // The writer retains the first allocation failure until finish().
    let mut labels_ok = lw.write_str("[").is_ok();
    let mut first_label = true;
    for (s, entry) in sim.0.as_slice().iter().zip(entries.iter()) {
        if !labels_ok {
            break;
        }
        if !s.visible {
            continue;
        }
        let is_sel = selected_slot == Some(s.slot);
        let is_hov = hovered_slot == Some(s.slot);
        let is_find_cur = find_cur_slot == Some(s.slot);
        let is_find_hit = hits.binary_search(&s.slot).is_ok();
        let dimmed = hover_idx.is_some() && !s.neighbor && !is_sel;

        let (r, g, b, a) = if is_sel || is_find_cur {
            (0.878f32, 0.275f32, 0.102f32, 1.0f32)
        } else if is_find_hit {
            (0.95f32, 0.46f32, 0.24f32, 0.95f32)
        } else if s.is_prefab {
            (0.878f32, 0.275f32, 0.102f32, if dimmed { 0.22 } else { 0.72 })
        } else if light_theme {
            if is_hov {
                (0.09, 0.09, 0.10, 1.0)
            } else {
                (0.24, 0.24, 0.26, if dimmed { 0.20 } else { 0.88 })
            }
        } else if is_hov {
            (0.94, 0.93, 0.91, 1.0)
        } else {
            (0.76, 0.75, 0.73, if dimmed { 0.18 } else { 0.88 })
        };

        let flags: f32 = if is_sel {
            1.0
        } else if is_hov {
            2.0
        } else if is_find_hit {
            3.0
        } else if s.is_prefab {
            4.0
        } else {
            0.0
        };

        let node = [s.px, s.py, s.radius, flags, r, g, b, a];
        out.nodes.try_extend_from_slice(&node)?;

        let label_flags: u8 = if is_sel {
            1
        } else if is_hov {
            2
        } else if dimmed {
            4
        } else {
            0
        };
        let separator = if first_label { "" } else { "," };
        first_label = false;
        let label = entry_names.get(entry.name_start..entry.name_end)
            .ok_or(EcsError::InvalidSnapshot { reason: "invalid graph label range" })?;
        labels_ok = write!(lw, "{separator}[{},{:.2},{:.2},\"", s.slot, s.px, s.py).is_ok()
            && write_json_escaped(&mut lw, label).is_ok()
            && write!(lw, "\",{}]", label_flags).is_ok();
    }
    let complete = labels_ok && lw.write_str("]").is_ok();
    lw.finish()?;
    if !complete {
        return Err(EcsError::InvalidSnapshot { reason: "graph label formatting failed" });
    }
    // Commit motion only after all fallible writes have succeeded.
    if mode == GraphMode::Relational {
        for s in sim.0.as_slice() {
            let gb = world.get_mut::<GraphNode>(s.entity)?
                .ok_or(EcsError::InvalidSnapshot { reason: "missing graph node" })?;
            gb.x = s.x;
            gb.y = s.y;
            gb.vx = s.vx;
            gb.vy = s.vy;
        }
    }
    let _frame = LinearGuard::dismiss(pending);
    Ok(())
}

/// Hit-test graph nodes in world coordinates, returning the matching server entity slot.
pub fn pick_node(
    world: &World<'_>,
    entries: &[NodeEntry],
    mode: GraphMode,
    wx: f32,
    wy: f32,
    pad: f32,
) -> Option<u32> {
    pick_highlighted(world, entries, mode, wx, wy, pad, None, None)
}

pub(super) fn pick_highlighted(
    world: &World<'_>,
    entries: &[NodeEntry],
    mode: GraphMode,
    wx: f32,
    wy: f32,
    pad: f32,
    selected: Option<u32>,
    hovered: Option<u32>,
) -> Option<u32> {
    if !wx.is_finite() || !wy.is_finite() || !pad.is_finite() || pad < 0.0 {
        return None;
    }
    let mut best: Option<(u32, f32)> = None;
    for e in entries {
        let Ok(Some(node)) = world.get::<GraphNode>(e.entity) else { continue };
        let Some((nx, ny)) = displayed_position(world, e.entity, mode, node.x, node.y) else { continue };
        let nr = displayed_radius(node.radius, selected == Some(e.slot), hovered == Some(e.slot));
        let dx = wx - nx;
        let dy = wy - ny;
        let d = blaze_math::sqrtf(dx * dx + dy * dy);
        // A later instance is drawn over an earlier one at the same position.
        if nr > 0.0 && d <= nr + pad && best.map_or(true, |(_, bd)| d <= bd) {
            best = Some((e.slot, d));
        }
    }
    best.map(|(s, _)| s)
}

/// Compute `[center_x, center_y, span_w, span_h]` bounding box of active nodes for auto-fit.
pub fn fit_bounds(
    world: &World<'_>,
    entries: &[NodeEntry],
    mode: GraphMode,
) -> (f32, f32, f32, f32) {
    let mut min_x = f32::MAX;
    let mut max_x = f32::MIN;
    let mut min_y = f32::MAX;
    let mut max_y = f32::MIN;
    let mut any = false;
    for e in entries {
        let Ok(Some(node)) = world.get::<GraphNode>(e.entity) else { continue };
        if displayed_radius(node.radius, false, false) == 0.0 {
            continue;
        }
        let Some((x, y)) = displayed_position(world, e.entity, mode, node.x, node.y) else { continue };
        any = true;
        if x < min_x {
            min_x = x;
        }
        if x > max_x {
            max_x = x;
        }
        if y < min_y {
            min_y = y;
        }
        if y > max_y {
            max_y = y;
        }
    }
    if !any {
        return (0.0, 0.0, 320.0, 240.0);
    }
    let cx = (min_x + max_x) * 0.5;
    let cy = (min_y + max_y) * 0.5;
    let w = (max_x - min_x).max(120.0) + 120.0;
    let h = (max_y - min_y).max(120.0) + 120.0;
    (cx, cy, w, h)
}

fn write_json_escaped<W: core::fmt::Write>(out: &mut W, s: &str) -> core::fmt::Result {
    for ch in s.chars() {
        match ch {
            '"' => out.write_str("\\\""),
            '\\' => out.write_str("\\\\"),
            '\n' => out.write_str("\\n"),
            '\r' => out.write_str("\\r"),
            '\t' => out.write_str("\\t"),
            c if c >= ' ' => out.write_char(c),
            c => write!(out, r"\u{:04x}", u32::from(c)),
        }?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        GraphBuffers, GraphMode, GraphNode, MAX_NODE_RADIUS, NodeEntry, SpatialBody,
        displayed_radius, fit_bounds, pick_highlighted, pick_node, step_and_pack,
    };
    use blaze_ecs::{EcsError, World};
    use blaze_own::testing::heap;

    #[test]
    fn highlighted_radii_stay_inside_the_shader_range() {
        assert_eq!(displayed_radius(MAX_NODE_RADIUS, true, false), MAX_NODE_RADIUS);
        assert_eq!(displayed_radius(f32::NAN, true, false), 0.0);
        assert_eq!(displayed_radius(-1.0, false, true), 0.0);
    }

    #[test]
    fn spatial_instances_fit_and_pick_use_the_same_world_units() -> Result<(), EcsError> {
        let a = heap().alloc();
        with alloc = a {
            let mut world = World::new()?;
            let _node = world.register_copy::<GraphNode>()?;
            let _body = world.register_copy::<SpatialBody>()?;
            let entity = world.spawn()?;
            world.set_copy(entity, GraphNode {
                x: 0.0, y: 0.0, vx: 0.0, vy: 0.0, radius: 6.0,
                pinned: false, is_prefab: false, comp_count: 2,
            })?;
            world.set_copy(entity, SpatialBody {
                x: 5.0, y: 10.0, z: 20.0, dx: 5.0, dy: 0.0, dz: 0.0,
                has_transform: true, has_velocity: true, active: true,
            })?;
            let entries = [NodeEntry {
                entity, slot: 42, name_start: 0, name_end: 1,
                parent_slot: None, prefab_slot: None,
            }];
            let mut gpu = GraphBuffers::new();
            let mode = GraphMode::Spatial;
            assert_eq!(step_and_pack(
                &mut world, &entries, "A", mode, 0.016, Some(42), None,
                &[], None, false, &mut gpu,
            ), Ok(()));
            assert_eq!(gpu.nodes.len(), 8);
            assert!(gpu.nodes.as_slice().starts_with(&[25.0, -33.0, 8.2, 1.0]));
            assert_eq!(gpu.edges.len(), 8);
            assert!(gpu.edges.as_slice().starts_with(&[25.0, -33.0, 41.8, -33.0]));
            assert_eq!(fit_bounds(&world, &entries, mode), (25.0, -33.0, 240.0, 240.0));
            assert_eq!(pick_node(&world, &entries, mode, 33.0, -33.0, 0.0), None);
            assert_eq!(
                pick_highlighted(&world, &entries, mode, 33.0, -33.0, 0.0, Some(42), None),
                Some(42),
            );
            assert_eq!(pick_node(&world, &entries, mode, 25.0, -33.0, f32::INFINITY), None);
            for hits in [[1, 42, 42], [42, 1, 1]] {
                assert_eq!(step_and_pack(
                    &mut world, &entries, "A", mode, 0.016, None, None,
                    &hits, None, false, &mut gpu,
                ), Ok(()));
                assert_eq!(gpu.nodes.as_slice().get(3), Some(&3.0));
            }
            // A truncated label pool fails after writing the velocity edge and node.
            assert!(matches!(step_and_pack(
                &mut world, &entries, "", mode, 0.016, None, None,
                &[], None, false, &mut gpu,
            ), Err(EcsError::InvalidSnapshot { .. })));
            assert!(gpu.nodes.is_empty() && gpu.edges.is_empty() && gpu.labels.as_str().is_empty());
            gpu.free();
            world.free();
        }
        Ok(())
    }
}
