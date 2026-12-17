//! Direct Flecs v4.2 prefab script writer (`.flecs`) for CAD assemblies (`Scene`).
//!
//! Emits a deterministic Flecs v4.2 script that drops directly into any Flecs v4.2 world:
//! - Uses `@tree ChildOf` on the root prefab so instantiated child parts keep their canonical
//!   names (`ship_1.hull`, `ship_1.door.socket_hinge`).
//! - Splits immutable shared geometry/collider/material specs (`(OnInstantiate, Inherit)`) from
//!   per-instance overrides (`(OnInstantiate, Copy)` on `cad.Transform`, `cad.MaterialWear`,
//!   `cad.Joint`), following the Flecs v4.2 component-wise design rules.
//! - Maps every `Part` hierarchy, transform (turned to the chosen `Up` convention), mesh/LOD
//!   indices matching `glb()`, `MaterialRole` bindings with optional `cc0_pack` URIs, physics
//!   `Mass`, `Joint`, `Collider`, and named `Socket` child entities.
//!
//! Output is 100% deterministic (rule 25): formatted through `blaze-text` with zero `Global`
//! allocations and no `core::fmt`.

#![blaze::sans_io]

use blaze_int::{Int, idx};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, LinearGuard, cap};
use blaze_text::{Put, Writes};

use crate::plant::FlecsPlant;
use crate::scene::{Children, Collider, Matrix, Scene, Transform, Up, turn, turn_extent, turn_rotation, turn_tensor};
use crate::sink::Bytes;

/// Options for [`flecs_prefab`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct FlecsOpts<'a, 's, 'n> {
    /// Flecs module scope enclosing the prefab (e.g. `"assets"` -> `module assets`).
    /// Pass `None` to emit in the root scope.
    pub module: Option<&'n str> = None,
    /// Name of the emitted Flecs prefab entity (e.g. `"Cabin"`, `"FrigateHull"`).
    pub prefab_name: &'n str,
    /// URI or relative path to the paired `.glb` asset (e.g. `"assets/cabin.glb"`).
    pub asset_uri: &'n str,
    /// Output frame for a CAD Z-up scene (`Up::Y` matches glTF, `Up::Z` keeps CAD Z-up).
    pub up: Up = Up::Y,
    /// When `true`, emits the canonical `cad` component schema block before the prefab so the
    /// `.flecs` file is completely standalone and self-describing.
    pub include_schema: bool = true,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// Errors returned by [`flecs_prefab`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FlecsError {
    EmptyPrefabName,
    IndexOverflow,
    MissingColliderMesh { part: usize },
    NonFinite,
    ParentOrder { part: u32, parent: u32 },
    Alloc(AllocFailure),
}

impl From<AllocFailure> for FlecsError {
    fn from(e: AllocFailure) -> Self {
        Self::Alloc(e)
    }
}

/// Emit `scene` as a deterministic Flecs v4.2 `.flecs` prefab script.
pub fn flecs_prefab<'a>(scene: &Scene<'_>, opts: FlecsOpts<'a, '_, '_>) -> Result<cap::Vec<u8>, FlecsError> {
    flecs_prefab_planted(scene, opts, NoPlant)
}

/// [`flecs_prefab`] with a planted bug hook for oracle controls.
pub fn flecs_prefab_planted<'a>(
    scene: &Scene<'_>,
    opts: FlecsOpts<'a, '_, '_>,
    plant: impl Planted<FlecsPlant>,
) -> Result<cap::Vec<u8>, FlecsError> {
    write_prefab(scene, opts, plant, |_| (0, 0))
}

/// Emit a prefab for a paired GLB whose auxiliary meshes were discarded after export.
/// For each part, return the counts of additional (LOD, hull) meshes in GLB order.
/// These count toward mesh indices and hull ranges. Only retained LODs have switch distances.
pub fn flecs_prefab_with_aux_meshes<'a>(
    scene: &Scene<'_>,
    opts: FlecsOpts<'a, '_, '_>,
    auxiliary: impl Fn(usize) -> (u32, u32),
) -> Result<cap::Vec<u8>, FlecsError> {
    write_prefab(scene, opts, NoPlant, auxiliary)
}

fn write_prefab<'a>(
    scene: &Scene<'_>,
    opts: FlecsOpts<'a, '_, '_>,
    plant: impl Planted<FlecsPlant>,
    auxiliary: impl Fn(usize) -> (u32, u32),
) -> Result<cap::Vec<u8>, FlecsError> {
    if opts.prefab_name.is_empty() {
        return Err(FlecsError::EmptyPrefabName);
    }

    let n = scene.parts.len();
    let part_count: u32 = crate::checked_int(n, FlecsError::IndexOverflow)?;
    for (i, part) in (0..part_count).zip(scene.parts) {
        if let Some(p) = part.parent {
            if p >= i {
                return Err(FlecsError::ParentOrder { part: i, parent: p });
            }
        }
    }

    // Precompute deterministic mesh indices matching `glb.rs` (for each part: main mesh, then
    // LODs, then collider hulls).
    let mut main_mesh_idx = crate::work_vec::<Option<u32>>(n, opts.scratch)?;
    let mut lod_first_idx = crate::work_vec::<u32>(n, opts.scratch)?;
    let mut hull_ranges = crate::work_vec::<(u32, u32)>(n, opts.scratch)?;
    let mut next_mesh = 0u32;
    for (i, part) in scene.parts.iter().enumerate() {
        let (extra_lods, extra_hulls) = auxiliary(i);
        let m = if part.mesh.is_some() {
            let id = next_mesh;
            next_mesh = next_mesh.checked_add(1).ok_or(FlecsError::IndexOverflow)?;
            Some(id)
        } else {
            None
        };
        with alloc = opts.scratch { main_mesh_idx.try_push(m).map_err(|r| r.why)? };
        with alloc = opts.scratch { lod_first_idx.try_push(next_mesh).map_err(|r| r.why)? };
        let lods = crate::checked_int(part.lods.len(), FlecsError::IndexOverflow)?;
        next_mesh = next_mesh.checked_add(lods).and_then(|m| m.checked_add(extra_lods)).ok_or(FlecsError::IndexOverflow)?;
        let retained: u32 = match part.collider {
            Some(Collider::Hulls(hulls)) => crate::checked_int(hulls.len(), FlecsError::IndexOverflow)?,
            Some(Collider::Box { .. } | Collider::Sphere { .. } | Collider::Mesh) | None => 0,
        };
        let count = retained.checked_add(extra_hulls).ok_or(FlecsError::IndexOverflow)?;
        with alloc = opts.scratch { hull_ranges.try_push((next_mesh, count)).map_err(|r| r.why)? };
        next_mesh = next_mesh.checked_add(count).ok_or(FlecsError::IndexOverflow)?;
    }

    let children = Children::new(scene.parts, opts.scratch, FlecsError::IndexOverflow)?;
    let mut bytes = crate::work_vec(0, opts.alloc)?;
    let mut out = Bytes::new(&mut bytes, opts.alloc);
    let meshes = MeshIndices { main: &main_mesh_idx, lod: &lod_first_idx, hull: &hull_ranges };
    {
        let mut w = Writer { out: &mut out, finite: true };
        w.line("// Generated by blaze-cad-out (Flecs v4.2 prefab)");
        if opts.include_schema {
            write_schema(&mut w);
        }
        if let Some(module) = opts.module {
            w.s("module ");
            w.ident(module);
            w.line("");
            w.line("");
        }

        // Emit material palette entities so parts can bind via typed relationships.
        if !scene.materials.is_empty() {
            w.s("materials_");
            w.ident(opts.prefab_name);
            w.line(" {");
            for (mi, mat) in scene.materials.iter().enumerate() {
                w.indent(1);
                w.ident(mat.name);
                w.line(" {");
                w.indent(2);
                w.s("cad.MaterialBinding: { role: ");
                w.quoted(mat.name);
                w.s(", slot: ");
                let slot: u32 = crate::checked_int(mi, FlecsError::IndexOverflow)?;
                w.u(u64::from(slot));
                w.s(", cc0_pack: ");
                w.quoted(mat.cc0_pack.unwrap_or(""));
                let [red, green, blue, alpha] = mat.base_colour;
                w.s(", base_r: ");
                w.f(red);
                w.s(", base_g: ");
                w.f(green);
                w.s(", base_b: ");
                w.f(blue);
                w.s(", base_a: ");
                w.f(alpha);
                w.s(", metallic: ");
                w.f(mat.metallic);
                w.s(", roughness: ");
                w.f(mat.roughness);
                w.line(" }");
                w.indent(1);
                w.line("}");
            }
            w.line("}");
            w.line("");
        }

        // Emit the root prefab. On Flecs 4.2, `@tree ChildOf` preserves named instance child paths!
        if !plant.has(FlecsPlant::OmitTreeChildOf) {
            w.line("@tree ChildOf");
        }
        w.s("prefab ");
        w.ident(opts.prefab_name);
        w.line(" {");
        w.indent(1);
        w.s("cad.AssetSource: { uri: ");
        w.quoted(opts.asset_uri);
        w.s(", up: ");
        w.quoted(match opts.up {
            Up::Y => "Y",
            Up::Z => "Z",
        });
        w.line(" }");
        w.indent(1);
        w.line("cad.MaterialWear: { wear: 0.0, grime: 0.0, wetness: 0.0, dust: 0.0 }");

        // Emit root parts and recursively (iteratively via explicit stack — rule 18) their subtrees.
        let mut stack = crate::work_vec::<(usize, usize, bool)>(0, opts.scratch)?;
        for (i, part) in scene.parts.iter().enumerate().rev() {
            if part.parent.is_none() {
                with alloc = opts.scratch { stack.try_push((i, 1, false)).map_err(|r| r.why)? };
            }
        }
        // Earlier-parent order gives a forest with exactly one open and one close per part.
        for _ in 0..n.checked_mul(2).ok_or(FlecsError::IndexOverflow)? {
            let (part_idx, depth, closing) = stack.pop().ok_or(FlecsError::IndexOverflow)?;
            if closing {
                w.indent(depth);
                w.line("}");
                continue;
            }
            let part = scene.parts.get(part_idx).ok_or(FlecsError::IndexOverflow)?;
            w.indent(depth);
            w.ident(part.name);
            w.line(" {");

            write_part_components(&mut w, scene, part_idx, depth + 1, &opts, &meshes, &plant)?;

            // Push closing brace before children so children emit inside this scope.
            with alloc = opts.scratch { stack.try_push((part_idx, depth, true)).map_err(|r| r.why)? };
            for &kid in children.get(part_idx).ok_or(FlecsError::IndexOverflow)?.iter().rev() {
                with alloc = opts.scratch { stack.try_push((idx(kid), depth + 1, false)).map_err(|r| r.why)? };
            }
        }
        if !stack.is_empty() {
            return Err(FlecsError::IndexOverflow);
        }

        w.line("}");
        if !w.finite {
            return Err(FlecsError::NonFinite);
        }
    }
    out.finish()?;
    Ok(LinearGuard::dismiss(bytes))
}

struct MeshIndices<'a> {
    main: &'a [Option<u32>],
    lod: &'a [u32],
    hull: &'a [(u32, u32)],
}

fn write_part_components<P: Planted<FlecsPlant>>(
    w: &mut Writer<'_, '_, '_>,
    scene: &Scene<'_>,
    index: usize,
    depth: usize,
    opts: &FlecsOpts<'_, '_, '_>,
    meshes: &MeshIndices<'_>,
    plant: &P,
) -> Result<(), FlecsError> {
    let part = scene.parts.get(index).ok_or(FlecsError::IndexOverflow)?;
    // The shared turn functions take the source frame for a Y-up destination.
    // Flecs takes the destination frame for a Z-up CAD source instead.
    let up = match opts.up {
        Up::Y => Up::Z,
        Up::Z => Up::Y,
    };
    let main_mesh = *meshes.main.get(index).ok_or(FlecsError::IndexOverflow)?;
    w.transform(part.transform, up, depth);

    // MeshRef & Material relationship
    if let (Some(mesh), Some(mi)) = (part.mesh, main_mesh) {
        w.indent(depth);
        w.s("cad.MeshRef: { node: ");
        w.quoted(part.name);
        w.s(", mesh_index: ");
        w.u(u64::from(mi));
        w.line(" }");

        // Link primary role to material entity via relationship `(cad.UsesMaterial, ...)`.
        if let Some(mat) = mesh.roles().first().and_then(|role| scene.materials.get(idx(role.0))) {
            w.indent(depth);
            w.s("(cad.UsesMaterial, materials_");
            w.ident(opts.prefab_name);
            w.s(".");
            w.ident(mat.name);
            w.line(")");
        }
    }

    // Mass
    if let Some(mass) = part.mass {
        let [cx, cy, cz] = turn(mass.centre, up);
        w.indent(depth);
        w.s("cad.Mass: { kg: ");
        w.f(mass.mass);
        w.s(", cx: ");
        w.f(cx);
        w.s(", cy: ");
        w.f(cy);
        w.s(", cz: ");
        w.f(cz);
        w.line(" }");
    }

    // Joint
    if let Some(joint) = part.joint {
        let [ax, ay, az] = turn(joint.axis, up);
        let (has_limits, lo, hi) = match joint.limits {
            Some([l, h]) => (true, l, h),
            None => (false, 0.0, 0.0),
        };
        w.indent(depth);
        w.s("cad.Joint: { name: ");
        w.quoted(joint.name);
        w.s(", kind: ");
        w.quoted(joint.kind.name());
        w.s(", ax: ");
        w.f(ax);
        w.s(", ay: ");
        w.f(ay);
        w.s(", az: ");
        w.f(az);
        w.s(", lower: ");
        w.f(lo);
        w.s(", upper: ");
        w.f(hi);
        w.s(", has_limits: ");
        w.s(if has_limits { "true" } else { "false" });
        w.line(" }");
    }

    // Collider
    let (first_hull, hull_count) = *meshes.hull.get(index).ok_or(FlecsError::IndexOverflow)?;
    if let Some(collider) = part.collider {
        w.indent(depth);
        match collider {
            Collider::Box { centre, half } => {
                let [cx, cy, cz] = turn(centre, up);
                let [hx, hy, hz] = turn_extent(half, up);
                w.s("cad.ColliderBox: { cx: ");
                w.f(cx);
                w.s(", cy: ");
                w.f(cy);
                w.s(", cz: ");
                w.f(cz);
                w.s(", hx: ");
                w.f(hx);
                w.s(", hy: ");
                w.f(hy);
                w.s(", hz: ");
                w.f(hz);
                w.line(" }");
            }
            Collider::Sphere { centre, radius } => {
                let [cx, cy, cz] = turn(centre, up);
                w.s("cad.ColliderSphere: { cx: ");
                w.f(cx);
                w.s(", cy: ");
                w.f(cy);
                w.s(", cz: ");
                w.f(cz);
                w.s(", radius: ");
                w.f(radius);
                w.line(" }");
            }
            Collider::Hulls(_) => w.hulls(first_hull, hull_count),
            Collider::Mesh => {
                w.s("cad.ColliderMesh: { mesh_index: ");
                w.u(u64::from(main_mesh.ok_or(FlecsError::MissingColliderMesh { part: index })?));
                w.line(" }");
            }
        }
    }
    if hull_count > 0 && !matches!(part.collider, Some(Collider::Hulls(_))) {
        w.indent(depth);
        w.hulls(first_hull, hull_count);
    }

    // LODs as child entities
    for (k, lod) in part.lods.iter().enumerate() {
        w.indent(depth);
        w.s("lod_");
        w.u(k.widen_to::<u64>() + 1);
        w.s(" { cad.LodLevel: { level: ");
        w.u(k.widen_to::<u64>() + 1);
        w.s(", mesh_index: ");
        w.u(u64::from(*meshes.lod.get(index).ok_or(FlecsError::IndexOverflow)?) + k.widen_to::<u64>());
        w.s(", error_m: ");
        w.f(lod.error.as_m());
        w.s(", switch_distance_m: ");
        w.f(lod.switch_distance.as_m());
        w.line(" } }");
    }

    // Named attachment sockets as child entities
    if !plant.has(FlecsPlant::SkipSockets) {
        for sock in part.sockets {
            w.indent(depth);
            w.s("socket_");
            w.ident(sock.name);
            w.line(" {");
            w.indent(depth + 1);
            w.s("cad.Socket: { name: ");
            w.quoted(sock.name);
            w.line(" }");
            w.transform(sock.transform, up, depth + 1);
            w.indent(depth);
            w.line("}");
        }
    }
    Ok(())
}

fn write_schema(w: &mut Writer<'_, '_, '_>) {
    w.line("cad {");
    w.line("  struct AssetSource { uri: string, up: string }");
    w.line("  AssetSource { (OnInstantiate, Inherit) }");
    w.line("  struct Transform { tx: f64, ty: f64, tz: f64, rx: f64, ry: f64, rz: f64, rw: f64, sx: f64, sy: f64, sz: f64 }");
    w.line("  Transform { (OnInstantiate, Copy) }");
    w.line("  struct MatrixTransform { m: f64[16] }");
    w.line("  MatrixTransform { (OnInstantiate, Copy) }");
    w.line("  struct MeshRef { node: string, mesh_index: u32 }");
    w.line("  MeshRef { (OnInstantiate, Inherit) }");
    w.line("  UsesMaterial { (PairIsTag), (Exclusive) }");
    w.line("  struct MaterialBinding { role: string, slot: u32, cc0_pack: string, base_r: f64, base_g: f64, base_b: f64, base_a: f64, metallic: f64, roughness: f64 }");
    w.line("  MaterialBinding { (OnInstantiate, Inherit) }");
    w.line("  struct MaterialWear { wear: f64, grime: f64, wetness: f64, dust: f64 }");
    w.line("  MaterialWear { (OnInstantiate, Copy) }");
    w.line("  struct Mass { kg: f64, cx: f64, cy: f64, cz: f64 }");
    w.line("  Mass { (OnInstantiate, Inherit) }");
    w.line("  struct Joint { name: string, kind: string, ax: f64, ay: f64, az: f64, lower: f64, upper: f64, has_limits: bool }");
    w.line("  Joint { (OnInstantiate, Copy) }");
    w.line("  struct ColliderBox { cx: f64, cy: f64, cz: f64, hx: f64, hy: f64, hz: f64 }");
    w.line("  ColliderBox { (OnInstantiate, Inherit) }");
    w.line("  struct ColliderSphere { cx: f64, cy: f64, cz: f64, radius: f64 }");
    w.line("  ColliderSphere { (OnInstantiate, Inherit) }");
    w.line("  struct ColliderHulls { first_mesh: u32, count: u32 }");
    w.line("  ColliderHulls { (OnInstantiate, Inherit) }");
    w.line("  struct ColliderMesh { mesh_index: u32 }");
    w.line("  ColliderMesh { (OnInstantiate, Inherit) }");
    w.line("  struct LodLevel { level: u32, mesh_index: u32, error_m: f64, switch_distance_m: f64 }");
    w.line("  LodLevel { (OnInstantiate, Inherit) }");
    w.line("  struct Socket { name: string }");
    w.line("  Socket { (OnInstantiate, Inherit) }");
    w.line("}");
    w.line("");
}

struct Writer<'b, 'o, 'a> {
    out: &'b mut Bytes<'o, 'a>,
    finite: bool,
}

impl Writer<'_, '_, '_> {
    fn hulls(&mut self, first: u32, count: u32) {
        self.s("cad.ColliderHulls: { first_mesh: ");
        self.u(u64::from(first));
        self.s(", count: ");
        self.u(u64::from(count));
        self.line(" }");
    }

    fn transform(&mut self, transform: Transform, up: Up, depth: usize) {
        match transform {
            Transform::Trs(t) => {
                let [tx, ty, tz] = turn(t.translation, up);
                let [rotx, roty, rotz, rotw] = turn_rotation(t.rotation, up);
                let [scx, scy, scz] = turn_extent(t.scale, up);
                self.indent(depth);
                self.s("cad.Transform: { tx: ");
                self.f(tx);
                self.s(", ty: ");
                self.f(ty);
                self.s(", tz: ");
                self.f(tz);
                self.s(", rx: ");
                self.f(rotx);
                self.s(", ry: ");
                self.f(roty);
                self.s(", rz: ");
                self.f(rotz);
                self.s(", rw: ");
                self.f(rotw);
                self.s(", sx: ");
                self.f(scx);
                self.s(", sy: ");
                self.f(scy);
                self.s(", sz: ");
                self.f(scz);
                self.line(" }");
            }
            Transform::Matrix(m) => {
                let turned = Matrix { linear: turn_tensor(m.linear, up), translation: turn(m.translation, up) };
                let cm = turned.column_major();
                self.indent(depth);
                self.s("cad.MatrixTransform: { m: [");
                for (k, &v) in cm.iter().enumerate() {
                    if k > 0 {
                        self.s(", ");
                    }
                    self.f(v);
                }
                self.line("] }");
            }
        }
    }

    fn s(&mut self, text: &str) {
        self.out.put_str(text);
    }

    fn line(&mut self, text: &str) {
        self.s(text);
        self.out.put_byte(b'\n');
    }

    fn indent(&mut self, depth: usize) {
        // Braces carry nesting. Keep whitespace linear even on a chain of parts.
        for _ in 0..depth.min(32) {
            self.s("  ");
        }
    }

    fn u(&mut self, n: u64) {
        self.out.int(n);
    }

    fn f(&mut self, x: f64) {
        if x.is_finite() {
            self.out.float(crate::sink::canon(x));
        } else {
            self.finite = false;
        }
    }

    fn quoted(&mut self, text: &str) {
        self.out.put_byte(b'"');
        blaze_text::escape::json(text, &mut *self.out);
        self.out.put_byte(b'"');
    }

    /// Sanitize an arbitrary CAD part/material/socket name into a valid Flecs identifier
    /// (`[A-Za-z_][A-Za-z0-9_]*`).
    fn ident(&mut self, name: &str) {
        let mut first = true;
        for b in name.bytes() {
            let valid = b.is_ascii_alphanumeric() || b == b'_';
            if first {
                first = false;
                if b.is_ascii_digit() || !valid {
                    self.out.put_byte(b'_');
                }
                if b.is_ascii_digit() {
                    self.out.put_byte(b);
                    continue;
                }
            }
            self.out.put_byte(if valid { b } else { b'_' });
        }
        if first {
            self.s("_unnamed");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{FlecsError, FlecsOpts, flecs_prefab, flecs_prefab_with_aux_meshes};
    use crate::tests::heap;
    use crate::{Collider, Joint, JointKind, Matrix, Part, Scene, Socket, Transform, Trs, Up};

    #[test]
    fn cad_placements_follow_the_declared_prefab_frame() {
        let centre = [1.0, 2.0, 3.0];
        let sockets = [Socket {
            name: "pin",
            transform: Transform::Trs(Trs { translation: centre, scale: [4.0, 5.0, 6.0], ..Trs::IDENTITY }),
        }];
        let parts = [Part {
            name: "arm",
            parent: None,
            transform: Transform::Matrix(Matrix { translation: centre, ..Matrix::IDENTITY }),
            mesh: None,
            lods: &[],
            mass: None,
            joint: Some(Joint { name: "spin", kind: JointKind::Revolute, axis: [0.0, 0.0, 1.0], limits: None }),
            collider: Some(Collider::Box { centre, half: [4.0, 5.0, 6.0] }),
            sockets: &sockets,
        }];
        let scene = Scene { parts: &parts, materials: &[], .. };
        let opts = FlecsOpts {
            prefab_name: "Rig", asset_uri: "rig.glb", include_schema: false, alloc: heap(), scratch: heap(), ..
        };
        let y = match flecs_prefab(&scene, opts) {
            Ok(bytes) => crate::guard(bytes, heap()),
            Err(err) => panic!("Y-up export failed: {err:?}"),
        };
        let Ok(y) = core::str::from_utf8(&y) else { panic!("Y-up prefab is not UTF-8") };
        assert!(y.contains("up: \"Y\""));
        assert!(y.contains(", 1, 3, -2, 1]"));
        assert!(y.contains("tx: 1, ty: 3, tz: -2"));
        assert!(y.contains("sx: 4, sy: 6, sz: 5"));
        assert!(y.contains("ax: 0, ay: 1, az: 0"));
        assert!(y.contains("cx: 1, cy: 3, cz: -2, hx: 4, hy: 6, hz: 5"));

        let z = match flecs_prefab(&scene, FlecsOpts { up: Up::Z, ..opts }) {
            Ok(bytes) => crate::guard(bytes, heap()),
            Err(err) => panic!("Z-up export failed: {err:?}"),
        };
        let Ok(z) = core::str::from_utf8(&z) else { panic!("Z-up prefab is not UTF-8") };
        assert!(z.contains("up: \"Z\""));
        assert!(z.contains(", 1, 2, 3, 1]"));
        assert!(z.contains("tx: 1, ty: 2, tz: 3"));
        assert!(z.contains("ax: 0, ay: 0, az: 1"));
        assert!(z.contains("cx: 1, cy: 2, cz: 3, hx: 4, hy: 5, hz: 6"));
    }

    #[test]
    fn discarded_meshes_still_occupy_their_glb_slots() {
        let group = Part {
            name: "base",
            parent: None,
            transform: Transform::IDENTITY,
            mesh: None,
            lods: &[],
            mass: None,
            joint: None,
            collider: None,
            ..
        };
        let parts = [group, Part {
            name: "arm",
            parent: Some(0),
            collider: Some(Collider::Sphere { centre: [0.0; 3], radius: 1.0 }),
            ..group
        }];
        let scene = Scene { parts: &parts, materials: &[], .. };
        let opts = FlecsOpts {
            prefab_name: "Rig", asset_uri: "rig.glb", include_schema: false, alloc: heap(), scratch: heap(), ..
        };
        let bytes = match flecs_prefab_with_aux_meshes(&scene, opts, |i| [(2, 3), (1, 4)][i]) {
            Ok(bytes) => crate::guard(bytes, heap()),
            Err(err) => panic!("auxiliary mesh export failed: {err:?}"),
        };
        let Ok(text) = core::str::from_utf8(&bytes) else { panic!("prefab is not UTF-8") };
        assert!(text.contains("cad.ColliderHulls: { first_mesh: 2, count: 3 }"));
        assert!(text.contains("cad.ColliderSphere:"));
        assert!(text.contains("cad.ColliderHulls: { first_mesh: 6, count: 4 }"));
        assert_eq!(
            crate::tests::discard(flecs_prefab_with_aux_meshes(&scene, opts, |_| (u32::MAX, 1))),
            Err(FlecsError::IndexOverflow)
        );
    }
}
