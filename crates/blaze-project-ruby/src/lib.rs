//! DHH-clean Ruby projection and self-contained interactive HTML5 reader & semantic diff viewer
//! over [`blaze_project`] and [`blaze_code_db`].
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**,
//! **zero external JS frameworks**, **zero W2 dependencies**.
//!
//! - [`syntax`]: Unifies `struct`/`enum` + all cross-module `impl` blocks via `ImplTarget`
//!   `MerkleEdge`s into clean `class Name ... end` units, rewrites `match` -> `case`/`when` and
//!   `.map(|x| ...)` -> `.map { |x| ... }`, and hides Rust ceremony (`'a`/`'id` lifetimes,
//!   `&BrandedAlloc`/`&Cx` capability params, `pub(crate)`, `where` bounds, turbofish) into
//!   structured [`RubyHoverMeta`].
//! - [`html_view`]: Emits a gorgeous self-contained HTML5 reader (`index.html`) and interactive
//!   `TypedSemanticDiff` viewer (`diff.html`) with clickable `MerkleEdge` anchors, rich hover
//!   popovers, `BZAT01` green/red test-attestation badges, and instant `Ruby <-> Full Rust`
//!   toggles.
//! - [`RubyProjection`]: Implements [`blaze_project::Projection`].

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod html_view;
pub mod syntax;

use core::alloc::Allocator;

use blaze_code_db::{TypedSemanticDiff, TypedSnapshot};
use blaze_id::ItemKey;
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedString, UnmanagedVec};
use blaze_project::{ProjectError, ProjectedTree, Projection, ProjectionOpts};

pub use html_view::{push_anchor_id, push_html_escaped, render_diff_html, render_snapshot_html};
pub use syntax::{
    EffectSet, RubyHoverMeta, RubyProjectionModel, RubyUnit, project_snapshot_to_ruby,
    rewrite_rust_expr_to_ruby,
};

/// Zero-sized DHH-clean Ruby & interactive HTML5 [`Projection`] implementation.
#[derive(Clone, Copy, Default, Debug)]
pub struct RubyProjection;

impl Projection for RubyProjection {
    #[inline]
    fn name(&self) -> &'static str {
        "ruby"
    }

    fn project_snapshot<'id, A: Allocator>(
        &self,
        snapshot: &TypedSnapshot<'id>,
        opts: &ProjectionOpts,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ProjectedTree<'id>, ProjectError> {
        let model = LinearGuard::new(
            project_snapshot_to_ruby(snapshot, alloc)?,
            move |m: RubyProjectionModel<'id>| m.free(alloc),
        );

        let mut tree = LinearGuard::new(
            ProjectedTree::new(snapshot.snapshot_digest()),
            move |t: ProjectedTree<'id>| t.free(alloc),
        );

        // Emit one clean `.rb` file per logical Rust module path (with bidirectional SourceMap!).
        let mut emitted_mods = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, UnmanagedString<'id>>| v.free_elements_with(alloc),
        );
        let mut rb_buf = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let mut spans = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, (ItemKey, u32, u32)>| v.free(alloc),
        );

        for u in model.units.as_slice() {
            let mp = u.meta.module_path();
            if emitted_mods.as_slice().iter().any(|s| s.as_str() == mp) {
                continue;
            }
            let owned_mp = UnmanagedString::try_from_str_in(alloc, mp)
                .map_err(|_| ProjectError::AllocFailure)?;
            if let Err(r) = emitted_mods.try_push(alloc, owned_mp) {
                r.value.free(alloc);
                return Err(ProjectError::AllocFailure);
            }

            rb_buf.clear();
            spans.clear();
            for cand in model.units.as_slice() {
                if cand.meta.module_path() != mp {
                    continue;
                }
                if !rb_buf.is_empty() {
                    rb_buf.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
                }
                let start = u32::try_from(rb_buf.len()).map_err(|_| ProjectError::LengthOverflow)?;
                rb_buf
                    .try_push_str(alloc, cand.ruby_code.as_str())
                    .map_err(|_| ProjectError::AllocFailure)?;
                let end = u32::try_from(rb_buf.len()).map_err(|_| ProjectError::LengthOverflow)?;
                for &mk in cand.member_keys.as_slice() {
                    spans
                        .try_push(alloc, (mk, start, end))
                        .map_err(|_| ProjectError::AllocFailure)?;
                }
            }

            let mut rb_path = LinearGuard::new(
                UnmanagedString::new(),
                move |s: UnmanagedString<'id>| s.free(alloc),
            );
            let stem = mp.strip_suffix(".rs").unwrap_or(mp);
            rb_path.try_push_str(alloc, stem).map_err(|_| ProjectError::AllocFailure)?;
            rb_path.try_push_str(alloc, ".rb").map_err(|_| ProjectError::AllocFailure)?;

            let file_idx = tree.push_file(rb_path.as_str(), rb_buf.as_bytes(), false, false, alloc)?;
            if opts.include_source_map {
                for &(k, s, e) in spans.as_slice() {
                    tree.source_map_mut().push(file_idx, k, s, e, alloc)?;
                }
            }
        }

        // Emit self-contained interactive HTML5 reader (`index.html`).
        let html = LinearGuard::new(
            render_snapshot_html(snapshot, &model, opts, alloc)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let _html_idx = tree.push_file("index.html", html.as_bytes(), false, false, alloc)?;

        if opts.include_source_map {
            tree.finalize(alloc)?;
        }

        Ok(LinearGuard::dismiss(tree))
    }

    fn project_diff<'id, A: Allocator>(
        &self,
        old: &TypedSnapshot<'id>,
        new: &TypedSnapshot<'id>,
        diff: &TypedSemanticDiff<'id>,
        opts: &ProjectionOpts,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ProjectedTree<'id>, ProjectError> {
        let old_model = LinearGuard::new(
            project_snapshot_to_ruby(old, alloc)?,
            move |m: RubyProjectionModel<'id>| m.free(alloc),
        );
        let new_model = LinearGuard::new(
            project_snapshot_to_ruby(new, alloc)?,
            move |m: RubyProjectionModel<'id>| m.free(alloc),
        );
        let diff_html = LinearGuard::new(
            render_diff_html(old, new, diff, &old_model, &new_model, opts, alloc)?,
            move |s: UnmanagedString<'id>| s.free(alloc),
        );

        let mut tree = LinearGuard::new(
            ProjectedTree::new(new.snapshot_digest()),
            move |t: ProjectedTree<'id>| t.free(alloc),
        );
        let _ = tree.push_file("diff.html", diff_html.as_bytes(), false, false, alloc)?;
        Ok(LinearGuard::dismiss(tree))
    }
}

#[cfg(test)]
mod tests {
    use core::mem;

    use blaze_code_db::{
        AttestationDigest, AttestationInput, CodeDb, CodeDbConfig, CommandVerdict, IngestOpts,
        SandboxPolicy, TypedSnapshot, WorkspaceFile, import_workspace, semantic_diff,
    };
    use blaze_git::ssh_sign::Ed25519SigningKey;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, DropWith, LinearGuard, with_brand};
    use bstd::block::{Blocks, SimBlockIo};

    use super::*;

    fn rich_workspace<'a>() -> [WorkspaceFile<'a>; 2] {
        [
            WorkspaceFile {
                crate_name: "app",
                rel_path: "src/point.rs",
                bytes: br#"
pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub trait Measurable {
    fn norm(&self) -> i32;
}

impl Point {
    pub fn origin() -> i32 {
        0
    }
}
"#,
            },
            WorkspaceFile {
                crate_name: "app",
                rel_path: "src/ops.rs",
                bytes: br#"
impl Measurable for Point {
    fn norm(&self) -> i32 {
        self.x + self.y
    }
}

pub(crate) fn classify<'id, 'a, A: Allocator>(
    code: i32,
    alloc: &BrandedAlloc<'id, A>,
    cx: &Cx,
) -> Result<i32, Err>
where
    A: Allocator + Copy,
{
    match code {
        0 => 10,
        1 => 20,
        _ => 99,
    }
}

pub fn scale_all<'a>(items: &'a [i32]) -> Vec<i32> {
    items.iter().map(|x| x * 2).collect::<Vec<i32>>()
}

pub fn run_all(p: &Point) -> i32 {
    classify(p.x, alloc, cx) + p.norm()
}
"#,
            },
        ]
    }

    #[test]
    fn ruby_unifies_cross_module_impls_hides_ceremony_and_emits_interactive_html() {
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(mem::size_of::<RubyProjection>(), 0);
            assert_eq!(mem::size_of::<EffectSet>(), 1);
            assert_eq!(mem::size_of::<RubyHoverMeta<'_>>(), 120);
            assert_eq!(mem::size_of::<RubyUnit<'_>>(), 200);
            assert_eq!(mem::size_of::<RubyProjectionModel<'_>>(), 16);
        }

        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let io = SimBlockIo::new_4k(Blocks(128), 7, &counting).expect("io");
            let mut db = LinearGuard::new(
                CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
                |d| d.drop_with(&alloc),
            );

            let ws = rich_workspace();
            let snap1 = {
                let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(&mut tx, &ws, IngestOpts::DEFAULT, &alloc).expect("import");
                db.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit")
            };

            // Attach a verified BZAT01 PASS attestation covering `Point` and `classify`!
            let key = Ed25519SigningKey::from_seed([0x77; 32]);
            let t_pre = LinearGuard::new(
                TypedSnapshot::load(&mut db, None, snap1, &alloc).expect("load pre"),
                |t| t.free(&alloc),
            );
            let point_key = t_pre.find_key_by_name(Some("src/point.rs"), "Point").expect("Point");
            let classify_key =
                t_pre.find_key_by_name(Some("src/ops.rs"), "classify").expect("classify");
            let point_nd = t_pre.items()[t_pre.index_of_key(point_key).unwrap()].node_digest;
            let classify_nd = t_pre.items()[t_pre.index_of_key(classify_key).unwrap()].node_digest;
            drop(t_pre);

            {
                let mut tx_att = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
                let _ = tx_att
                    .put_attestation(
                        &AttestationInput {
                            snapshot_digest: snap1,
                            prev_attestation: AttestationDigest::EMPTY,
                            verdict: CommandVerdict::Pass,
                            sandbox_policy: SandboxPolicy::Strict,
                            timestamp_ns: 999,
                            command: "blaze test -p app",
                            tested_nodes: &[point_nd, classify_nd],
                        },
                        &key,
                        &alloc,
                    )
                    .expect("attest");
                let _ = db.commit_tx(LinearGuard::dismiss(tx_att), &alloc).expect("commit att");
            }

            let t1 = LinearGuard::new(
                TypedSnapshot::load(&mut db, None, snap1, &alloc).expect("load t1"),
                |t| t.free(&alloc),
            );
            let model = LinearGuard::new(
                project_snapshot_to_ruby(&t1, &alloc).expect("ruby model"),
                |m| m.free(&alloc),
            );

            // 1. Struct + CROSS-MODULE `impl` unification into ONE `class Point ... end`!
            let point_unit = model.unit_for_key(point_key).expect("Point unit");
            assert_eq!(point_unit.member_keys.len(), 3, "Point + impl Point + cross-module impl Measurable for Point");
            let point_rb = point_unit.ruby_code.as_str();
            assert!(point_rb.contains("class Point"));
            assert!(point_rb.contains("include Measurable"));
            assert!(point_rb.contains("attr_accessor :x, :y"));
            assert!(point_rb.contains("def self.origin"));
            assert!(point_rb.contains("def norm"));
            assert!(point_rb.contains("x + y"), "point_rb was:\n{point_rb}");
            assert!(point_rb.contains("end"));

            // 2. Ceremony elision (`'id`, `'a`, `&BrandedAlloc`, `&Cx`, `pub(crate)`, `where`) +
            //    `match` -> `case`/`when` + structured hover metadata!
            let classify_unit = model.unit_for_key(classify_key).expect("classify unit");
            let classify_rb = classify_unit.ruby_code.as_str();
            assert!(classify_rb.contains("def classify(code)"), "capability params elided: {classify_rb}");
            assert!(!classify_rb.contains("BrandedAlloc"));
            assert!(!classify_rb.contains("pub(crate)"));
            assert!(!classify_rb.contains("'id"));
            assert!(classify_rb.contains("case code"));
            assert!(classify_rb.contains("when 0"));
            assert!(classify_rb.contains("else"));
            // All hidden Rust ceremony MUST be preserved in structured `RubyHoverMeta`!
            assert!(classify_unit.meta.hidden_lifetimes().contains("'id"));
            assert!(classify_unit.meta.hidden_capabilities().contains("BrandedAlloc"));
            assert!(classify_unit.meta.hidden_capabilities().contains("Cx"));
            assert!(classify_unit.meta.hidden_where_bounds().contains("where"));
            assert_eq!(classify_unit.meta.visibility(), "pub(crate)");
            assert!(classify_unit.meta.effects.has(EffectSet::ALLOC));
            assert!(classify_unit.meta.effects.has(EffectSet::IO));
            assert!(classify_unit.meta.effects.has(EffectSet::FALLIBLE));
            assert_eq!(classify_unit.meta.attestation, Some(CommandVerdict::Pass));

            // 3. Iterator chain & turbofish elision: `.iter().map(|x| x * 2).collect::<Vec<i32>>()`
            //    -> `items.map { |x| x * 2 }`!
            let scale_key = t1.find_key_by_name(Some("src/ops.rs"), "scale_all").expect("scale_all");
            let scale_unit = model.unit_for_key(scale_key).expect("scale unit");
            let scale_rb = scale_unit.ruby_code.as_str();
            assert!(scale_rb.contains("items.map { |x| x * 2 }"), "got: {scale_rb}");
            assert!(!scale_rb.contains("::<"));

            // 4. Full Projection -> `.rb` files + self-contained interactive HTML5 `index.html`!
            let proj = LinearGuard::new(
                RubyProjection
                    .project_snapshot(&t1, &ProjectionOpts::DEFAULT, &alloc)
                    .expect("project ruby"),
                |p| p.free(&alloc),
            );
            let html = proj.get_file("index.html").expect("index.html").as_str().unwrap();
            assert!(html.starts_with("<!DOCTYPE html>"));
            assert!(html.contains("toggle-all-btn"), "global Ruby <-> Full Rust toggle");
            assert!(html.contains("data-toggle-item="), "per-item Ruby <-> Full Rust toggle");
            assert!(html.contains("view-ruby") && html.contains("view-rust"));
            assert!(html.contains("BZAT01 PASS"), "green attestation badge");
            assert!(html.contains("class=\"edge-pill\" href=\"#item-"), "clickable MerkleEdge anchors");
            assert!(html.contains("data-rust-type=") && html.contains("data-effects="));
            assert!(html.contains("data-capabilities=") && html.contains("data-node-digest="));
            assert!(html.contains("BrandedAlloc&lt;&#39;id"), "HTML escaped hover metadata");

            // 5. Interactive `TypedSemanticDiff` HTML view (`BodyOnlyChanged` vs `SurfaceChanged` + blast-radius pills)!
            let mut ws2 = ws;
            ws2[1].bytes = br#"
impl Measurable for Point {
    fn norm(&self) -> i32 {
        self.x + self.y
    }
}

pub(crate) fn classify<'id, 'a, A: Allocator>(
    code: i64,
    alloc: &BrandedAlloc<'id, A>,
    cx: &Cx,
) -> Result<i64, Err>
where
    A: Allocator + Copy,
{
    match code {
        0 => 10,
        _ => 42,
    }
}

pub fn scale_all<'a>(items: &'a [i32]) -> Vec<i32> {
    items.iter().map(|x| x * 3).collect::<Vec<i32>>()
}

pub fn run_all(p: &Point) -> i32 {
    classify(p.x, alloc, cx) + p.norm()
}
"#;
            let snap2 = {
                let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(&mut tx, &ws2, IngestOpts::DEFAULT, &alloc).expect("import 2");
                db.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit 2")
            };
            let t2 = LinearGuard::new(
                TypedSnapshot::load(&mut db, None, snap2, &alloc).expect("load t2"),
                |t| t.free(&alloc),
            );
            let diff = LinearGuard::new(semantic_diff(&t1, &t2, &alloc).expect("diff"), |d| d.free(&alloc));
            let diff_tree = LinearGuard::new(
                RubyProjection
                    .project_diff(&t1, &t2, &diff, &ProjectionOpts::DEFAULT, &alloc)
                    .expect("project diff"),
                |d| d.free(&alloc),
            );
            let diff_html = diff_tree.get_file("diff.html").expect("diff.html").as_str().unwrap();
            assert!(diff_html.contains("<!DOCTYPE html>"));
            assert!(diff_html.contains("BodyOnlyChanged: 1"));
            assert!(diff_html.contains("SurfaceChanged: 1"));
            assert!(diff_html.contains("class=\"blast-pill\""), "interactive blast-radius pills");
            assert!(diff_html.contains("run_all"), "caller `run_all` shown in blast radius");
        });
        counting.assert_empty();
    }
}
