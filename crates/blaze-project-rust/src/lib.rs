//! Deterministic Rust `.rs` projection (`RustProjection`) and reverse `parse_back` delta engine
//! over [`blaze_code_db`] and [`blaze_project`].
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**
//! (`BrandedAlloc` / `UnmanagedVec` / `UnmanagedString` / `DropWith`).
//!
//! - [`RustProjection`]: Implements [`Projection`], emitting deterministic `.rs` module files
//!   from `BZMD01`/`BZMT01`/`BZMN01`, preserving non-Rust assets verbatim, honoring
//!   `--preserve-untouched` (`ProjectionOpts::preserve_untouched`) via `BZSN01.origin_map`, and
//!   populating a bidirectional [`blaze_project::SourceMap`].
//! - [`parse_back_module`]: Maps edited `.rs` source back to minimal item-grained `CodeDbTx`
//!   deltas (`put_item` / `remove_item`) with zero writes for unchanged items.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::alloc::Allocator;

use blaze_code_db::{
    CodeDbTx, RecordKind, SnapshotDigest, TypedSemanticDiff, TypedSnapshot, import_rust_file,
};
use blaze_id::ItemKey;
use blaze_item_merkle::VerifiedModuleTree;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString, UnmanagedVec};
use blaze_project::{ProjectError, ProjectedTree, Projection, ProjectionOpts};
use blaze_surface::Edition;

/// Zero-sized Rust `.rs` [`Projection`] implementation over `BZMD01`/`BZMT01`/`BZMN01`.
#[derive(Clone, Copy, Default, Debug)]
pub struct RustProjection;

/// Summary of item-grained deltas staged into a [`CodeDbTx`] by [`parse_back_module`].
///
/// Packed-slice layout: stores `put_keys` and `removed_keys` in **one contiguous `UnmanagedVec`**
/// (`24` bytes on 64-bit, zero stored allocators!).
#[blaze::linear]
#[derive(Debug)]
pub struct ParseBackDelta<'id> {
    keys: UnmanagedVec<'id, ItemKey>,
    put_end: u32,
    pub unchanged_count: usize,
}

impl<'id> ParseBackDelta<'id> {
    /// Item keys staged via `CodeDbTx::put_item` (added or modified).
    #[inline]
    pub fn put_keys(&self) -> &[ItemKey] {
        let end = self.put_end as usize;
        self.keys.as_slice().get(..end).unwrap_or(&[])
    }

    /// Item keys staged via `CodeDbTx::remove_item`.
    #[inline]
    pub fn removed_keys(&self) -> &[ItemKey] {
        let start = self.put_end as usize;
        self.keys.as_slice().get(start..).unwrap_or(&[])
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.keys.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for ParseBackDelta<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl Projection for RustProjection {
    #[inline]
    fn name(&self) -> &'static str {
        "rust"
    }

    fn project_snapshot<'id, A: Allocator>(
        &self,
        snapshot: &TypedSnapshot<'id>,
        opts: &ProjectionOpts,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ProjectedTree<'id>, ProjectError> {
        let mut tree = LinearGuard::new(
            ProjectedTree::new(snapshot.snapshot_digest()),
            move |t: ProjectedTree<'id>| t.free(alloc),
        );

        let mut buf = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let mut emitted_keys = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
        );
        let mut mod_spans = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, (ItemKey, u32, u32)>| v.free(alloc),
        );

        // 1. Project every Rust module deterministically from BZMD01 + BZMN01.
        for mod_idx in 0..snapshot.module_count() {
            let Some((rel_path, _md, _td, mv)) = snapshot.verified_module(mod_idx) else {
                continue;
            };

            // Honor `--preserve-untouched`: emit verbatim original bytes when origin_map entry exists.
            if opts.preserve_untouched
                && let Some(orig_bytes) = snapshot.origin_bytes_for(rel_path)
            {
                let file_idx = tree.push_file(rel_path, orig_bytes, false, true, alloc)?;
                if opts.include_source_map
                    && let Ok(orig_str) = core::str::from_utf8(orig_bytes)
                {
                    let total_len =
                        u32::try_from(orig_str.len()).map_err(|_| ProjectError::LengthOverflow)?;
                    for i in 0..mv.ordered_item_count() {
                        if let Some(key) = mv.ordered_item(i)
                            && let Some(item_idx) = snapshot.index_of_key(key)
                            && let Some(meta) = snapshot.item_meta(item_idx)
                        {
                            // Best-effort exact anchor inside verbatim text (falls back to 0..len).
                            let (s, e) = if let Some(pos) = orig_str.find(meta.item_name) {
                                let ps = u32::try_from(pos).unwrap_or(0);
                                let pe = ps.saturating_add(meta.item_name.len() as u32).min(total_len);
                                (ps, pe)
                            } else {
                                (0, total_len)
                            };
                            tree.source_map_mut().push(file_idx, key, s, e, alloc)?;
                        }
                    }
                }
                continue;
            }

            buf.clear();
            emitted_keys.clear();
            mod_spans.clear();

            if !mv.inner_attrs().is_empty() {
                buf.try_push_str(alloc, mv.inner_attrs()).map_err(|_| ProjectError::AllocFailure)?;
                buf.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
            }
            if !mv.ordered_prelude().is_empty() {
                if !buf.is_empty() {
                    buf.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
                }
                buf.try_push_str(alloc, mv.ordered_prelude())
                    .map_err(|_| ProjectError::AllocFailure)?;
                buf.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
            }

            // Emit items in canonical source order from `BZMD01`.
            for i in 0..mv.ordered_item_count() {
                if let Some(key) = mv.ordered_item(i)
                    && let Some(item_idx) = snapshot.index_of_key(key)
                {
                    let (start, end) = render_item_into(snapshot, item_idx, &mut buf, alloc)?;
                    mod_spans
                        .try_push(alloc, (key, start, end))
                        .map_err(|_| ProjectError::AllocFailure)?;
                    emitted_keys.try_push(alloc, key).map_err(|_| ProjectError::AllocFailure)?;
                }
            }

            // Emit any remaining items belonging to `rel_path` in deterministic `ItemKey` order.
            for (item_idx, it) in snapshot.items().iter().enumerate() {
                if emitted_keys.as_slice().contains(&it.key) {
                    continue;
                }
                if let Some(meta) = snapshot.item_meta(item_idx)
                    && meta.module_path == rel_path
                {
                    let (start, end) = render_item_into(snapshot, item_idx, &mut buf, alloc)?;
                    mod_spans
                        .try_push(alloc, (it.key, start, end))
                        .map_err(|_| ProjectError::AllocFailure)?;
                    emitted_keys.try_push(alloc, it.key).map_err(|_| ProjectError::AllocFailure)?;
                }
            }

            let file_idx = tree.push_file(rel_path, buf.as_bytes(), false, false, alloc)?;
            if opts.include_source_map {
                for &(key, start, end) in mod_spans.as_slice() {
                    tree.source_map_mut().push(file_idx, key, start, end, alloc)?;
                }
            }
        }

        // 2. Preserve non-Rust assets (`Cargo.toml`, docs, configs, etc.) verbatim!
        if opts.include_assets {
            for asset_idx in 0..snapshot.asset_count() {
                if let Some((rel_path, _cid, bytes)) = snapshot.asset_entry(asset_idx) {
                    let is_binary = core::str::from_utf8(bytes).is_err();
                    let _ = tree.push_file(rel_path, bytes, is_binary, true, alloc)?;
                }
            }
        }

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
        let mut tree = LinearGuard::new(
            ProjectedTree::new(new.snapshot_digest()),
            move |t: ProjectedTree<'id>| t.free(alloc),
        );
        let mut out = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        let mut spans = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, (ItemKey, u32, u32)>| v.free(alloc),
        );

        out.try_push_str(alloc, "// === BLAZE SEMANTIC RUST DIFF ===\n")
            .map_err(|_| ProjectError::AllocFailure)?;

        emit_diff_section(
            "// --- BODY-ONLY CHANGED (0 callers invalidated) ---\n",
            diff.body_only_changed(),
            new,
            &mut out,
            &mut spans,
            alloc,
        )?;
        emit_diff_section(
            "// --- SURFACE CHANGED ---\n",
            diff.surface_changed(),
            new,
            &mut out,
            &mut spans,
            alloc,
        )?;
        emit_diff_section("// --- ADDED ---\n", diff.added(), new, &mut out, &mut spans, alloc)?;
        emit_diff_section(
            "// --- REMOVED ---\n",
            diff.removed(),
            old,
            &mut out,
            &mut spans,
            alloc,
        )?;
        emit_diff_section(
            "// --- INVALIDATED DEPENDENTS (BLAST RADIUS) ---\n",
            diff.invalidated_dependents(),
            old,
            &mut out,
            &mut spans,
            alloc,
        )?;

        let file_idx = tree.push_file("semantic-diff.rs", out.as_bytes(), false, false, alloc)?;
        if opts.include_source_map {
            for &(k, s, e) in spans.as_slice() {
                tree.source_map_mut().push(file_idx, k, s, e, alloc)?;
            }
            tree.finalize(alloc)?;
        }

        Ok(LinearGuard::dismiss(tree))
    }
}

/// Maps edits to a projected `.rs` module (`edited_source` at `rel_path`) back into minimal
/// item-grained `CodeDbTx` deltas (`put_item` / `remove_item`), leaving unchanged items untouched!
pub fn parse_back_module<'id, A: Allocator>(
    snapshot: &TypedSnapshot<'id>,
    crate_name: &str,
    rel_path: &str,
    edited_source: &str,
    edition: Edition,
    tx: &mut CodeDbTx<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ParseBackDelta<'id>, ProjectError> {
    // Reuse `blaze_code_db::import_rust_file` (Rule 30 one-concept-one-home) into a scratch tx
    // so ItemKey derivation, surface canonicalization, and BZMN01 encoding match 100%!
    let mut scratch = LinearGuard::new(
        CodeDbTx::begin(SnapshotDigest::EMPTY),
        move |t: CodeDbTx<'id>| t.abort(alloc),
    );
    let imported =
        import_rust_file(&mut scratch, crate_name, rel_path, edited_source, edition, alloc)?;
    let tree_bytes = scratch
        .get_staged_record(RecordKind::ModuleTree, imported.tree_digest.as_bytes())
        .ok_or(ProjectError::ParseBack { what: "missing parsed ModuleTree in scratch tx" })?;
    let new_tree = VerifiedModuleTree::open(tree_bytes)
        .map_err(|_| ProjectError::ParseBack { what: "corrupt parsed ModuleTree" })?;

    // Collect existing item keys in `snapshot` belonging to `rel_path`.
    let mut old_keys = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    for (idx, it) in snapshot.items().iter().enumerate() {
        if let Some(meta) = snapshot.item_meta(idx)
            && meta.module_path == rel_path
        {
            old_keys.try_push(alloc, it.key).map_err(|_| ProjectError::AllocFailure)?;
        }
    }

    let mut delta_keys = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, ItemKey>| v.free(alloc),
    );
    let mut unchanged_count = 0usize;

    // Pass 1: Added or modified items -> `tx.put_item`.
    for entry in new_tree.iter() {
        let same = snapshot.index_of_key(entry.key).is_some_and(|oidx| {
            let old_it = snapshot.items()[oidx];
            old_it.surface_digest == entry.surface_digest && old_it.body_digest == entry.body_digest
        });
        if same {
            unchanged_count += 1;
            continue;
        }
        let nbytes = scratch
            .get_staged_record(RecordKind::ItemNode, entry.node_digest.as_bytes())
            .ok_or(ProjectError::ParseBack { what: "missing parsed ItemNode in scratch tx" })?;
        let _ = tx.put_item(rel_path, entry.key, nbytes, alloc)?;
        delta_keys.try_push(alloc, entry.key).map_err(|_| ProjectError::AllocFailure)?;
    }
    let put_end = u32::try_from(delta_keys.len()).map_err(|_| ProjectError::LengthOverflow)?;

    // Pass 2: Removed items -> `tx.remove_item`.
    for &old_key in old_keys.as_slice() {
        if new_tree.lookup(old_key).is_none() {
            tx.remove_item(rel_path, old_key, alloc)?;
            delta_keys.try_push(alloc, old_key).map_err(|_| ProjectError::AllocFailure)?;
        }
    }

    Ok(ParseBackDelta { keys: LinearGuard::dismiss(delta_keys), put_end, unchanged_count })
}

fn render_item_into<'id, A: Allocator>(
    snapshot: &TypedSnapshot<'id>,
    item_idx: usize,
    out: &mut UnmanagedString<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(u32, u32), ProjectError> {
    if !out.is_empty() {
        out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
    }
    let start = u32::try_from(out.len()).map_err(|_| ProjectError::LengthOverflow)?;
    let surf = snapshot.item_surface_str(item_idx).unwrap_or("");
    out.try_push_str(alloc, surf).map_err(|_| ProjectError::AllocFailure)?;
    let body = snapshot.item_body_str(item_idx).unwrap_or("");
    if !body.is_empty() {
        if !body.starts_with(' ') && !body.starts_with('\n') {
            out.try_push(alloc, ' ').map_err(|_| ProjectError::AllocFailure)?;
        }
        out.try_push_str(alloc, body).map_err(|_| ProjectError::AllocFailure)?;
    }
    let end = u32::try_from(out.len()).map_err(|_| ProjectError::LengthOverflow)?;
    out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
    Ok((start, end))
}

fn emit_diff_section<'id, A: Allocator>(
    header: &str,
    keys: &[ItemKey],
    snap: &TypedSnapshot<'id>,
    out: &mut UnmanagedString<'id>,
    spans: &mut UnmanagedVec<'id, (ItemKey, u32, u32)>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ProjectError> {
    if keys.is_empty() {
        return Ok(());
    }
    out.try_push(alloc, '\n').map_err(|_| ProjectError::AllocFailure)?;
    out.try_push_str(alloc, header).map_err(|_| ProjectError::AllocFailure)?;
    for &k in keys {
        if let Some(idx) = snap.index_of_key(k) {
            let (s, e) = render_item_into(snap, idx, out, alloc)?;
            spans.try_push(alloc, (k, s, e)).map_err(|_| ProjectError::AllocFailure)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use core::mem;

    use blaze_code_db::{
        CodeDb, CodeDbConfig, IngestOpts, TypedSnapshot, WorkspaceFile, import_workspace,
        semantic_diff,
    };
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, with_brand};
    use bstd::block::{Blocks, SimBlockIo};

    use super::*;

    fn sample_ws<'a>() -> [WorkspaceFile<'a>; 3] {
        [
            WorkspaceFile {
                crate_name: "demo",
                rel_path: "Cargo.toml",
                bytes: b"[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
            },
            WorkspaceFile {
                crate_name: "demo",
                rel_path: "src/untouched.rs",
                bytes: b"// Bespoke upstream comment & spacing!\npub fn   keep_me(  x: i32 ) -> i32 {   x + 1 }\n",
            },
            WorkspaceFile {
                crate_name: "demo",
                rel_path: "src/lib.rs",
                bytes: br#"//! Root crate
pub mod untouched;

pub struct Vec2 {
    pub x: i32,
    pub y: i32,
}

impl Vec2 {
    pub fn dot(&self, other: &Vec2) -> i32 {
        self.x * other.x + self.y * other.y
    }
}

pub fn add(a: i32, b: i32) -> i32 {
    a + b
}

pub fn entry(a: i32) -> i32 {
    add(a, 1)
}
"#,
            },
        ]
    }

    #[test]
    fn round_trip_import_project_rust_import_produces_bit_identical_tree_digest() {
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(mem::size_of::<RustProjection>(), 0);
            assert_eq!(mem::size_of::<ParseBackDelta<'_>>(), 32);
        }

        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let io1 = SimBlockIo::new_4k(Blocks(128), 11, &counting).expect("io1");
            let mut db1 = LinearGuard::new(
                CodeDb::open(io1, CodeDbConfig::COMPACT, &alloc).expect("open db1"),
                |d| d.drop_with(&alloc),
            );

            let ws = sample_ws();
            let snap1 = {
                let mut tx = LinearGuard::new(db1.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(&mut tx, &ws, IngestOpts::DEFAULT, &alloc).expect("import 1");
                db1.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit 1")
            };

            let t1 = LinearGuard::new(
                TypedSnapshot::load(&mut db1, None, snap1, &alloc).expect("load t1"),
                |t| t.free(&alloc),
            );
            let projected = LinearGuard::new(
                RustProjection
                    .project_snapshot(&t1, &ProjectionOpts::DEFAULT, &alloc)
                    .expect("project rust"),
                |p| p.free(&alloc),
            );
            assert_eq!(projected.file_count(), 3);

            // Verify bidirectional SourceMap (`ItemKey <-> byte span`).
            let add_key = t1.find_key_by_name(Some("src/lib.rs"), "add").expect("add key");
            let sp = projected.source_map().spans_for_item(add_key).next().expect("span for add");
            assert_eq!(projected.item_at_path("src/lib.rs", sp.byte_start + 1), Some(add_key));

            // Re-import every projected file into a brand-new CodeDb!
            let mut re_files = LinearGuard::new(
                UnmanagedVec::new(),
                |v: UnmanagedVec<'_, WorkspaceFile<'_>>| v.free(&alloc),
            );
            for i in 0..projected.file_count() {
                let f = projected.file(i).expect("file");
                re_files
                    .try_push(
                        &alloc,
                        WorkspaceFile { crate_name: "demo", rel_path: f.rel_path, bytes: f.bytes },
                    )
                    .expect("push");
            }

            let io2 = SimBlockIo::new_4k(Blocks(128), 22, &counting).expect("io2");
            let mut db2 = LinearGuard::new(
                CodeDb::open(io2, CodeDbConfig::COMPACT, &alloc).expect("open db2"),
                |d| d.drop_with(&alloc),
            );
            let snap2 = {
                let mut tx = LinearGuard::new(db2.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(&mut tx, re_files.as_slice(), IngestOpts::DEFAULT, &alloc)
                    .expect("import 2");
                db2.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit 2")
            };
            let t2 = LinearGuard::new(
                TypedSnapshot::load(&mut db2, None, snap2, &alloc).expect("load t2"),
                |t| t.free(&alloc),
            );

            // Bit-identical combined `TreeDigest` AND per-module `TreeDigest`!
            assert_eq!(
                t1.combined_module_tree().unwrap().root_digest(),
                t2.combined_module_tree().unwrap().root_digest(),
                "import -> project-rust -> import MUST yield bit-identical TreeDigest!"
            );
            assert_eq!(t1.module_count(), t2.module_count());
            for i in 0..t1.module_count() {
                let (p1, _, td1, _) = t1.verified_module(i).unwrap();
                let (p2, _, td2, _) = t2.verified_module(i).unwrap();
                assert_eq!(p1, p2);
                assert_eq!(td1, td2, "module {p1} TreeDigest must be bit-identical");
            }
        });
        counting.assert_empty();
    }

    #[test]
    fn preserve_untouched_origin_map_and_parse_back_deltas() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let io = SimBlockIo::new_4k(Blocks(128), 33, &counting).expect("io");
            let mut db = LinearGuard::new(
                CodeDb::open(io, CodeDbConfig::COMPACT, &alloc).expect("open"),
                |d| d.drop_with(&alloc),
            );

            let ws = sample_ws();
            let snap1 = {
                let mut tx = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
                let _ = import_workspace(
                    &mut tx,
                    &ws,
                    IngestOpts { edition: Edition::E2024, timestamp_ns: 1, preserve_origin_map: true },
                    &alloc,
                )
                .expect("import with origin_map");
                db.commit_tx(LinearGuard::dismiss(tx), &alloc).expect("commit 1")
            };

            let t1 = LinearGuard::new(
                TypedSnapshot::load(&mut db, None, snap1, &alloc).expect("load t1"),
                |t| t.free(&alloc),
            );

            // Edit ONLY `src/lib.rs` via `parse_back_module` (modify `add`, remove `entry`, add `sub`)!
            let edited_lib = r#"//! Root crate
pub mod untouched;

pub struct Vec2 {
    pub x: i32,
    pub y: i32,
}

impl Vec2 {
    pub fn dot(&self, other: &Vec2) -> i32 {
        self.x * other.x + self.y * other.y
    }
}

pub fn add(a: i32, b: i32) -> i32 {
    a.wrapping_add(b)
}

pub fn sub(a: i32, b: i32) -> i32 {
    a - b
}
"#;
            let mut tx2 = LinearGuard::new(db.begin_tx(), |t| t.abort(&alloc));
            let delta = LinearGuard::new(
                parse_back_module(&t1, "demo", "src/lib.rs", edited_lib, Edition::E2024, &mut tx2, &alloc)
                    .expect("parse_back"),
                |d| d.free(&alloc),
            );
            assert_eq!(delta.put_keys().len(), 2, "only modified `add` + new `sub` staged");
            assert_eq!(delta.removed_keys().len(), 1, "only removed `entry` staged");
            assert_eq!(delta.unchanged_count, 2, "`Vec2` and `impl Vec2` skipped as unchanged");

            let snap2 = db.commit_tx(LinearGuard::dismiss(tx2), &alloc).expect("commit 2");
            let t2 = LinearGuard::new(
                TypedSnapshot::load(&mut db, None, snap2, &alloc).expect("load t2"),
                |t| t.free(&alloc),
            );

            // Project with `--preserve-untouched`!
            let opts = ProjectionOpts { preserve_untouched: true, ..ProjectionOpts::DEFAULT };
            let proj = LinearGuard::new(
                RustProjection.project_snapshot(&t2, &opts, &alloc).expect("project preserve"),
                |p| p.free(&alloc),
            );
            let untouched = proj.get_file("src/untouched.rs").expect("untouched.rs");
            assert!(untouched.preserved_verbatim);
            assert_eq!(
                untouched.bytes, ws[1].bytes,
                "untouched file must be emitted byte-for-byte identical to upstream origin!"
            );

            let lib = proj.get_file("src/lib.rs").expect("lib.rs");
            assert!(!lib.preserved_verbatim, "edited module drops origin entry and projects cleanly");
            let lib_str = lib.as_str().expect("utf8");
            assert!(lib_str.contains("a.wrapping_add(b)"));
            assert!(lib_str.contains("pub fn sub"));
            assert!(!lib_str.contains("pub fn entry"));

            // Also verify `project_diff` emits a clean semantic Rust diff!
            let diff = LinearGuard::new(semantic_diff(&t1, &t2, &alloc).expect("diff"), |d| d.free(&alloc));
            let diff_tree = LinearGuard::new(
                RustProjection.project_diff(&t1, &t2, &diff, &ProjectionOpts::DEFAULT, &alloc).expect("diff tree"),
                |d| d.free(&alloc),
            );
            let diff_text = diff_tree.get_file("semantic-diff.rs").expect("diff.rs").as_str().unwrap();
            assert!(diff_text.contains("BODY-ONLY CHANGED"));
            assert!(diff_text.contains("ADDED"));
            assert!(diff_text.contains("REMOVED"));
        });
        counting.assert_empty();
    }
}
