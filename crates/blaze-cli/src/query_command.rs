//! `blaze query <expr> [--json] [--names] [--limit <N>] [-p <pkg>]`:
//!
//! LLM-first composable workspace query driver built strictly on `bstd::fs`, `bstd::cli`,
//! `blaze-own` explicit allocators, and the pure `#![no_std]` sans-IO [`blaze_query`] engine
//! (zero `unsafe`, zero `std::fs`).
//!
//! - Pure package-graph queries (`pkg`, `deps`, `rdeps`, `changed`) read **zero** `.rs` files.
//! - Source queries (`sigs`, `fields`, `item`, `callers`, `tests`) restrict the filesystem walk
//!   to only the workspace packages that can survive any `pkg(...)` / `deps(...)` / `-p` filter,
//!   bounded by [`MAX_FILES`] and [`MAX_TOTAL_BYTES`].

use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_own::{Alloc, Box as OwnBox, Erased, Heap, String as OwnString, Vec as OwnVec};
use blaze_ws_query::eval::required_packages_in;
use blaze_ws_query::{
    EvalContext, QueryExpr, SourceFile, WorkspaceGraph, evaluate, format_json_into,
    format_names_into, format_text_into, glob_match, parse_query, parse_workspace_excludes,
    parse_workspace_members,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Dir, EntryKind, Fs, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;
use crate::pkg_selector::{
    MAX_MANIFEST_BYTES, MAX_WORKSPACE_MEMBERS, detect_changed_files, load_workspace_graph,
};
use crate::source_tree::{Lookup, SourceTree, active_source_tree};

/// Maximum `.rs` files loaded across a single query (Rule 18).
const MAX_FILES: usize = 4096;

/// Maximum combined bytes of `.rs` source loaded across a single query (64 MiB, Rule 18).
const MAX_TOTAL_BYTES: usize = 64 * 1024 * 1024;

/// Maximum bytes read from a single `.rs` file into the reusable frame read buffer.
pub(crate) const MAX_SINGLE_FILE_BYTES: usize = 8 * 1024 * 1024;

/// Maximum directory nesting depth visited during source walks (Rule 18).
pub(crate) const MAX_WALK_DEPTH: usize = 32;

#[derive(Clone, Copy)]
enum Ignore {
    SourceWalkIo,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SourceWalkIo => {
                "query-source-walk-io: source directory or .rs file was unreadable or non-UTF-8 during blaze query walk"
            }
        }
    }
}

struct LoadedFile {
    krate: OwnString<Alloc<'static>>,
    path: OwnString<Alloc<'static>>,
    text: OwnString<Alloc<'static>>,
}

/// Entry point for `blaze query <expr> [--json] [--names] [--limit <N>] [-p <pkg>]`.
pub(crate) fn command(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv: OwnVec<&str, &Frame> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let frame_alloc = erased.handle();
    let heap_alloc = heap.alloc();

    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), frame_alloc) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(err) => return Err(crate::parse_error_to_cli(err)),
    };

    let Some(expr_str) = parsed.positional(0) else {
        return Err(CliError::Usage(
            "`blaze query` requires a query expression (e.g. `blaze query 'sigs(Dir) & pkg(blaze-std)'`)",
        ));
    };

    let as_json = parsed.flag("json");
    let as_names = parsed.flag("names");
    if as_json && as_names {
        return Err(CliError::Usage("`blaze query`: pass either `--json` or `--names`, not both"));
    }

    let limit = parsed.opt_parse::<usize>("limit").map_err(crate::parse_error_to_cli)?;
    let pkg_filters = parsed
        .opt_all("package", frame_alloc)
        .map_err(|_| CliError::Text { what: "cannot allocate -p filter list" })?;

    let mut expr = parse_query(expr_str, heap_alloc)
        .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;

    // Compose `-p <spec>` flags directly into the query AST as `& (<s1> | <s2> | ...)`,
    // supporting full package-graph queries (`blaze-*`, `deps(foo)`, `changed()`) and
    // automatically activating lazy package-scoped file loading as well.
    if !pkg_filters.is_empty() {
        let mut pkg_expr: Option<QueryExpr<Alloc<'static>>> = None;
        for &pat in pkg_filters.as_slice() {
            let atom = parse_query(pat, heap_alloc)
                .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
            if atom.needs_sources() {
                return Err(CliError::Usage(
                    "`-p` filter only accepts package-graph expressions (`pkg`, `deps`, `rdeps`, `changed`, globs, `|`, `&`, `-`)",
                ));
            }
            pkg_expr = Some(match pkg_expr {
                None => atom,
                Some(prev) => QueryExpr::Union(
                    OwnBox::new_in(prev, heap_alloc),
                    OwnBox::new_in(atom, heap_alloc),
                ),
            });
        }
        if let Some(scope) = pkg_expr {
            expr = QueryExpr::Intersect(
                OwnBox::new_in(expr, heap_alloc),
                OwnBox::new_in(scope, heap_alloc),
            );
        }
    }

    crate::store::remote_cas_client::with_remote_cas_session(
        cx, fs, env, None, cx.is_simulated(), frame, heap, |remote_cas| {
            let root = fs.root();
            let mut read_buf = Bytes::new_in(frame, "blaze query read");
            let active = expr.needs_sources().then(active_source_tree).flatten();
            let live = active.as_deref().filter(|tree| tree.can_serve_authoritatively());
            let graph = if let Some(tree) = live {
                tree.drain_deltas(|_| {});
                load_live_workspace_graph(tree, &mut read_buf, heap_alloc)?
            } else {
                load_workspace_graph(cx, &root, &mut read_buf, heap_alloc)?
            };
            let changed_owned = if expr.uses_changed() {
                detect_changed_files(cx, &root, frame, heap_alloc)?
            } else {
                OwnVec::new_in(heap_alloc)
            };
            let mut changed_refs: OwnVec<&str, Alloc<'static>> =
                OwnVec::with_capacity_in(changed_owned.len(), heap_alloc);
            for path in changed_owned.as_slice() {
                changed_refs.push(path.as_str());
            }

            // Smart lazy file loading: package-only queries read ZERO `.rs` files.
            let mut loaded_files: OwnVec<LoadedFile, Alloc<'static>> = OwnVec::new_in(heap_alloc);
            if expr.needs_sources() {
                let scoped_pkgs = required_packages_in(&expr, &graph, changed_refs.as_slice(), heap_alloc);
                let load_all = scoped_pkgs.is_none();
                let should_scan = |pkg_name: &str| -> bool {
                    load_all
                        || scoped_pkgs
                            .as_ref()
                            .is_some_and(|list| list.as_slice().iter().any(|p| p.as_str() == pkg_name))
                };

                let mut total_bytes = 0usize;
                let mut source_loader = crate::source_io::WorkspaceSourceLoader::open(cx, &root);
                for pkg in graph.packages.as_slice() {
                    if !should_scan(pkg.name.as_str()) {
                        continue;
                    }
                    if loaded_files.len() >= MAX_FILES || total_bytes >= MAX_TOTAL_BYTES {
                        break;
                    }
                    if let Some(tree) = live {
                        let excluded: OwnVec<&str, Alloc<'static>> = OwnVec::from_iter_in(
                            graph.packages.as_slice().iter().filter_map(|other| {
                                (other.name != pkg.name && !other.dir.is_empty())
                                    .then_some(other.dir.as_str())
                            }),
                            heap_alloc,
                        );
                        for (path, text) in tree.collect_rs_files_under(
                            pkg.dir.as_str(),
                            excluded.as_slice(),
                            MAX_FILES - loaded_files.len(),
                            MAX_TOTAL_BYTES - total_bytes,
                        ) {
                            total_bytes += text.len();
                            loaded_files.push(LoadedFile {
                                krate: OwnString::from_str_in(pkg.name.as_str(), heap_alloc),
                                path: OwnString::from_str_in(&path, heap_alloc),
                                text: OwnString::from_str_in(&text, heap_alloc),
                            });
                        }
                        continue;
                    }
                    walk_package_sources(
                        cx,
                        &root,
                        &mut source_loader,
                        pkg.name.as_str(),
                        pkg.dir.as_str(),
                        &graph,
                        &mut read_buf,
                        &mut loaded_files,
                        &mut total_bytes,
                        heap_alloc,
                    );
                }
            }

            let mut source_views: OwnVec<SourceFile<'_>, Alloc<'static>> =
                OwnVec::with_capacity_in(loaded_files.len(), heap_alloc);
            for f in loaded_files.as_slice() {
                source_views.push(SourceFile {
                    krate: f.krate.as_str(),
                    path: f.path.as_str(),
                    text: f.text.as_str(),
                });
            }

            let ctx = EvalContext {
                graph: &graph,
                files: source_views.as_slice(),
                changed_files: changed_refs.as_slice(),
            };
            let result = evaluate(&expr, &ctx, heap_alloc)
                .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;

            let mut rendered = OwnString::new_in(heap_alloc);
            let fmt_res = if as_json {
                format_json_into(&result, limit, &mut rendered)
            } else if as_names {
                format_names_into(&result, limit, &mut rendered)
            } else {
                format_text_into(&result, limit, &mut rendered)
            };
            if fmt_res.is_err() {
                return Err(CliError::Text { what: "cannot format blaze query output" });
            }

            if let Some(remote_cas) = remote_cas {
                remote_cas.join_ribbon(0)?;
            }
            if !rendered.is_empty() {
                out.write_all(cx, rendered.as_bytes())?;
            }
            Ok(Status::OK)
        },
    )
}

fn live_manifest<'a>(tree: &SourceTree, path: &str, buffer: &'a mut Bytes<'_>) -> Option<&'a str> {
    if !matches!(tree.stat(path), Lookup::Hit(Some(meta)) if !meta.dir && meta.len <= MAX_MANIFEST_BYTES as u64)
    {
        return None;
    }
    if !matches!(tree.read_file(path, buffer), Lookup::Hit(Some(len)) if len <= MAX_MANIFEST_BYTES)
    {
        return None;
    }
    core::str::from_utf8(buffer.as_slice()).ok()
}

fn load_live_workspace_graph(
    tree: &SourceTree,
    read_buf: &mut Bytes<'_>,
    alloc: Alloc<'static>,
) -> Result<WorkspaceGraph<Alloc<'static>>, CliError> {
    let Some(root_toml) = live_manifest(tree, "Cargo.toml", read_buf) else {
        return Err(CliError::Text {
            what: "workspace query: no readable Cargo.toml found in active source tree",
        });
    };
    let mut graph = WorkspaceGraph::new_in(alloc);
    let _ = graph.add_cargo_toml("", root_toml, alloc);
    let members = parse_workspace_members(root_toml, alloc);
    let excludes = parse_workspace_excludes(root_toml, alloc);
    let mut dirs: OwnVec<OwnString<Alloc<'static>>, Alloc<'static>> = OwnVec::new_in(alloc);
    let mut add_dir = |dir: &str| {
        if dirs.len() < MAX_WORKSPACE_MEMBERS && !dirs.as_slice().iter().any(|d| d.as_str() == dir)
        {
            dirs.push(OwnString::from_str_in(dir, alloc));
        }
    };
    for member in members.as_slice() {
        let member = member.as_str().trim_start_matches("./").trim_end_matches('/');
        if member.is_empty() || member == "." {
            continue;
        }
        let parent = member.strip_suffix("/*").unwrap_or(member);
        if parent.contains(['*', '?', '[']) {
            continue;
        }
        if parent == member {
            add_dir(member);
        } else if let Lookup::Hit(Some(entries)) = tree.list_dir(parent) {
            for (name, is_dir) in entries {
                if !is_dir {
                    continue;
                }
                let dir = join_rel(parent, &name, alloc);
                if !excludes.as_slice().iter().any(|pattern| {
                    let pattern = pattern.as_str().trim_start_matches("./").trim_end_matches('/');
                    !pattern.is_empty() && glob_match(pattern, dir.as_str())
                }) {
                    add_dir(dir.as_str());
                }
            }
        }
    }
    for dir in dirs.as_slice() {
        let path = join_rel(dir.as_str(), "Cargo.toml", alloc);
        if let Some(toml) = live_manifest(tree, path.as_str(), read_buf) {
            let _ = graph.add_cargo_toml(dir.as_str(), toml, alloc);
        }
    }
    Ok(graph)
}

// ---------------------------------------------------------------------------
// Bounded iterative `.rs` walker per package (skips `target/` and `.blaze/`)
// ---------------------------------------------------------------------------

pub(crate) fn should_skip_dir(name: &str) -> bool {
    matches!(name, "target" | ".blaze" | ".git" | "node_modules")
}

fn walk_package_sources(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    loader: &mut crate::source_io::WorkspaceSourceLoader<'_>,
    pkg_name: &str,
    pkg_dir: &str,
    graph: &WorkspaceGraph<Alloc<'static>>,
    read_buf: &mut Bytes<'_>,
    out: &mut OwnVec<LoadedFile, Alloc<'static>>,
    total_bytes: &mut usize,
    alloc: Alloc<'static>,
) {
    let mut stack: OwnVec<(OwnString<Alloc<'static>>, usize), Alloc<'static>> =
        OwnVec::new_in(alloc);
    stack.push((OwnString::from_str_in(pkg_dir, alloc), 0));

    const STREAM_BATCH_FILES: usize = 64;
    let mut candidate_paths: OwnVec<OwnString<Alloc<'static>>, Alloc<'static>> =
        OwnVec::with_capacity_in(STREAM_BATCH_FILES, alloc);

    let flush_batch = |candidates: &mut OwnVec<OwnString<Alloc<'static>>, Alloc<'static>>,
                       loader: &mut crate::source_io::WorkspaceSourceLoader<'_>,
                       read_buf: &mut Bytes<'_>,
                       out: &mut OwnVec<LoadedFile, Alloc<'static>>,
                       total_bytes: &mut usize| {
        if candidates.is_empty() || out.len() >= MAX_FILES || *total_bytes >= MAX_TOTAL_BYTES {
            candidates.clear();
            return;
        }
        let mut path_refs: OwnVec<&str, Alloc<'static>> =
            OwnVec::with_capacity_in(candidates.len(), alloc);
        for path in candidates.as_slice() {
            path_refs.push(path.as_str());
        }
        loader.read_batch_utf8_lenient(
            cx,
            path_refs.as_slice(),
            MAX_SINGLE_FILE_BYTES,
            MAX_TOTAL_BYTES,
            total_bytes,
            read_buf,
            Ignore::SourceWalkIo,
            |idx, text| {
                if out.len() < MAX_FILES
                    && let Some(file_rel) = candidates.as_slice().get(idx)
                {
                    out.push(LoadedFile {
                        krate: OwnString::from_str_in(pkg_name, alloc),
                        path: OwnString::from_str_in(file_rel.as_str(), alloc),
                        text: OwnString::from_str_in(text, alloc),
                    });
                }
            },
        );
        candidates.clear();
    };

    while let Some((cur_dir, depth)) = stack.pop() {
        if out.len() >= MAX_FILES || *total_bytes >= MAX_TOTAL_BYTES || depth >= MAX_WALK_DEPTH {
            continue;
        }

        let entries = if cur_dir.is_empty() {
            match root.own_entries(cx) {
                Ok(e) => e,
                Err(err) => {
                    bstd::error::ignored(err, Ignore::SourceWalkIo);
                    continue;
                }
            }
        } else {
            let Ok(path) = Path::new(cur_dir.as_str()) else {
                continue;
            };
            match root.entries(cx, &path) {
                Ok(Some(e)) => e,
                Ok(None) => continue,
                Err(err) => {
                    bstd::error::ignored(err, Ignore::SourceWalkIo);
                    continue;
                }
            }
        };

        for i in 0..entries.len() {
            if out.len() >= MAX_FILES || *total_bytes >= MAX_TOTAL_BYTES {
                break;
            }
            let name = entries.name(i);
            match entries.kind(i) {
                EntryKind::Dir => {
                    if should_skip_dir(name) {
                        continue;
                    }
                    let child = join_rel(cur_dir.as_str(), name, alloc);
                    // Avoid double-walking nested workspace members when walking a parent package.
                    if graph.packages.as_slice().iter().any(|other| {
                        other.name.as_str() != pkg_name
                            && !other.dir.is_empty()
                            && other.dir.as_str() == child.as_str()
                    }) {
                        continue;
                    }
                    stack.push((child, depth + 1));
                }
                EntryKind::File => {
                    if !name.ends_with(".rs") {
                        continue;
                    }
                    candidate_paths.push(join_rel(cur_dir.as_str(), name, alloc));
                    if candidate_paths.len() >= STREAM_BATCH_FILES {
                        flush_batch(&mut candidate_paths, loader, read_buf, out, total_bytes);
                    }
                }
                _ => {}
            }
        }
    }

    flush_batch(&mut candidate_paths, loader, read_buf, out, total_bytes);
}

fn join_rel(dir: &str, leaf: &str, alloc: Alloc<'static>) -> OwnString<Alloc<'static>> {
    if dir.is_empty() {
        return OwnString::from_str_in(leaf, alloc);
    }
    let mut out = OwnString::with_capacity_in(dir.len() + 1 + leaf.len(), alloc);
    out.push_str(dir);
    out.push('/');
    out.push_str(leaf);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_tree::ActiveSourceTreeGuard;
    use blaze_code_db::{LtHash, RustFile, file_contribution};
    use blaze_surface::Edition;
    use bstd::args::ArgList;
    use bstd::io::Io;
    use std::sync::Arc;

    #[test]
    fn query_drains_edits_and_reads_overlay_on_empty_disk() {
        fn run(background_files: usize) -> [(u64, u64); 3] {
            let io = Io::sim(47);
            let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
            let fs = io.need_fs().expect("fs");
            let out = io.need_out().expect("out");
            let heap = blaze_own::testing::heap();
            let tree = Arc::new(SourceTree::new_virtual(heap));
            let _guard = ActiveSourceTreeGuard::enter(Some(Arc::clone(&tree)));
            let root_manifest = b"[workspace]\nmembers = ['crates/*']\n";
            let pkg_manifest = b"[package]\nname = 'live'\nversion = '0.1.0'\n";
            let manifest_path = "crates/live/Cargo.toml";
            let rust = Some(RustFile { crate_name: "live", edition: Edition::E2024 });
            let manifests = [
                ("Cargo.toml", root_manifest.as_slice()),
                (manifest_path, pkg_manifest.as_slice()),
            ];
            for (path, bytes) in manifests {
                tree.apply_edit(path, bytes, None, None).expect("manifest");
            }
            let background: std::vec::Vec<_> = (0..background_files)
                .map(|index| std::format!("crates/live/src/other_{index}.rs"))
                .collect();
            let unrelated = b"fn unrelated() {}";
            for path in &background {
                tree.apply_edit(path, unrelated, rust, None).expect("background source");
            }
            tree.drain_deltas(|_| {});

            // The first turn inserts a file. The second changes its item and adds another file.
            // The third removes the added file. Each cold oracle hashes the full current set.
            let path = "crates/live/src/main.rs";
            let extra = "crates/live/src/extra.rs";
            let before = b"pub fn needle() -> u8 { 1 }";
            let after = b"pub fn needle() -> u16 { 2 }";
            let added = b"pub fn needle() -> u32 { 3 }";
            let args = Args::from_list(ArgList::from_slices_in(
                &["blaze", "query", "item(main.rs::needle) | item(extra.rs::needle)", "--json"],
                heap.shared(),
            ));
            let mut counts = [(0, 0); 3];
            let mut output_offset = 0;
            for (turn, counts) in counts.iter_mut().enumerate() {
                let prior = tree.stats_snapshot();
                let mut cold = LtHash::zero();
                for (path, bytes) in manifests {
                    cold.add_contribution(&file_contribution(path, bytes, false));
                }
                for path in &background {
                    cold.add_contribution(&file_contribution(path, unrelated, true));
                }
                match turn {
                    0 => {
                        tree.apply_edit(path, before, rust, None).expect("insert");
                        cold.add_contribution(&file_contribution(path, before, true));
                    }
                    1 => {
                        tree.apply_edit(path, after, rust, None).expect("modify");
                        tree.apply_edit(extra, added, rust, None).expect("add");
                        cold.add_contribution(&file_contribution(path, after, true));
                        cold.add_contribution(&file_contribution(extra, added, true));
                    }
                    _ => {
                        tree.mark_deleted(extra);
                        cold.add_contribution(&file_contribution(path, after, true));
                    }
                }
                command(&cx, &args, &fs, None, &out, heap).expect("query with empty disk");
                io.script(|host| {
                    let output = &host.out;
                    let reply = core::str::from_utf8(&output[output_offset..]).expect("query JSON");
                    assert!(reply.contains(if turn == 0 { "u8" } else { "u16" }), "{reply}");
                    assert_eq!(reply.contains("extra.rs"), turn == 1, "{reply}");
                    output_offset = output.len();
                })
                .expect("simulated output");
                let now = tree.stats_snapshot();
                *counts = (
                    now.overlay_delta_hits - prior.overlay_delta_hits,
                    now.delta_items_drained - prior.delta_items_drained,
                );
                assert_eq!(*counts, if turn == 1 { (2, 2) } else { (1, 1) });
                assert_eq!(tree.workspace_lthash().to_bytes(), cold.to_bytes());
            }
            assert_eq!(io.with_sim(|sim| sim.bytes_read()), Some(0));
            assert_eq!(tree.stats_snapshot().disk_fallbacks, 0);
            counts
        }

        assert_eq!(run(8), run(128));
    }
}
