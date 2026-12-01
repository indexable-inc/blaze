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
    format_names_into, format_text_into, parse_query,
};
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::entry::Status;
use bstd::fs::{Dir, EntryKind, Fs, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;
use crate::pkg_selector::{detect_changed_files, load_workspace_graph, read_utf8_bounded};

/// Maximum `.rs` files loaded across a single query (Rule 18).
const MAX_FILES: usize = 4096;

/// Maximum combined bytes of `.rs` source loaded across a single query (64 MiB, Rule 18).
const MAX_TOTAL_BYTES: usize = 64 * 1024 * 1024;

/// Maximum bytes read from a single `.rs` file into the reusable frame read buffer.
const MAX_SINGLE_FILE_BYTES: usize = 8 * 1024 * 1024;

/// Maximum directory nesting depth visited during source walks (Rule 18).
const MAX_WALK_DEPTH: usize = 32;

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
        return Err(CliError::Usage(
            "`blaze query`: pass either `--json` or `--names`, not both",
        ));
    }

    let limit = parsed
        .opt_parse::<usize>("limit")
        .map_err(crate::parse_error_to_cli)?;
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

    let root = fs.root();
    let mut read_buf = Bytes::new_in(frame, "blaze query read");
    let graph = load_workspace_graph(cx, &root, &mut read_buf, heap_alloc)?;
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
        for pkg in graph.packages.as_slice() {
            if !should_scan(pkg.name.as_str()) {
                continue;
            }
            if loaded_files.len() >= MAX_FILES || total_bytes >= MAX_TOTAL_BYTES {
                break;
            }
            walk_package_sources(
                cx,
                &root,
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

    if !rendered.is_empty() {
        out.write_all(cx, rendered.as_bytes())?;
    }
    Ok(Status::OK)
}

// ---------------------------------------------------------------------------
// Bounded iterative `.rs` walker per package (skips `target/` and `.blaze/`)
// ---------------------------------------------------------------------------

fn should_skip_dir(name: &str) -> bool {
    matches!(name, "target" | ".blaze" | ".git" | "node_modules")
}

fn walk_package_sources(
    cx: &Cx,
    root: &Dir<ReadWrite>,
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
                    let file_rel = join_rel(cur_dir.as_str(), name, alloc);
                    let remaining = MAX_TOTAL_BYTES.saturating_sub(*total_bytes);
                    let cap = remaining.min(MAX_SINGLE_FILE_BYTES);
                    if cap == 0 {
                        break;
                    }
                    if let Some(text) = read_utf8_bounded(
                        cx,
                        root,
                        file_rel.as_str(),
                        cap,
                        read_buf,
                        alloc,
                        Ignore::SourceWalkIo,
                    ) {
                        *total_bytes = total_bytes.saturating_add(text.len());
                        out.push(LoadedFile {
                            krate: OwnString::from_str_in(pkg_name, alloc),
                            path: file_rel,
                            text,
                        });
                    }
                }
                _ => {}
            }
        }
    }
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
