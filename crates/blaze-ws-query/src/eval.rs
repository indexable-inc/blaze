//! Query evaluator, lazy package-scope planner, and deterministic text / JSON / names formatters.

use core::alloc::Allocator;
use core::fmt;
use core::ops::ControlFlow;

use blaze_code_db::fm_index::{FmError, FmIndex, FmView};
use blaze_own::{DropWith, Erased, LinearGuard, String, Vec};

use crate::index::{
    CallerHit, FieldHit, ItemHit, PkgHit, SigHit, SourceFile, TestHit, WorkspaceGraph,
    path_matches_filter, scan_callers_in, scan_fields_in, scan_items_in, scan_sigs_in,
    scan_tests_in,
};
use crate::parser::QueryExpr;
use crate::search::{FmQueryStats, build_index};

/// Inputs supplied to [`evaluate`].
pub struct EvalContext<'a, G: Allocator> {
    pub graph: &'a WorkspaceGraph<G>,
    pub files: &'a [SourceFile<'a>],
    pub changed_files: &'a [&'a str],
}

/// Typed evaluation failure (Rule 3: no silent coercion or fallback).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalError {
    /// A set operator (`|`, `&`, `-`) combined incompatible result kinds.
    IncompatibleSetOp { op: &'static str, left: &'static str, right: &'static str },
    /// `deps(...)` or `rdeps(...)` received a non-package sub-expression.
    ExpectedPackageExpr { func: &'static str, got: &'static str },
    /// Building the source index or its candidate list failed.
    SourceIndex(FmError),
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalError::IncompatibleSetOp { op, left, right } => {
                write!(f, "cannot combine `{left}` {op} `{right}` in query")
            }
            EvalError::ExpectedPackageExpr { func, got } => {
                write!(f, "`{func}(...)` expects a package expression, got `{got}`")
            }
            EvalError::SourceIndex(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl core::error::Error for EvalError {}

/// Typed result of evaluating a [`QueryExpr`].
#[derive(Debug)]
pub enum QueryResult<A: Allocator> {
    Packages(Vec<PkgHit<A>, A>),
    Sigs(Vec<SigHit<A>, A>),
    Fields(Vec<FieldHit<A>, A>),
    Items(Vec<ItemHit<A>, A>),
    Callers(Vec<CallerHit<A>, A>),
    Tests(Vec<TestHit<A>, A>),
}

impl<A: Allocator> PartialEq for QueryResult<A> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (QueryResult::Packages(a), QueryResult::Packages(b)) => a.as_slice() == b.as_slice(),
            (QueryResult::Sigs(a), QueryResult::Sigs(b)) => a.as_slice() == b.as_slice(),
            (QueryResult::Fields(a), QueryResult::Fields(b)) => a.as_slice() == b.as_slice(),
            (QueryResult::Items(a), QueryResult::Items(b)) => a.as_slice() == b.as_slice(),
            (QueryResult::Callers(a), QueryResult::Callers(b)) => a.as_slice() == b.as_slice(),
            (QueryResult::Tests(a), QueryResult::Tests(b)) => a.as_slice() == b.as_slice(),
            _ => false,
        }
    }
}

impl<A: Allocator> Eq for QueryResult<A> {}

impl<A: Allocator> QueryResult<A> {
    pub const fn kind_name(&self) -> &'static str {
        match self {
            QueryResult::Packages(_) => "packages",
            QueryResult::Sigs(_) => "sigs",
            QueryResult::Fields(_) => "fields",
            QueryResult::Items(_) => "items",
            QueryResult::Callers(_) => "callers",
            QueryResult::Tests(_) => "tests",
        }
    }

    pub fn len(&self) -> usize {
        match self {
            QueryResult::Packages(v) => v.len(),
            QueryResult::Sigs(v) => v.len(),
            QueryResult::Fields(v) => v.len(),
            QueryResult::Items(v) => v.len(),
            QueryResult::Callers(v) => v.len(),
            QueryResult::Tests(v) => v.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Computes the exact subset of workspace package names whose `.rs` files must be loaded to
/// evaluate `expr` soundly.
///
/// - Returns `Some([])` when `!expr.needs_sources()`. Pure package-graph queries read zero
///   `.rs` files.
/// - Returns `Some(pkgs)` when `pkg(...)` / `deps(...)` / `rdeps(...)` / `changed()` constrains the
///   query via `&` (e.g. `sigs(Dir) & pkg(blaze-std)` or `tests(nondet) & deps(pkg(blaze-cli))`).
/// - Returns `None` when all workspace packages must be scanned.
pub fn required_packages_in<E: Allocator, G: Allocator, B: Allocator + Copy>(
    expr: &QueryExpr<E>,
    graph: &WorkspaceGraph<G>,
    changed_files: &[&str],
    alloc: B,
) -> Option<Vec<String<B>, B>> {
    if !expr.needs_sources() {
        return Some(Vec::new_in(alloc));
    }
    match expr {
        QueryExpr::Intersect(a, b) => {
            let left_pkgs = if !a.needs_sources() {
                eval_pkg_names_only(a, graph, changed_files, alloc)
            } else {
                required_packages_in(a, graph, changed_files, alloc)
            };
            let right_pkgs = if !b.needs_sources() {
                eval_pkg_names_only(b, graph, changed_files, alloc)
            } else {
                required_packages_in(b, graph, changed_files, alloc)
            };
            match (left_pkgs, right_pkgs) {
                (Some(la), Some(rb)) => {
                    Some(intersect_str_sets(la.as_slice(), rb.as_slice(), alloc))
                }
                (Some(only), None) | (None, Some(only)) => Some(only),
                (None, None) => None,
            }
        }
        QueryExpr::Union(a, b) => {
            let left_pkgs = if !a.needs_sources() {
                eval_pkg_names_only(a, graph, changed_files, alloc)
            } else {
                required_packages_in(a, graph, changed_files, alloc)
            };
            let right_pkgs = if !b.needs_sources() {
                eval_pkg_names_only(b, graph, changed_files, alloc)
            } else {
                required_packages_in(b, graph, changed_files, alloc)
            };
            match (left_pkgs, right_pkgs) {
                (Some(la), Some(rb)) => Some(union_str_sets(la.as_slice(), rb.as_slice(), alloc)),
                _ => None,
            }
        }
        QueryExpr::Diff(a, b) => {
            let left_pkgs = required_packages_in(a, graph, changed_files, alloc)?;
            if !b.needs_sources()
                && let Some(right_pkgs) = eval_pkg_names_only(b, graph, changed_files, alloc)
            {
                return Some(diff_str_sets(left_pkgs.as_slice(), right_pkgs.as_slice(), alloc));
            }
            Some(left_pkgs)
        }
        _ => None,
    }
}

fn eval_pkg_names_only<E: Allocator, G: Allocator, B: Allocator + Copy>(
    expr: &QueryExpr<E>,
    graph: &WorkspaceGraph<G>,
    changed_files: &[&str],
    alloc: B,
) -> Option<Vec<String<B>, B>> {
    let ctx = EvalContext { graph, files: &[], changed_files };
    match evaluate(expr, &ctx, alloc) {
        Ok(QueryResult::Packages(hits)) => {
            let mut names = Vec::with_capacity_in(hits.len(), alloc);
            for h in hits.as_slice() {
                names.push(String::from_str_in(h.name.as_str(), alloc));
            }
            Some(names)
        }
        _ => None,
    }
}

/// Evaluates `expr` over `ctx`, allocating all results in `alloc`.
pub fn evaluate<E: Allocator, G: Allocator, B: Allocator + Copy>(
    expr: &QueryExpr<E>,
    ctx: &EvalContext<'_, G>,
    alloc: B,
) -> Result<QueryResult<B>, EvalError> {
    evaluate_with_stats(expr, ctx, alloc).map(|(result, _)| result)
}

/// Evaluate in the CLI's source scope and report the work done by the FM index.
pub fn evaluate_with_stats<E: Allocator, G: Allocator, B: Allocator + Copy>(
    expr: &QueryExpr<E>,
    ctx: &EvalContext<'_, G>,
    alloc: B,
) -> Result<(QueryResult<B>, FmQueryStats), EvalError> {
    let erased = Erased::new(alloc);
    let handle = erased.handle();
    let index = if !ctx.files.is_empty() && needs_index(expr) {
        let index = with alloc = handle { build_index(ctx.files) }
            .map_err(EvalError::SourceIndex)?;
        Some(LinearGuard::new(index, |index: FmIndex| index.drop_with(handle)))
    } else {
        None
    };
    let view = index.as_ref().map(|index| index.view());
    let mut stats = FmQueryStats::default();
    let result = evaluate_inner(expr, ctx, alloc, view.as_ref(), &mut stats)?;
    Ok((result, stats))
}

fn needs_index<A: Allocator>(expr: &QueryExpr<A>) -> bool {
    match expr {
        QueryExpr::Union(a, b) | QueryExpr::Intersect(a, b) | QueryExpr::Diff(a, b) => {
            needs_index(a) || needs_index(b)
        }
        QueryExpr::Deps(inner) | QueryExpr::Rdeps(inner) => needs_index(inner),
        _ => anchor(expr).is_some(),
    }
}

fn anchor<A: Allocator>(expr: &QueryExpr<A>) -> Option<&str> {
    let pattern = match expr {
        QueryExpr::Sigs(target) => target.as_str(),
        QueryExpr::Fields(target) => {
            let target = target.as_str();
            target.split_once("::").map_or(target, |(_, owner)| owner)
        }
        QueryExpr::Item(target) => {
            let target = target.as_str();
            // The final component is source text for every qualified item form.
            target.rsplit("::").next().unwrap_or(target)
        }
        QueryExpr::Callers(ident) => return (!ident.is_empty()).then_some(ident.as_str()),
        _ => return None,
    };
    pattern.split(['*', '?']).filter(|part| !part.is_empty()).max_by_key(|part| part.len())
}

fn candidate_files<'a, E: Allocator, B: Allocator + Copy>(
    expr: &QueryExpr<E>,
    files: &[SourceFile<'a>],
    fm: Option<&FmView<'_>>,
    stats: &mut FmQueryStats,
    alloc: B,
) -> Result<Option<Vec<SourceFile<'a>, B>>, EvalError> {
    let (Some(fm), Some(anchor)) = (fm, anchor(expr)) else {
        return Ok(None);
    };
    let count = fm.count(anchor.as_bytes());
    stats.fm_index_hits += count as u64;
    let mut keep = Vec::try_with_capacity_in(files.len(), alloc)
        .map_err(|_| EvalError::SourceIndex(FmError::Allocation))?;
    keep.resize(files.len(), false);
    // A signature query can match a path or stem without any source match.
    if let QueryExpr::Sigs(pattern) = expr {
        for (&file, keep) in files.iter().zip(keep.as_mut_slice()) {
            *keep = path_matches_filter(pattern.as_str(), file.path);
        }
    }
    let mut remaining = keep.as_slice().iter().filter(|&&keep| !keep).count();
    if count != 0 && remaining != 0 {
        stats.patterns_located += 1;
        let flow = fm.for_each_match(anchor.as_bytes(), |hit| {
            let keep = &mut keep.as_mut_slice()[hit.file_id as usize];
            if !*keep {
                *keep = true;
                remaining -= 1;
            }
            if remaining == 0 { ControlFlow::Break(()) } else { ControlFlow::Continue(()) }
        });
        debug_assert_eq!(flow.is_break(), remaining == 0);
    }
    if remaining == 0 {
        return Ok(None);
    }
    let mut selected = Vec::try_with_capacity_in(files.len() - remaining, alloc)
        .map_err(|_| EvalError::SourceIndex(FmError::Allocation))?;
    selected.extend(
        files.iter().zip(keep.as_slice()).filter_map(|(&file, &keep)| keep.then_some(file)),
    );
    Ok(Some(selected))
}

fn evaluate_inner<E: Allocator, G: Allocator, B: Allocator + Copy>(
    expr: &QueryExpr<E>,
    ctx: &EvalContext<'_, G>,
    alloc: B,
    fm: Option<&FmView<'_>>,
    stats: &mut FmQueryStats,
) -> Result<QueryResult<B>, EvalError> {
    let selected = candidate_files(expr, ctx.files, fm, stats, alloc)?;
    let files = selected.as_ref().map_or(ctx.files, Vec::as_slice);
    match expr {
        QueryExpr::Pkg(pattern) => {
            let names = ctx.graph.matching_globs_in(pattern.as_str(), alloc);
            Ok(QueryResult::Packages(names_to_pkg_hits(names.as_slice(), ctx.graph, alloc)))
        }
        QueryExpr::Changed => {
            let names = ctx.graph.packages_for_changed_files_in(ctx.changed_files, alloc);
            Ok(QueryResult::Packages(names_to_pkg_hits(names.as_slice(), ctx.graph, alloc)))
        }
        QueryExpr::Deps(inner) => {
            let seed_res = evaluate_inner(inner, ctx, alloc, fm, stats)?;
            let QueryResult::Packages(seeds) = seed_res else {
                return Err(EvalError::ExpectedPackageExpr {
                    func: "deps",
                    got: seed_res.kind_name(),
                });
            };
            let mut seed_names = Vec::with_capacity_in(seeds.len(), alloc);
            for p in seeds.as_slice() {
                seed_names.push(p.name.as_str());
            }
            let dep_names = ctx.graph.transitive_deps_in(seed_names.as_slice(), alloc);
            Ok(QueryResult::Packages(names_to_pkg_hits(dep_names.as_slice(), ctx.graph, alloc)))
        }
        QueryExpr::Rdeps(inner) => {
            let seed_res = evaluate_inner(inner, ctx, alloc, fm, stats)?;
            let QueryResult::Packages(seeds) = seed_res else {
                return Err(EvalError::ExpectedPackageExpr {
                    func: "rdeps",
                    got: seed_res.kind_name(),
                });
            };
            let mut seed_names = Vec::with_capacity_in(seeds.len(), alloc);
            for p in seeds.as_slice() {
                seed_names.push(p.name.as_str());
            }
            let rdep_names = ctx.graph.transitive_rdeps_in(seed_names.as_slice(), alloc);
            Ok(QueryResult::Packages(names_to_pkg_hits(rdep_names.as_slice(), ctx.graph, alloc)))
        }
        QueryExpr::Sigs(target) => {
            Ok(QueryResult::Sigs(scan_sigs_in(files, target.as_str(), alloc)))
        }
        QueryExpr::Fields(target) => {
            Ok(QueryResult::Fields(scan_fields_in(files, target.as_str(), alloc)))
        }
        QueryExpr::Item(target) => {
            Ok(QueryResult::Items(scan_items_in(files, target.as_str(), alloc)))
        }
        QueryExpr::Callers(ident) => {
            Ok(QueryResult::Callers(scan_callers_in(files, ident.as_str(), alloc)))
        }
        QueryExpr::Tests(filter) => {
            Ok(QueryResult::Tests(scan_tests_in(ctx.files, *filter, alloc)))
        }
        QueryExpr::Union(a, b) => {
            let left = evaluate_inner(a, ctx, alloc, fm, stats)?;
            let right = evaluate_inner(b, ctx, alloc, fm, stats)?;
            apply_union(&left, &right, alloc)
        }
        QueryExpr::Intersect(a, b) => {
            let left = evaluate_inner(a, ctx, alloc, fm, stats)?;
            let right = evaluate_inner(b, ctx, alloc, fm, stats)?;
            apply_intersect(&left, &right, alloc)
        }
        QueryExpr::Diff(a, b) => {
            let left = evaluate_inner(a, ctx, alloc, fm, stats)?;
            let right = evaluate_inner(b, ctx, alloc, fm, stats)?;
            apply_diff(&left, &right, alloc)
        }
    }
}

fn names_to_pkg_hits<G: Allocator, B: Allocator + Copy>(
    names: &[String<B>],
    graph: &WorkspaceGraph<G>,
    alloc: B,
) -> Vec<PkgHit<B>, B> {
    let mut hits = Vec::with_capacity_in(names.len(), alloc);
    for name in names {
        if let Some(pkg) = graph.find(name.as_str()) {
            hits.push(PkgHit {
                name: String::from_str_in(pkg.name.as_str(), alloc),
                dir: String::from_str_in(pkg.dir.as_str(), alloc),
                dep_count: pkg.deps.len(),
            });
        }
    }
    hits.as_mut_slice().sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()));
    hits
}

// ---------------------------------------------------------------------------
// Set operations (same-kind algebra + cross-kind package scoping)
// ---------------------------------------------------------------------------

fn apply_union<A: Allocator + Copy>(
    left: &QueryResult<A>,
    right: &QueryResult<A>,
    alloc: A,
) -> Result<QueryResult<A>, EvalError> {
    match (left, right) {
        (QueryResult::Packages(a), QueryResult::Packages(b)) => {
            let mut out = Vec::with_capacity_in(a.len() + b.len(), alloc);
            for x in a.as_slice() {
                out.push(x.clone_in(alloc));
            }
            for y in b.as_slice() {
                if !out.as_slice().iter().any(|x| x.name.as_str() == y.name.as_str()) {
                    out.push(y.clone_in(alloc));
                }
            }
            out.as_mut_slice().sort_unstable_by(|x, y| x.name.as_str().cmp(y.name.as_str()));
            Ok(QueryResult::Packages(out))
        }
        (QueryResult::Sigs(a), QueryResult::Sigs(b)) => {
            let mut out = Vec::with_capacity_in(a.len() + b.len(), alloc);
            for x in a.as_slice() {
                out.push(x.clone_in(alloc));
            }
            for y in b.as_slice() {
                if !out.as_slice().iter().any(|x| sig_eq(x, y)) {
                    out.push(y.clone_in(alloc));
                }
            }
            out.as_mut_slice().sort_unstable_by(|x, y| {
                x.path
                    .as_str()
                    .cmp(y.path.as_str())
                    .then_with(|| x.line.cmp(&y.line))
                    .then_with(|| x.name.as_str().cmp(y.name.as_str()))
            });
            Ok(QueryResult::Sigs(out))
        }
        (QueryResult::Fields(a), QueryResult::Fields(b)) => {
            let mut out = Vec::with_capacity_in(a.len() + b.len(), alloc);
            for x in a.as_slice() {
                out.push(x.clone_in(alloc));
            }
            for y in b.as_slice() {
                if !out.as_slice().iter().any(|x| field_eq(x, y)) {
                    out.push(y.clone_in(alloc));
                }
            }
            out.as_mut_slice().sort_unstable_by(|x, y| {
                x.path
                    .as_str()
                    .cmp(y.path.as_str())
                    .then_with(|| x.line.cmp(&y.line))
                    .then_with(|| x.name.as_str().cmp(y.name.as_str()))
            });
            Ok(QueryResult::Fields(out))
        }
        (QueryResult::Items(a), QueryResult::Items(b)) => {
            let mut out = Vec::with_capacity_in(a.len() + b.len(), alloc);
            for x in a.as_slice() {
                out.push(x.clone_in(alloc));
            }
            for y in b.as_slice() {
                if !out.as_slice().iter().any(|x| item_eq(x, y)) {
                    out.push(y.clone_in(alloc));
                }
            }
            out.as_mut_slice().sort_unstable_by(|x, y| {
                x.path
                    .as_str()
                    .cmp(y.path.as_str())
                    .then_with(|| x.start_line.cmp(&y.start_line))
                    .then_with(|| x.name.as_str().cmp(y.name.as_str()))
            });
            Ok(QueryResult::Items(out))
        }
        (QueryResult::Callers(a), QueryResult::Callers(b)) => {
            let mut out = Vec::with_capacity_in(a.len() + b.len(), alloc);
            for x in a.as_slice() {
                out.push(x.clone_in(alloc));
            }
            for y in b.as_slice() {
                if !out.as_slice().iter().any(|x| caller_eq(x, y)) {
                    out.push(y.clone_in(alloc));
                }
            }
            out.as_mut_slice().sort_unstable_by(|x, y| {
                x.path.as_str().cmp(y.path.as_str()).then_with(|| x.line.cmp(&y.line))
            });
            Ok(QueryResult::Callers(out))
        }
        (QueryResult::Tests(a), QueryResult::Tests(b)) => {
            let mut out = Vec::with_capacity_in(a.len() + b.len(), alloc);
            for x in a.as_slice() {
                out.push(x.clone_in(alloc));
            }
            for y in b.as_slice() {
                if !out.as_slice().iter().any(|x| test_eq(x, y)) {
                    out.push(y.clone_in(alloc));
                }
            }
            out.as_mut_slice().sort_unstable_by(|x, y| {
                x.path
                    .as_str()
                    .cmp(y.path.as_str())
                    .then_with(|| x.line.cmp(&y.line))
                    .then_with(|| x.name.as_str().cmp(y.name.as_str()))
            });
            Ok(QueryResult::Tests(out))
        }
        _ => Err(EvalError::IncompatibleSetOp {
            op: "|",
            left: left.kind_name(),
            right: right.kind_name(),
        }),
    }
}

fn apply_intersect<A: Allocator + Copy>(
    left: &QueryResult<A>,
    right: &QueryResult<A>,
    alloc: A,
) -> Result<QueryResult<A>, EvalError> {
    match (left, right) {
        (QueryResult::Packages(a), QueryResult::Packages(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if b.as_slice().iter().any(|y| y.name.as_str() == x.name.as_str()) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Packages(out))
        }
        (QueryResult::Sigs(a), QueryResult::Sigs(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if b.as_slice().iter().any(|y| sig_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Sigs(out))
        }
        (QueryResult::Fields(a), QueryResult::Fields(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if b.as_slice().iter().any(|y| field_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Fields(out))
        }
        (QueryResult::Items(a), QueryResult::Items(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if b.as_slice().iter().any(|y| item_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Items(out))
        }
        (QueryResult::Callers(a), QueryResult::Callers(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if b.as_slice().iter().any(|y| caller_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Callers(out))
        }
        (QueryResult::Tests(a), QueryResult::Tests(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if b.as_slice().iter().any(|y| test_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Tests(out))
        }
        // Cross-kind package scoping: `sigs(Dir) & pkg(blaze-std)` or `pkg(blaze-std) & sigs(Dir)`.
        (other, QueryResult::Packages(pkgs)) | (QueryResult::Packages(pkgs), other) => {
            Ok(filter_by_packages(other, pkgs.as_slice(), true, alloc))
        }
        _ => Err(EvalError::IncompatibleSetOp {
            op: "&",
            left: left.kind_name(),
            right: right.kind_name(),
        }),
    }
}

fn apply_diff<A: Allocator + Copy>(
    left: &QueryResult<A>,
    right: &QueryResult<A>,
    alloc: A,
) -> Result<QueryResult<A>, EvalError> {
    match (left, right) {
        (QueryResult::Packages(a), QueryResult::Packages(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if !b.as_slice().iter().any(|y| y.name.as_str() == x.name.as_str()) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Packages(out))
        }
        (QueryResult::Sigs(a), QueryResult::Sigs(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if !b.as_slice().iter().any(|y| sig_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Sigs(out))
        }
        (QueryResult::Fields(a), QueryResult::Fields(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if !b.as_slice().iter().any(|y| field_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Fields(out))
        }
        (QueryResult::Items(a), QueryResult::Items(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if !b.as_slice().iter().any(|y| item_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Items(out))
        }
        (QueryResult::Callers(a), QueryResult::Callers(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if !b.as_slice().iter().any(|y| caller_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Callers(out))
        }
        (QueryResult::Tests(a), QueryResult::Tests(b)) => {
            let mut out = Vec::new_in(alloc);
            for x in a.as_slice() {
                if !b.as_slice().iter().any(|y| test_eq(x, y)) {
                    out.push(x.clone_in(alloc));
                }
            }
            Ok(QueryResult::Tests(out))
        }
        // Cross-kind package exclusion: `tests(nondet) - pkg(blaze-cli)`.
        (other, QueryResult::Packages(pkgs)) => {
            Ok(filter_by_packages(other, pkgs.as_slice(), false, alloc))
        }
        _ => Err(EvalError::IncompatibleSetOp {
            op: "-",
            left: left.kind_name(),
            right: right.kind_name(),
        }),
    }
}

fn filter_by_packages<A: Allocator + Copy>(
    result: &QueryResult<A>,
    pkgs: &[PkgHit<A>],
    keep_matching: bool,
    alloc: A,
) -> QueryResult<A> {
    let has_pkg = |krate: &str| pkgs.iter().any(|p| p.name.as_str() == krate);
    match result {
        QueryResult::Sigs(items) => {
            let mut out = Vec::new_in(alloc);
            for x in items.as_slice() {
                if has_pkg(x.krate.as_str()) == keep_matching {
                    out.push(x.clone_in(alloc));
                }
            }
            QueryResult::Sigs(out)
        }
        QueryResult::Fields(items) => {
            let mut out = Vec::new_in(alloc);
            for x in items.as_slice() {
                if has_pkg(x.krate.as_str()) == keep_matching {
                    out.push(x.clone_in(alloc));
                }
            }
            QueryResult::Fields(out)
        }
        QueryResult::Items(items) => {
            let mut out = Vec::new_in(alloc);
            for x in items.as_slice() {
                if has_pkg(x.krate.as_str()) == keep_matching {
                    out.push(x.clone_in(alloc));
                }
            }
            QueryResult::Items(out)
        }
        QueryResult::Callers(items) => {
            let mut out = Vec::new_in(alloc);
            for x in items.as_slice() {
                if has_pkg(x.krate.as_str()) == keep_matching {
                    out.push(x.clone_in(alloc));
                }
            }
            QueryResult::Callers(out)
        }
        QueryResult::Tests(items) => {
            let mut out = Vec::new_in(alloc);
            for x in items.as_slice() {
                if has_pkg(x.krate.as_str()) == keep_matching {
                    out.push(x.clone_in(alloc));
                }
            }
            QueryResult::Tests(out)
        }
        QueryResult::Packages(items) => {
            let mut out = Vec::new_in(alloc);
            for x in items.as_slice() {
                if has_pkg(x.name.as_str()) == keep_matching {
                    out.push(x.clone_in(alloc));
                }
            }
            QueryResult::Packages(out)
        }
    }
}

fn sig_eq<A: Allocator>(a: &SigHit<A>, b: &SigHit<A>) -> bool {
    a.path.as_str() == b.path.as_str() && a.line == b.line && a.name.as_str() == b.name.as_str()
}

fn field_eq<A: Allocator>(a: &FieldHit<A>, b: &FieldHit<A>) -> bool {
    a.path.as_str() == b.path.as_str()
        && a.line == b.line
        && a.owner.as_str() == b.owner.as_str()
        && a.name.as_str() == b.name.as_str()
}

fn item_eq<A: Allocator>(a: &ItemHit<A>, b: &ItemHit<A>) -> bool {
    a.path.as_str() == b.path.as_str()
        && a.start_line == b.start_line
        && a.name.as_str() == b.name.as_str()
}

fn caller_eq<A: Allocator>(a: &CallerHit<A>, b: &CallerHit<A>) -> bool {
    a.path.as_str() == b.path.as_str() && a.line == b.line
}

fn test_eq<A: Allocator>(a: &TestHit<A>, b: &TestHit<A>) -> bool {
    a.path.as_str() == b.path.as_str() && a.line == b.line && a.name.as_str() == b.name.as_str()
}

fn intersect_str_sets<B: Allocator + Copy>(
    a: &[String<B>],
    b: &[String<B>],
    alloc: B,
) -> Vec<String<B>, B> {
    let mut out: Vec<String<B>, B> = Vec::new_in(alloc);
    for x in a {
        if b.iter().any(|y| y.as_str() == x.as_str())
            && !out.as_slice().iter().any(|z| z.as_str() == x.as_str())
        {
            out.push(String::from_str_in(x.as_str(), alloc));
        }
    }
    out.as_mut_slice().sort_unstable_by(|x, y| x.as_str().cmp(y.as_str()));
    out
}

fn union_str_sets<B: Allocator + Copy>(
    a: &[String<B>],
    b: &[String<B>],
    alloc: B,
) -> Vec<String<B>, B> {
    let mut out: Vec<String<B>, B> = Vec::with_capacity_in(a.len() + b.len(), alloc);
    for x in a {
        if !out.as_slice().iter().any(|z| z.as_str() == x.as_str()) {
            out.push(String::from_str_in(x.as_str(), alloc));
        }
    }
    for y in b {
        if !out.as_slice().iter().any(|z| z.as_str() == y.as_str()) {
            out.push(String::from_str_in(y.as_str(), alloc));
        }
    }
    out.as_mut_slice().sort_unstable_by(|x, y| x.as_str().cmp(y.as_str()));
    out
}

fn diff_str_sets<B: Allocator + Copy>(
    a: &[String<B>],
    b: &[String<B>],
    alloc: B,
) -> Vec<String<B>, B> {
    let mut out = Vec::new_in(alloc);
    for x in a {
        if !b.iter().any(|y| y.as_str() == x.as_str()) {
            out.push(String::from_str_in(x.as_str(), alloc));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Formatters: compact text, strict JSON, and one-name-per-line
// ---------------------------------------------------------------------------

/// Compact, scannable LLM-first text formatter (`file:line  pub fn foo(...) -> ...`).
pub fn format_text_into<A: Allocator>(
    result: &QueryResult<A>,
    limit: Option<usize>,
    out: &mut impl fmt::Write,
) -> fmt::Result {
    let total = result.len();
    let shown = limit.map_or(total, |n| n.min(total));

    match result {
        QueryResult::Packages(hits) => {
            for p in &hits.as_slice()[..shown] {
                let dir_display = if p.dir.is_empty() { "." } else { p.dir.as_str() };
                writeln!(out, "{}  {}  ({} deps)", p.name.as_str(), dir_display, p.dep_count)?;
            }
        }
        QueryResult::Sigs(hits) => {
            for s in &hits.as_slice()[..shown] {
                write!(out, "{}:{}  {}", s.path.as_str(), s.line, s.signature.as_str())?;
                if !s.doc.is_empty() {
                    write!(out, "  // {}", s.doc.as_str())?;
                }
                writeln!(out)?;
            }
        }
        QueryResult::Fields(hits) => {
            for f in &hits.as_slice()[..shown] {
                if f.owner_kind == "enum" {
                    write!(
                        out,
                        "{}:{}  {}::{}",
                        f.path.as_str(),
                        f.line,
                        f.owner.as_str(),
                        f.name.as_str()
                    )?;
                    if !f.ty.is_empty() {
                        if !f.ty.as_str().starts_with('(') {
                            out.write_char(' ')?;
                        }
                        out.write_str(f.ty.as_str())?;
                    }
                } else {
                    write!(out, "{}:{}  ", f.path.as_str(), f.line)?;
                    if !f.vis.is_empty() {
                        write!(out, "{} ", f.vis.as_str())?;
                    }
                    write!(out, "{}.{}: {}", f.owner.as_str(), f.name.as_str(), f.ty.as_str())?;
                }
                if !f.doc.is_empty() {
                    write!(out, "  // {}", f.doc.as_str())?;
                }
                writeln!(out)?;
            }
        }
        QueryResult::Items(hits) => {
            for it in &hits.as_slice()[..shown] {
                write!(
                    out,
                    "--- {}:{}-{} ({} ",
                    it.path.as_str(),
                    it.start_line,
                    it.end_line,
                    it.kind
                )?;
                if !it.owner.is_empty() {
                    write!(out, "{}::", it.owner.as_str())?;
                }
                writeln!(out, "{}) ---", it.name.as_str())?;
                writeln!(out, "{}", it.source.as_str())?;
            }
        }
        QueryResult::Callers(hits) => {
            for c in &hits.as_slice()[..shown] {
                writeln!(
                    out,
                    "{}:{}  [{}]  {}",
                    c.path.as_str(),
                    c.line,
                    c.enclosing.as_str(),
                    c.snippet.as_str()
                )?;
            }
        }
        QueryResult::Tests(hits) => {
            for t in &hits.as_slice()[..shown] {
                write!(
                    out,
                    "{}:{}  [{}]  {}",
                    t.path.as_str(),
                    t.line,
                    t.kind.as_str(),
                    t.name.as_str()
                )?;
                if !t.reason.is_empty() {
                    write!(out, "  ({})", t.reason.as_str())?;
                }
                writeln!(out)?;
            }
        }
    }

    if shown < total {
        writeln!(out, "... ({shown}/{total} shown; pass --limit {total} for all)")?;
    }
    Ok(())
}

/// Strict deterministic JSON formatter (no external `serde`, proper RFC 8259 string escaping).
pub fn format_json_into<A: Allocator>(
    result: &QueryResult<A>,
    limit: Option<usize>,
    out: &mut impl fmt::Write,
) -> fmt::Result {
    let total = result.len();
    let shown = limit.map_or(total, |n| n.min(total));

    write!(out, "{{\"kind\":")?;
    write_json_str(result.kind_name(), out)?;
    write!(out, ",\"total\":{total},\"shown\":{shown},\"results\":[")?;

    match result {
        QueryResult::Packages(hits) => {
            for (idx, p) in hits.as_slice()[..shown].iter().enumerate() {
                if idx > 0 {
                    out.write_char(',')?;
                }
                out.write_str("{\"name\":")?;
                write_json_str(p.name.as_str(), out)?;
                out.write_str(",\"dir\":")?;
                write_json_str(p.dir.as_str(), out)?;
                write!(out, ",\"dep_count\":{}}}", p.dep_count)?;
            }
        }
        QueryResult::Sigs(hits) => {
            for (idx, s) in hits.as_slice()[..shown].iter().enumerate() {
                if idx > 0 {
                    out.write_char(',')?;
                }
                out.write_str("{\"crate\":")?;
                write_json_str(s.krate.as_str(), out)?;
                out.write_str(",\"path\":")?;
                write_json_str(s.path.as_str(), out)?;
                write!(out, ",\"line\":{},\"owner\":", s.line)?;
                write_json_str(s.owner.as_str(), out)?;
                out.write_str(",\"name\":")?;
                write_json_str(s.name.as_str(), out)?;
                out.write_str(",\"signature\":")?;
                write_json_str(s.signature.as_str(), out)?;
                out.write_str(",\"doc\":")?;
                write_json_str(s.doc.as_str(), out)?;
                out.write_char('}')?;
            }
        }
        QueryResult::Fields(hits) => {
            for (idx, f) in hits.as_slice()[..shown].iter().enumerate() {
                if idx > 0 {
                    out.write_char(',')?;
                }
                out.write_str("{\"crate\":")?;
                write_json_str(f.krate.as_str(), out)?;
                out.write_str(",\"path\":")?;
                write_json_str(f.path.as_str(), out)?;
                write!(out, ",\"line\":{},\"owner\":", f.line)?;
                write_json_str(f.owner.as_str(), out)?;
                out.write_str(",\"owner_kind\":")?;
                write_json_str(f.owner_kind, out)?;
                out.write_str(",\"name\":")?;
                write_json_str(f.name.as_str(), out)?;
                out.write_str(",\"type\":")?;
                write_json_str(f.ty.as_str(), out)?;
                out.write_str(",\"vis\":")?;
                write_json_str(f.vis.as_str(), out)?;
                out.write_str(",\"doc\":")?;
                write_json_str(f.doc.as_str(), out)?;
                out.write_char('}')?;
            }
        }
        QueryResult::Items(hits) => {
            for (idx, it) in hits.as_slice()[..shown].iter().enumerate() {
                if idx > 0 {
                    out.write_char(',')?;
                }
                out.write_str("{\"crate\":")?;
                write_json_str(it.krate.as_str(), out)?;
                out.write_str(",\"path\":")?;
                write_json_str(it.path.as_str(), out)?;
                out.write_str(",\"kind\":")?;
                write_json_str(it.kind, out)?;
                out.write_str(",\"owner\":")?;
                write_json_str(it.owner.as_str(), out)?;
                out.write_str(",\"name\":")?;
                write_json_str(it.name.as_str(), out)?;
                write!(
                    out,
                    ",\"start_line\":{},\"end_line\":{},\"source\":",
                    it.start_line, it.end_line
                )?;
                write_json_str(it.source.as_str(), out)?;
                out.write_char('}')?;
            }
        }
        QueryResult::Callers(hits) => {
            for (idx, c) in hits.as_slice()[..shown].iter().enumerate() {
                if idx > 0 {
                    out.write_char(',')?;
                }
                out.write_str("{\"crate\":")?;
                write_json_str(c.krate.as_str(), out)?;
                out.write_str(",\"path\":")?;
                write_json_str(c.path.as_str(), out)?;
                write!(out, ",\"line\":{},\"enclosing\":", c.line)?;
                write_json_str(c.enclosing.as_str(), out)?;
                out.write_str(",\"snippet\":")?;
                write_json_str(c.snippet.as_str(), out)?;
                out.write_char('}')?;
            }
        }
        QueryResult::Tests(hits) => {
            for (idx, t) in hits.as_slice()[..shown].iter().enumerate() {
                if idx > 0 {
                    out.write_char(',')?;
                }
                out.write_str("{\"crate\":")?;
                write_json_str(t.krate.as_str(), out)?;
                out.write_str(",\"path\":")?;
                write_json_str(t.path.as_str(), out)?;
                write!(out, ",\"line\":{},\"name\":", t.line)?;
                write_json_str(t.name.as_str(), out)?;
                out.write_str(",\"kind\":")?;
                write_json_str(t.kind.as_str(), out)?;
                out.write_str(",\"reason\":")?;
                write_json_str(t.reason.as_str(), out)?;
                out.write_char('}')?;
            }
        }
    }

    writeln!(out, "]}}")
}

/// One identifier/name per line for shell piping (e.g. `blaze query 'deps(pkg(a))' --names`).
pub fn format_names_into<A: Allocator>(
    result: &QueryResult<A>,
    limit: Option<usize>,
    out: &mut impl fmt::Write,
) -> fmt::Result {
    let total = result.len();
    let shown = limit.map_or(total, |n| n.min(total));

    match result {
        QueryResult::Packages(hits) => {
            for p in &hits.as_slice()[..shown] {
                writeln!(out, "{}", p.name.as_str())?;
            }
        }
        QueryResult::Sigs(hits) => {
            for s in &hits.as_slice()[..shown] {
                if s.owner.is_empty() {
                    writeln!(out, "{}", s.name.as_str())?;
                } else {
                    writeln!(out, "{}::{}", s.owner.as_str(), s.name.as_str())?;
                }
            }
        }
        QueryResult::Fields(hits) => {
            for f in &hits.as_slice()[..shown] {
                writeln!(out, "{}::{}", f.owner.as_str(), f.name.as_str())?;
            }
        }
        QueryResult::Items(hits) => {
            for it in &hits.as_slice()[..shown] {
                if it.owner.is_empty() {
                    writeln!(out, "{}", it.name.as_str())?;
                } else {
                    writeln!(out, "{}::{}", it.owner.as_str(), it.name.as_str())?;
                }
            }
        }
        QueryResult::Callers(hits) => {
            for c in &hits.as_slice()[..shown] {
                writeln!(out, "{}:{}", c.path.as_str(), c.line)?;
            }
        }
        QueryResult::Tests(hits) => {
            for t in &hits.as_slice()[..shown] {
                writeln!(out, "{}", t.name.as_str())?;
            }
        }
    }
    Ok(())
}

fn write_json_str(s: &str, out: &mut impl fmt::Write) -> fmt::Result {
    out.write_char('"')?;
    for ch in s.chars() {
        match ch {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            '\u{08}' => out.write_str("\\b")?,
            '\u{0C}' => out.write_str("\\f")?,
            '\n' => out.write_str("\\n")?,
            '\r' => out.write_str("\\r")?,
            '\t' => out.write_str("\\t")?,
            c if (c as u32) < 0x20 => write!(out, "\\u{:04x}", c as u32)?,
            c => out.write_char(c)?,
        }
    }
    out.write_char('"')
}
