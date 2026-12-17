//! Lossless manifest (`Cargo.toml`) and Rust AST (`syntax`) rewriter.
//!
//! Every Rust source edit is computed from exact `syntax::TextRange` byte spans, validated to be
//! non-overlapping, and emitted in source order so untouched code, comments, and formatting are
//! preserved byte-for-byte. Manifest edits use validated byte spans from `blaze_toml::Document`.
//!
//! Features:
//! - Grouped `use std::{...}` splitting into `core::{...}`, `bstd::{...}`, and remaining `std::{...}`.
//! - Capability vector rewriting (`bstd::cap::Vec`) and explicit allocator rewriting
//!   (`String::new_in`, `format_in!`, `Map::new(MapOpts { .. })`) with automatic `alloc: bstd::mem::Alloc<'_>`
//!   parameter threading on non-trait functions.
//! - Direct capability rewriting (`Instant::now()` -> `clock.now()`, `env::var("K")` ->
//!   `env.get(&bstd::var!("K"))`) with automatic narrowed capability parameter threading.
//! - Automatic disambiguation of colliding state-machine names across files of one crate.
//! - Graduation of eligible libraries to `#![no_std]` and `#![forbid(unsafe_code)]`.

mod capabilities;
mod edits;
mod manifest;
mod rules;
mod types;

pub use edits::{SpanEdit, apply_span_edits};
pub(crate) use edits::try_apply_span_edits;
pub use manifest::rewrite_manifest;
pub(crate) use manifest::toml_string;
pub use rules::{insert_no_std_header, map_std_leaf_no_std_core, rewrite_rust_no_std_core};
pub use types::{StructAllocStats, rewrite_return_type_with_alloc, rewrite_struct_alloc_fields_into};

use capabilities::propagate_and_rewrite_workspace_capabilities;
use manifest::protected_packages;
use rules::rewrite_rust_source_expressions;
pub(crate) use rules::migration_shadows;

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec::Vec,
};

use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec as CapVec};
use syntax::{AstNode, AstToken, Edition, SourceFile, SyntaxKind, ast::{self, HasName}};

use crate::{
    analyze::{CrateAnalysis, DepSection, WorkspaceAnalysis, WorkspaceSnapshot},
    catalog::{BstdFeature, lookup_crate},
    questions::{AllocStrategy, CInteropChoice, ComptimeChoice, Decisions, DepChoice, SmLiftMode},
    sm_compiler::{
        SmAllocMode, SmRefusal, SmRefusalKind, compile_file_functions_opts, compile_struct_sm, generate_blaze_c_toml_section,
        generate_c_interop_scaffold, generate_comptime_scaffold, to_pascal_case, write_newtypes_scaffold,
    },
};

/// A file whose state-machine candidates were left as written: `refusal` names the function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefusedLift {
    pub file: String,
    pub refusal: SmRefusal,
}

/// Per-crate conversion summary.
#[derive(Debug, Clone)]
pub struct CrateConversionSummary {
    pub crate_name: String,
    pub external_deps_before: usize,
    pub external_deps_after: usize,
    pub removed_deps: Vec<String>,
    pub kept_deps: Vec<String>,
    pub added_bstd: bool,
    pub bstd_features: Vec<String>,
    pub added_blaze_crates: Vec<String>,
    pub ast_edits_applied: usize,
    pub lifted_machines: Vec<String>,
    /// Files whose candidates were not lifted, each with the function that refused.
    pub refused_lifts: Vec<RefusedLift>,
    pub refactored_structs: Vec<String>,
    pub comptime_scaffold_generated: bool,
    pub c_interop_scaffold_generated: bool,
    pub newtype_scaffold_generated: bool,
    pub graduated_no_std: bool,
}

/// Output of converting a workspace (pure sans-IO: caller writes `files` to disk).
#[derive(Debug, Clone, Default)]
pub struct ConversionResult {
    pub files: BTreeMap<String, String>,
    pub crate_summaries: Vec<CrateConversionSummary>,
    pub crates_at_zero_before: usize,
    pub crates_at_zero_after: usize,
    pub total_external_edges_before: usize,
    pub total_external_edges_after: usize,
    pub total_lifted_machines: usize,
    pub total_refactored_structs: usize,
    pub total_parameterized_structs: usize,
    pub total_cross_crate_call_rewrites: usize,
    pub total_comptime_scaffolds: usize,
    pub total_c_interop_scaffolds: usize,
    pub total_newtype_scaffolds: usize,
}

/// One workspace Rust source file buffered for whole-workspace Pass B propagation.
struct WorkspaceFile {
    summary_idx: usize,
    crate_ident: String,
    path: String,
    src: String,
}

/// Convert the whole workspace (or only crates matching `only_crates`) using `decisions`.
/// Unsupported policies leave the snapshot untouched with no converted crates.
/// Call [`Decisions::validate_conversion`] to obtain the policy diagnostic.
/// Manifest and source staging use the supplied scratch grant. Refused growth
/// returns its allocation cause before any output is published.
pub fn convert_workspace(
    snapshot: &WorkspaceSnapshot,
    analysis: &WorkspaceAnalysis,
    decisions: &Decisions,
    only_crates: Option<&BTreeSet<String>>,
    alloc: Alloc<'_>,
) -> Result<ConversionResult, blaze_own::AllocFailure> {
    let unchanged = || ConversionResult { files: snapshot.files.clone(), ..ConversionResult::default() };
    if decisions.validate_conversion().is_err() {
        return Ok(unchanged());
    }
    let mut out_files = snapshot.files.clone();
    let mut crate_summaries = Vec::new();
    let mut manifests = LinearGuard::new(CapVec::new(), |v: CapVec<&CrateAnalysis>| v.drop_with(alloc));
    let mut crates_at_zero_before = 0usize;
    let mut crates_at_zero_after = 0usize;
    let mut total_external_edges_before = 0usize;
    let mut total_external_edges_after = 0usize;
    let mut total_lifted_machines = 0usize;
    let mut total_refactored_structs = 0usize;
    let mut total_comptime_scaffolds = 0usize;
    let mut total_c_interop_scaffolds = 0usize;
    let mut total_newtype_scaffolds = 0usize;

    let mut ws_files = LinearGuard::new(CapVec::new(), |v: CapVec<WorkspaceFile>| v.drop_with(alloc));
    for krate in &analysis.crates {
        if let Some(filter) = only_crates {
            if !filter.contains(&krate.name) {
                continue;
            }
        }
        let summary_idx = crate_summaries.len();
        with alloc = alloc { manifests.try_push(krate).map_err(|failure| failure.why)?; }
        let Some(summary) = convert_one_crate(krate, decisions, &mut out_files, alloc)? else {
            return Ok(unchanged());
        };
        let crate_ident = krate.name.replace('-', "_");
        for rs_path in &krate.rs_files {
            if is_build_script(krate, rs_path) {
                continue;
            }
            if let Some(src) = out_files.get(rs_path).cloned() {
                let file = WorkspaceFile {
                    summary_idx,
                    crate_ident: crate_ident.clone(),
                    path: rs_path.clone(),
                    src,
                };
                with alloc = alloc { ws_files.try_push(file).map_err(|failure| failure.why)?; }
            }
        }
        if summary.external_deps_before == 0 {
            crates_at_zero_before = crates_at_zero_before.saturating_add(1);
        }
        if summary.external_deps_after == 0 {
            crates_at_zero_after = crates_at_zero_after.saturating_add(1);
        }
        total_external_edges_before = total_external_edges_before.saturating_add(summary.external_deps_before);
        total_external_edges_after = total_external_edges_after.saturating_add(summary.external_deps_after);
        total_lifted_machines = total_lifted_machines.saturating_add(summary.lifted_machines.len());
        total_refactored_structs = total_refactored_structs.saturating_add(summary.refactored_structs.len());
        if summary.comptime_scaffold_generated {
            total_comptime_scaffolds = total_comptime_scaffolds.saturating_add(1);
        }
        if summary.c_interop_scaffold_generated {
            total_c_interop_scaffolds = total_c_interop_scaffolds.saturating_add(1);
        }
        if summary.newtype_scaffold_generated {
            total_newtype_scaffolds = total_newtype_scaffolds.saturating_add(1);
        }
        crate_summaries.push(summary);
    }

    // SOTA 2: parameterize plain owned-heap structs with `<'a>` and explicit `bstd::mem::Alloc<'a>`
    // fields + update matching `impl<'a>` blocks when enabled.
    let alloc_strategy = decisions.alloc_strategy();
    let mut total_parameterized_structs = 0usize;
    let mut late_bstd = BTreeSet::new();
    if alloc_strategy == AllocStrategy::ExplicitAllocHandle && decisions.parameterize_struct_fields() {
        for wf in ws_files.as_mut_slice() {
            let mut updated = String::new();
            let stats = rewrite_struct_alloc_fields_into(&wf.src, &mut updated);
            if stats.structs_changed > 0 {
                if parsed_source(&updated).is_none() {
                    return Ok(unchanged());
                }
                late_bstd.insert(wf.summary_idx);
                wf.src = updated;
                total_parameterized_structs = total_parameterized_structs.saturating_add(stats.structs_changed);
                if let Some(summary) = crate_summaries.get_mut(wf.summary_idx) {
                    summary.ast_edits_applied = summary.ast_edits_applied.saturating_add(stats.edits_applied);
                }
            }
        }
    }

    // SOTA 1 (Pass B): whole-workspace cross-crate call-graph fixpoint threading `alloc` / `cx` /
    // `clock` / `env` / `rng`, explicit allocator lifetimes & return types, and intra- + cross-crate
    // call-site argument forwarding.
    let Some(total_cross_crate_call_rewrites) = propagate_and_rewrite_workspace_capabilities(
        ws_files.as_mut_slice(),
        alloc_strategy,
        &mut |summary_idx, edits, needs_std_bridge| {
            if edits != 0 {
                late_bstd.insert(summary_idx);
            }
            if let Some(summary) = crate_summaries.get_mut(summary_idx) {
                summary.ast_edits_applied = summary.ast_edits_applied.saturating_add(edits);
                if needs_std_bridge && !summary.bstd_features.iter().any(|name| name == "std-bridge") {
                    summary.bstd_features.push("std-bridge".to_owned());
                    summary.bstd_features.sort();
                }
            }
        },
    ) else {
        return Ok(unchanged());
    };
    // Only the final signatures tell us which files still need the std prelude.
    ws_files.reverse();
    while let Some(wf) = ws_files.pop() {
        let Some(root) = parsed_source(&wf.src) else {
            return Ok(unchanged());
        };
        if modern_source_issue(&root).is_some() {
            return Ok(unchanged());
        }
        if let Some(summary) = crate_summaries.get_mut(wf.summary_idx) {
            summary.graduated_no_std &= !needs_std_prelude(&root);
        }
        out_files.insert(wf.path, wf.src);
    }
    for (summary, krate) in crate_summaries.iter_mut().zip(manifests.as_slice()) {
        if !summary.graduated_no_std {
            continue;
        }
        let path = if krate.dir.is_empty() { "src/lib.rs".to_owned() } else { format!("{}/src/lib.rs", krate.dir) };
        summary.graduated_no_std = false;
        if let Some(lib) = out_files.get_mut(&path) {
            let updated = insert_no_std_header(lib, false);
            summary.graduated_no_std = updated != *lib;
            *lib = updated;
        }
    }
    // A caller may first mention bstd when it forwards a capability to a
    // different crate. The original per-crate pass cannot see that edge.
    for index in late_bstd {
        let (Some(summary), Some(&krate)) = (crate_summaries.get_mut(index), manifests.get(index))
        else { return Ok(unchanged()) };
        if !summary.added_bstd || summary.bstd_features.iter().any(|name| name == "std-bridge") {
            if let Some(manifest) = out_files.get_mut(&krate.manifest_path) {
                let updated = rewrite_manifest(
                    manifest, &[], &[], true, decisions.bstd_path.as_deref(), &summary.bstd_features, &[], None, alloc,
                );
                summary.added_bstd |= *manifest != updated && !has_bstd(krate);
                *manifest = updated;
            }
        }
    }

    Ok(ConversionResult {
        files: out_files,
        crate_summaries,
        crates_at_zero_before,
        crates_at_zero_after,
        total_external_edges_before,
        total_external_edges_after,
        total_lifted_machines,
        total_refactored_structs,
        total_parameterized_structs,
        total_cross_crate_call_rewrites,
        total_comptime_scaffolds,
        total_c_interop_scaffolds,
        total_newtype_scaffolds,
    })
}

const MAX_EXPANSION_BYTES: usize = 64 << 20;

fn parsed_source(src: &str) -> Option<SourceFile> {
    if crate::rust_source_issue(src).is_some() {
        return None;
    }
    let parsed = SourceFile::parse(src, Edition::CURRENT);
    if !parsed.errors_with_bodies().is_empty() {
        return None;
    }
    let root = SourceFile::cast(parsed.syntax_node())?;
    import_budget(&root)?;
    Some(root)
}

pub(crate) fn import_budget(root: &SourceFile) -> Option<usize> {
    // Flattening grouped imports repeats each parent path for every leaf.
    // Bound the materialized names before any pass allocates them.
    let mut remaining = MAX_EXPANSION_BYTES;
    for tree in root.syntax().descendants().filter_map(syntax::ast::UseTree::cast) {
        if tree.use_tree_list().is_some() {
            continue;
        }
        remaining = remaining.checked_sub(usize::from(tree.syntax().text_range().len()))?;
        for parent in tree.syntax().ancestors().skip(1).filter_map(syntax::ast::UseTree::cast) {
            if let Some(path) = parent.path() {
                remaining = remaining.checked_sub(usize::from(path.syntax().text_range().len()))?;
                remaining = remaining.checked_sub(2)?;
            }
        }
    }
    Some(remaining)
}

/// Check the syntax that remains after conversion. Import aliases are not casts.
pub fn modern_source_issue(root: &SourceFile) -> Option<&'static str> {
    for token in root.syntax().descendants_with_tokens().filter_map(|item| item.into_token()) {
        if token.kind() == SyntaxKind::AS_KW && token.parent().is_some_and(|p| p.kind() == SyntaxKind::TOKEN_TREE) {
            return Some("opaque macro input containing `as` requires review");
        }
        // A token tree has no Path nodes. Keep the conservative publication
        // guard even though opaque tokens cannot support a typed advisory.
        if token.kind() == SyntaxKind::IDENT
            && matches!(token.text().trim_start_matches("r#"), "UnmanagedVec" | "FrameVec" | "RegionVec")
            && token.parent().is_some_and(|p| p.kind() == SyntaxKind::TOKEN_TREE)
        {
            return Some("opaque macro input containing a legacy vector requires review");
        }
    }
    if import_budget(root).is_none() {
        return Some("grouped imports exceed the expansion budget");
    }
    let shadowed = migration_shadows(root);
    for node in root.syntax().descendants() {
        if ast::Path::cast(node.clone()).is_some_and(|path| crate::analyze::legacy_vector(&path, &shadowed)) {
            return Some(crate::catalog::VECTOR_GUIDANCE);
        }
        if ast::CastExpr::can_cast(node.kind()) {
            return Some("cast requires an explicit conversion");
        }
        if let Some(attr) = ast::Attr::cast(node) {
            if attr.path().is_some_and(|path| crate::analyze::compact_path(path.syntax()) == "allow") {
                return Some("resolve the lint allowance before conversion");
            }
        }
    }
    None
}

fn needs_std_prelude(root: &SourceFile) -> bool {
    let mut qualified = false;
    for token in root.syntax().descendants_with_tokens().filter_map(|item| item.into_token()) {
        if token.kind().is_trivia() {
            continue;
        }
        if token.kind() == SyntaxKind::UNSAFE_KW || (!qualified && matches!(token.text().trim_start_matches("r#"),
            "std" | "Vec" | "Box" | "String" | "ToString" | "ToOwned" | "to_string" | "to_owned"
            | "print" | "println" | "eprint" | "eprintln" | "dbg" | "format" | "vec" | "thread_local"))
        {
            return true;
        }
        qualified = token.kind() == SyntaxKind::COLON2;
    }
    false
}

/// Keep comments in syntax being removed. A newline also terminates a line
/// comment before the next generated token.
fn comments_from(node: &syntax::SyntaxNode, start: syntax::TextSize) -> String {
    let mut text = String::new();
    for token in node.descendants_with_tokens().filter_map(|item| item.into_token()) {
        if token.text_range().start() >= start && ast::AnyComment::can_cast(token.kind()) {
            text.push_str(token.text());
            text.push('\n');
        }
    }
    text
}

// Use the same explicit low-bit semantics as Rust integer casts. Never infer
// a narrowing policy for an unknown operand or silently drop a lint attribute.
pub(crate) fn rewrite_expressions(
    src: &str,
    paths: &[(&str, &str)],
    strategy: AllocStrategy,
    lower_hash_bytes: bool,
) -> Option<(String, usize, bool)> {
    let (code, count, remaining) = rewrite_rust_source_expressions(src, paths, strategy, lower_hash_bytes);
    let root = parsed_source(&code)?;
    if modern_source_issue(&root).is_none() {
        return Some((code, count, remaining));
    }
    // Resolve only unshadowed, named parameters, indexed once per file.
    let mut params = BTreeMap::new();
    for binding in root.syntax().descendants().filter_map(ast::IdentPat::cast) {
        let Some(func) = binding.syntax().ancestors().find_map(ast::Fn::cast) else { continue };
        let name = binding.name()?;
        let key = (func.syntax().text_range().start(), name.text().trim_start_matches("r#").to_owned());
        let ty = binding.syntax().parent().and_then(ast::Param::cast)
            .filter(|_| crate::analyze::compact_path(binding.syntax()) == name.text())
            .and_then(|param| param.ty()).map(|ty| crate::analyze::compact_path(ty.syntax()));
        params.entry(key).and_modify(|prev| *prev = None).or_insert(ty);
    }
    let mut edits = Vec::new();
    for cast in root.syntax().descendants().filter_map(ast::CastExpr::cast) {
        let operand = cast.expr()?;
        let target = crate::analyze::compact_path(cast.ty()?.syntax());
        let span = operand.syntax().text_range();
        let value = code.get(usize::from(span.start())..usize::from(span.end()))?;
        let source = match operand {
            ast::Expr::PathExpr(_) => {
                let func = cast.syntax().ancestors().find_map(ast::Fn::cast)?;
                let key = (func.syntax().text_range().start(), value.trim_start_matches("r#").to_owned());
                params.get(&key)?.as_deref()?
            }
            ast::Expr::MethodCallExpr(call) if call.name_ref()?.text() == "as_nanos"
                && value.starts_with("clock.now().since_start().saturating_sub(")
                && value.ends_with(".since_start()).as_nanos()") => "u128",
            _ => return None,
        };
        let size = |name: &str| ["u8", "u16", "u32", "usize", "u64", "u128"].iter().position(|&ty| ty == name);
        let method = match size(source)?.cmp(&size(&target)?) {
            core::cmp::Ordering::Less => "widen",
            core::cmp::Ordering::Greater => "truncate",
            core::cmp::Ordering::Equal => return None,
        };
        let range = cast.syntax().text_range();
        if range.start() != span.start() {
            return None;
        }
        let comments = comments_from(cast.syntax(), span.end());
        edits.push(SpanEdit {
            start: range.start().into(),
            end: range.end().into(),
            replacement: format!("bstd::int::Cast::<{source}, {target}>::{method}({value}{comments})"),
        });
    }
    let total = count.saturating_add(edits.len());
    let updated = try_apply_span_edits(&code, edits)?;
    if modern_source_issue(&parsed_source(&updated)?).is_some() {
        return None;
    }
    Some((updated, total, remaining))
}

fn is_build_script(krate: &CrateAnalysis, path: &str) -> bool {
    path.strip_suffix("build.rs").is_some_and(|prefix| {
        if krate.dir.is_empty() { prefix.is_empty() } else { prefix.strip_suffix('/') == Some(krate.dir.as_str()) }
    })
}

fn has_bstd(krate: &CrateAnalysis) -> bool {
    krate.deps.iter().any(|dep| dep.section == DepSection::Normal
        && matches!(dep.package.as_str(), "blaze-std" | "bstd"))
}

/// Supply the missing prelude once per generated module, including collision submodules.
pub fn machine_imports(code: &str, imports: &mut BTreeSet<&'static str>) {
    let lex = syntax::LexedStr::new(Edition::CURRENT, code);
    let mut tokens = (0..lex.len()).filter(|&i| !lex.kind(i).is_trivia())
        .map(|i| lex.text(i)).peekable();
    let (mut before, mut previous) = ("", "");
    while let Some(text) = tokens.next() {
        let qualified = previous == "::" || (previous == ":" && before == ":");
        let next = tokens.peek().copied();
        let import = match text {
            ":" if previous == "alloc" && next == Some(":") => Some("extern crate alloc;"),
            "::" if previous == "alloc" => Some("extern crate alloc;"),
            "Duration" if !qualified => Some("use core::time::Duration;"),
            "Vec" if !qualified => Some("use self::alloc::vec::Vec;"),
            "Box" if !qualified => Some("use self::alloc::boxed::Box;"),
            "String" if !qualified => Some("use self::alloc::string::String;"),
            "vec" if !qualified && next == Some("!") => Some("use self::alloc::vec;"),
            "format" if !qualified && next == Some("!") => Some("use self::alloc::format;"),
            "to_string" if previous == "." => Some("use self::alloc::string::ToString;"),
            "to_owned" if previous == "." => Some("use self::alloc::borrow::ToOwned;"),
            _ => None,
        };
        if let Some(line) = import {
            if line.starts_with("use self::alloc::") {
                imports.insert("extern crate alloc;");
            }
            imports.insert(line);
        }
        before = previous;
        previous = text;
    }
}

fn convert_one_crate(
    krate: &CrateAnalysis,
    decisions: &Decisions,
    out_files: &mut BTreeMap<String, String>,
    alloc: Alloc<'_>,
) -> Result<Option<CrateConversionSummary>, blaze_own::AllocFailure> {
    let mut external_deps_before = 0usize;

    let mut replacements = Vec::new();
    let mut kept_deps = Vec::new();
    let mut active_crate_rewrites: Vec<(&'static str, &'static str)> = Vec::new();

    let protected = out_files.get(&krate.manifest_path).map(|text| protected_packages(text, alloc));
    for dep in krate.external_normal_deps() {
        external_deps_before = external_deps_before.saturating_add(1);
        let pkg = dep.package.as_str();
        if !matches!(&protected, Some(Ok(packages)) if !packages.contains(pkg)) {
            kept_deps.push(pkg.to_owned());
            continue;
        }
        let Some(mapping) = lookup_crate(pkg) else {
            kept_deps.push(pkg.to_owned());
            continue;
        };
        match decisions.dep_choice(pkg) {
            DepChoice::ReplaceBstd => {
                active_crate_rewrites.extend_from_slice(mapping.path_rewrites);
                replacements.push((pkg, mapping));
            }
            DepChoice::WrapSansIoTrait | DepChoice::KeepExternal => {
                kept_deps.push(pkg.to_owned());
            }
        }
    }

    let lower_hash_bytes = replacements.iter().any(|(pkg, _)| *pkg == "blake3");
    let mut ast_edits_applied = 0usize;
    let mut lifted_machines_code = String::new();
    let mut imports = BTreeSet::new();
    let mut lifted_machines = Vec::new();
    let mut refused_lifts = Vec::new();
    let mut used_machine_names: BTreeSet<String> = BTreeSet::new();
    let mut refactored_structs = Vec::new();
    let mut still_uses_std = false;

    let lift_mode = decisions.sm_lift_mode();
    let alloc_strategy = decisions.alloc_strategy();
    let split_structs = matches!(
        decisions.get("struct:split_mixed_io"),
        None | Some("split_into_core_and_driver")
    );
    let sm_alloc_mode = match alloc_strategy {
        AllocStrategy::KeepAllocForNow => SmAllocMode::PlainAlloc,
        AllocStrategy::ExplicitAllocHandle | AllocStrategy::CxFrameScratch => SmAllocMode::BstdExplicitAlloc,
    };

    // Count how many candidate functions share the same bare name in this crate so we only
    // prefix colliding names (keeping single-occurrence names crisp like `EmitMachine`).
    let mut per_file: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut cand_fn_counts: BTreeMap<String, usize> = BTreeMap::new();
    for f in &krate.functions {
        if f.is_sm_candidate() {
            per_file.entry(f.file.as_str()).or_default().insert(f.name.as_str());
            let count = cand_fn_counts.entry(to_pascal_case(&f.name)).or_default();
            *count = count.saturating_add(1);
        }
    }

    let mut remaining_names = BTreeSet::new();
    let mut complete = krate.rs_files.iter().any(|path| !is_build_script(krate, path))
        && !krate.walls.iter().any(|wall| wall.kind == crate::analyze::WallKind::ParseError);
    // Pass A: per-file path, grouped-use, direct implicit-alloc, and direct capability rewrites.
    // (Pass B whole-workspace capability/allocator propagation runs in `convert_workspace`.)
    for (file_idx, rs_path) in krate.rs_files.iter().enumerate() {
        if is_build_script(krate, rs_path) {
            continue;
        }
        let Some(slot) = out_files.get_mut(rs_path) else {
            complete = false;
            continue;
        };
        let Some((rewritten, edit_count, has_remaining_std)) =
            rewrite_expressions(slot, &active_crate_rewrites, alloc_strategy, lower_hash_bytes)
        else { return Ok(None) };

        if has_remaining_std {
            still_uses_std = true;
        }
        let src = core::mem::replace(slot, rewritten);
        // Include unresolved paths in attributes, macro input and extern crate
        // declarations. A mapped item name at the end of a path is not a root.
        let Some(root) = parsed_source(slot) else {
            complete = false;
            *slot = src;
            continue;
        };
        ast_edits_applied = ast_edits_applied.saturating_add(edit_count);
        let mut previous = None;
        let mut before_previous = None;
        let mut after_include = false;
        for token in root.syntax().descendants_with_tokens().filter_map(|item| item.into_token()) {
            let kind = token.kind();
            if matches!(kind, SyntaxKind::WHITESPACE | SyntaxKind::COMMENT) {
                continue;
            }
            // An included file can refer to any dependency outside the scanned sources.
            if after_include && token.text() == "!" {
                complete = false;
            }
            after_include = kind == SyntaxKind::IDENT && matches!(token.text(), "include" | "r#include");
            if kind == SyntaxKind::IDENT
                && !(previous == Some(SyntaxKind::COLON2) && before_previous == Some(SyntaxKind::IDENT))
            {
                remaining_names.insert(token.text().trim_start_matches("r#").to_owned());
            }
            before_previous = previous;
            previous = Some(kind);
        }

        if lift_mode == SmLiftMode::LiftAllCandidates {
            let file_stem = file_disambiguator(rs_path, file_idx);
            let Some(candidates_in_file) = per_file.get(rs_path.as_str()) else { continue };
            let any_collision = candidates_in_file
                .iter()
                .any(|name| cand_fn_counts.get(&to_pascal_case(name)).copied().unwrap_or(0) > 1);
            let prefix = if any_collision { Some(file_stem.as_str()) } else { None };
            // A function that cannot be lifted faithfully leaves its file's functions as written
            // and is reported by name in the summary, never lifted with an invented return.
            let lifted = with alloc = alloc { compile_file_functions_opts(&src, None, prefix, sm_alloc_mode) };
            let mut compiled = match lifted {
                Ok(compiled) => compiled,
                Err(SmRefusal { kind: SmRefusalKind::Allocation(cause), .. }) => return Err(cause),
                Err(refusal) => {
                    refused_lifts.push(RefusedLift { file: rs_path.clone(), refusal });
                    continue;
                }
            };
            compiled.reverse();
            while let Some(sm) = compiled.pop() {
                if !candidates_in_file.contains(&sm.fn_name.as_str()) {
                    continue;
                }
                // Contain any residual collision (a user name can itself match
                // a generated file prefix) without dropping a machine.
                let collision = !used_machine_names.insert(sm.machine_name.clone());
                if collision {
                    let module = format!("lift_{}", lifted_machines.len());
                    lifted_machines_code.push_str(&format!("pub mod {module} {{\n"));
                    lifted_machines.push(format!("{module}::{}", sm.machine_name));
                } else {
                    lifted_machines.push(sm.machine_name);
                }
                lifted_machines_code.push_str(&format!("// --- Source: {} ---\n", rs_path.replace(['\r', '\n'], " ")));
                let mut local = BTreeSet::new();
                for part in [sm.sans_io_code, sm.bstd_driver_code, sm.sim_test_code] {
                    machine_imports(&part, if collision { &mut local } else { &mut imports });
                    lifted_machines_code.push_str(&part);
                    lifted_machines_code.push('\n');
                }
                if collision {
                    for line in local {
                        lifted_machines_code.push_str(line);
                        lifted_machines_code.push('\n');
                    }
                    lifted_machines_code.push_str("}\n");
                }
            }
        }
    }

    if split_structs {
        let mut used_struct_names: BTreeSet<&str> = BTreeSet::new();
        for cand in &krate.struct_sm_candidates {
            let collision = !used_struct_names.insert(cand.name.as_str())
                || used_machine_names.contains(&format!("{}Machine", cand.name));
            if collision {
                let module = format!("split_{}", refactored_structs.len());
                lifted_machines_code.push_str(&format!("pub mod {module} {{\n"));
                refactored_structs.push(format!("{module}::{}Core", cand.name));
            } else {
                refactored_structs.push(format!("{}Core", cand.name));
            }
            lifted_machines_code.push_str(&compile_struct_sm(cand));
            lifted_machines_code.push('\n');
            if collision {
                lifted_machines_code.push_str("}\n");
            }
        }
    }

    if !lifted_machines_code.is_empty() {
        let mut header = String::from(
            "//! Auto-generated explicit sans-IO state machines and thin `bstd` drivers.\n\
             //! Pure state machines carry `#![blaze::sans_io]` and take explicit `bstd::mem::Alloc` + narrowed capabilities.\n\
             #![no_std]\n\
             #![forbid(unsafe_code)]\n\n",
        );
        for line in imports {
            header.push_str(line);
            header.push('\n');
        }
        header.push_str(&lifted_machines_code);
        let sm_path = if krate.dir.is_empty() {
            "src/sans_io_machines.rs".to_owned()
        } else {
            format!("{}/src/sans_io_machines.rs", krate.dir)
        };
        if let alloc::collections::btree_map::Entry::Vacant(entry) = out_files.entry(sm_path) {
            entry.insert(header);
        } else {
            lifted_machines.clear();
            refactored_structs.clear();
        }
    }

    let mut comptime_scaffold_generated = false;
    if (krate.is_proc_macro || !krate.proc_macro_entries.is_empty())
        && decisions.comptime_proc_macro_choice(&krate.name) == ComptimeChoice::ComptimeReflection
    {
        let scaffold = generate_comptime_scaffold(&krate.name, &krate.proc_macro_entries);
        let path = if krate.dir.is_empty() {
            "src/comptime_migration.rs".to_owned()
        } else {
            format!("{}/src/comptime_migration.rs", krate.dir)
        };
        if let alloc::collections::btree_map::Entry::Vacant(entry) = out_files.entry(path) {
            entry.insert(scaffold);
            comptime_scaffold_generated = true;
        }
    }

    let mut c_interop_scaffold_generated = false;

    let mut blaze_c_toml_section: Option<String> = None;
    if let Some(cinfo) = &krate.c_interop {
        if decisions.c_interop_choice(&krate.name) == CInteropChoice::BlazeCImport {
            let scaffold = generate_c_interop_scaffold(&krate.name, cinfo);
            let path = if krate.dir.is_empty() {
                "src/c_interop_migration.rs".to_owned()
            } else {
                format!("{}/src/c_interop_migration.rs", krate.dir)
            };
            if let alloc::collections::btree_map::Entry::Vacant(entry) = out_files.entry(path) {
                entry.insert(scaffold);
                c_interop_scaffold_generated = true;
                if !cinfo.source_files.is_empty() || !cinfo.include_dirs.is_empty() || cinfo.is_cpp {
                    blaze_c_toml_section = Some(generate_blaze_c_toml_section(cinfo));
                }
            }
        }
    }

    let mut newtype_scaffold_generated = false;
    if !krate.newtype_candidates.is_empty() && decisions.emit_newtypes_module() {
        let mut scaffold = String::new();
        write_newtypes_scaffold(&krate.name, &krate.newtype_candidates, &mut scaffold);
        let path = if krate.dir.is_empty() {
            "src/newtypes.rs".to_owned()
        } else {
            format!("{}/src/newtypes.rs", krate.dir)
        };
        if !out_files.contains_key(&path) {
            out_files.insert(path, scaffold);
            newtype_scaffold_generated = true;
        }
    }

    let mut bstd_features: BTreeSet<BstdFeature> = BTreeSet::new();
    let mut extra_blaze_crates: BTreeSet<String> = BTreeSet::new();
    let mut removed_deps = Vec::new();
    for (pkg, mapping) in replacements {
        let remove = complete && !remaining_names.contains(&pkg.replace('-', "_"));
        if remove {
            removed_deps.push(pkg.to_owned());
        } else {
            kept_deps.push(pkg.to_owned());
            // A partial rewrite may need both crates. With no path mapping,
            // retaining the original dependency requires no replacement at all.
            if mapping.path_rewrites.is_empty() || mapping.extra_blaze_crate.is_some_and(|extra| {
                !remaining_names.contains(&extra.replace('-', "_"))
            }) {
                continue;
            }
        }
        if mapping.bstd_feature != BstdFeature::Core {
            bstd_features.insert(mapping.bstd_feature);
        }
        if let Some(extra) = mapping.extra_blaze_crate {
            extra_blaze_crates.insert(extra.to_owned());
        }
    }
    let needs_bstd = remaining_names.contains("bstd") || !removed_deps.is_empty()
        || krate.bstd_std_sites > 0
        || !lifted_machines.is_empty()
        || !refactored_structs.is_empty()
        || newtype_scaffold_generated
        || comptime_scaffold_generated;
    let feat_names: Vec<String> = bstd_features
        .iter()
        .filter_map(|f| f.as_cargo_feature().map(str::to_owned))
        .collect();
    let extra_list: Vec<String> = extra_blaze_crates.into_iter().collect();

    let mut added_bstd = false;
    if let Some(manifest_src) = out_files.get_mut(&krate.manifest_path) {
        let updated = rewrite_manifest(
            manifest_src,
            &removed_deps,
            // A scaffold does not replace build.rs or its dependency edges.
            &[],
            needs_bstd,
            decisions.bstd_path.as_deref(),
            &feat_names,
            &extra_list,
            blaze_c_toml_section.as_deref(),
            alloc,
        );
        if updated == *manifest_src && !removed_deps.is_empty() {
            // An uneditable manifest cannot count towards zero external edges.
            kept_deps.append(&mut removed_deps);
            complete = false;
        }
        added_bstd = needs_bstd && updated != *manifest_src && !has_bstd(krate);
        *manifest_src = updated;
    }

    let graduated_no_std = complete && !still_uses_std && kept_deps.is_empty() && !krate.is_proc_macro;
    Ok(Some(CrateConversionSummary {
        crate_name: krate.name.clone(),
        external_deps_before,
        external_deps_after: kept_deps.len(),
        removed_deps,
        kept_deps,
        added_bstd,
        bstd_features: feat_names,
        added_blaze_crates: extra_list,
        ast_edits_applied,
        lifted_machines,
        refused_lifts,
        refactored_structs,
        comptime_scaffold_generated,
        c_interop_scaffold_generated,
        newtype_scaffold_generated,
        graduated_no_std,
    }))
}

fn file_disambiguator(rs_path: &str, file_idx: usize) -> String {
    let trimmed = rs_path.strip_suffix(".rs").unwrap_or(rs_path);
    let stem = trimmed.rsplit('/').next().unwrap_or("file");
    let parent = trimmed
        .rsplit('/')
        .nth(1)
        .filter(|p| !matches!(*p, "src" | "crates"))
        .unwrap_or("");
    // Each generated prefix must remain a valid identifier even for files
    // loaded via #[path] whose stems contain punctuation or start with digits.
    let mut prefix = format!("File{file_idx}_");
    for ch in parent.chars().chain(core::iter::once('_')).chain(stem.chars()) {
        prefix.push(if ch.is_ascii_alphanumeric() { ch } else { '_' });
    }
    prefix
}

/// Rewrite one Rust source file via `syntax::SourceFile::parse` + span-checked edits:
/// - Pass A: splits & rewrites grouped `use std::{...}`, third-party crate paths, `std::` paths,
///   implicit-heap calls (`Vec::new`, `Vec::with_capacity`, `String::new`, `String::with_capacity`,
///   `String::from`, `Box::new`, `Arc::new`, `Rc::new`, `BTreeMap::new`, `BTreeSet::new`,
///   `HashMap::new`, `HashMap::with_capacity`, `HashSet::new`, `"lit".to_string()`, array literal `.to_vec()`,
///   `format!`, `vec!`), and ambient capability calls (`Instant::now()`,
///   `env::var("K")`).
/// - Pass B: propagates explicit `alloc` / `cx` / `clock` / `env` / `rng` parameters across the
///   call graph, adds explicit allocator lifetimes (`'a`) + rewrites heap return types, and forwards
///   arguments at intra-crate call sites.
pub fn rewrite_rust_source(
    src: &str,
    crate_rewrites: &[(&str, &str)],
    alloc_strategy: AllocStrategy,
) -> (String, usize, bool) {
    let Some((pass_a, count_a, has_remaining_std)) =
        rewrite_expressions(src, crate_rewrites, alloc_strategy, false)
    else { return (src.to_owned(), 0, true) };
    if count_a != 0 && parsed_source(&pass_a).is_none() {
        return (src.to_owned(), 0, true);
    }
    let mut bufs = [WorkspaceFile {
        summary_idx: 0,
        crate_ident: "local".to_owned(),
        path: "src/lib.rs".to_owned(),
        src: pass_a,
    }];
    let mut count_b = 0usize;
    // The count is of calls into another crate of the workspace: a one-file workspace has none.
    let Some(cross_crate) = propagate_and_rewrite_workspace_capabilities(
        &mut bufs,
        alloc_strategy,
        &mut |_, edits, _| count_b = count_b.saturating_add(edits),
    ) else {
        return (src.to_owned(), 0, true);
    };
    if cross_crate != 0 {
        return (src.to_owned(), 0, true);
    }
    let [file] = bufs;
    (file.src, count_a.saturating_add(count_b), has_remaining_std)
}

#[cfg(test)]
mod tests {
    use super::{AllocStrategy, parsed_source, rewrite_rust_source};

    #[test]
    fn cast_keeps_comments_on_both_sides_of_as() {
        let source = "fn widen(n: u8) -> u32 { n /* Vec::new /* std:: */ λ */ as // fs::write\n u32 }";
        let (code, count, _) = rewrite_rust_source(source, &[], AllocStrategy::ExplicitAllocHandle);
        assert_eq!(count, 1, "{code}");
        assert!(code.contains("Cast::<u8, u32>::widen(n/* Vec::new /* std:: */ λ */\n// fs::write\n)"), "{code}");
        assert!(parsed_source(&code).is_some());
    }

    #[test]
    fn vector_macro_preserves_opaque_payload_during_conversion() {
        let payload = r##"(r"macro_rules!", r#"Vec::new"#, br#"std::"#, cr#"UnmanagedVec"#,
            '\'', "escaped \"HashMap\"", /* outer /* blaze_own::Vec */ */ 1) // fs::write
        "##;
        let source = format!("fn data() {{ let values = vec![{payload}]; }}");
        let (code, _, _) = rewrite_rust_source(&source, &[], AllocStrategy::ExplicitAllocHandle);
        assert!(code.contains(&format!("[{payload}].into_iter().fold(bstd::cap::Vec::new()")), "{code}");
        assert!(parsed_source(&code).is_some());
    }

    #[test]
    fn doc_text_and_import_comments_do_not_require_std() {
        let source = "#![doc = \"path ../std::\"]\nuse core::{/* std:: */ fmt, mem};";
        let (code, edits, remaining) = rewrite_rust_source(source, &[], AllocStrategy::ExplicitAllocHandle);
        assert_eq!(code, source);
        assert_eq!(edits, 0);
        assert!(!remaining);
        let (code, edits, remaining, _) = super::rewrite_rust_no_std_core(source);
        assert_eq!(code, source);
        assert_eq!(edits, 0);
        assert!(!remaining);
        for local in [
            r#"#[path = "dir/foo..rs"] mod other;"#,
            r#"#[custom(path = "../other.rs")] mod other;"#,
            r#"#[cfg_attr(unix, custom(path = "../other.rs"))] mod other;"#,
        ] {
            assert!(!rewrite_rust_source(local, &[], AllocStrategy::ExplicitAllocHandle).2);
            assert!(!super::rewrite_rust_no_std_core(local).2);
        }
        for source in [
            r#"#[path /* keep */ = "../other.rs"] mod other;"#,
            r#"#[cfg_attr(unix, path = "\x2e\x2e/other.rs")] mod other;"#,
            "use std::{/* keep */ fmt, mem};",
        ] {
            assert!(rewrite_rust_source(source, &[], AllocStrategy::ExplicitAllocHandle).2);
            assert!(super::rewrite_rust_no_std_core(source).2);
        }
    }
}
