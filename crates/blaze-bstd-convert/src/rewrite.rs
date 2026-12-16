//! Lossless manifest (`Cargo.toml`) and Rust AST (`syntax`) rewriter.
//!
//! Every Rust source edit is computed from exact `syntax::TextRange` byte spans, validated to be
//! non-overlapping, and emitted in source order so untouched code, comments, and formatting are
//! preserved byte-for-byte. Every `Cargo.toml` edit uses `blaze-toml::Document` + `Edit`.
//!
//! Features:
//! - Grouped `use std::{...}` splitting into `core::{...}`, `bstd::{...}`, and remaining `std::{...}`.
//! - Explicit allocator rewriting (`Vec::new_in`, `Vec::with_capacity_in`, `String::new_in`,
//!   `format_in!`, `vec_in!`, `Map::new(MapOpts { .. })`) with automatic `alloc: bstd::mem::Alloc<'_>`
//!   parameter threading on non-trait functions.
//! - Direct capability rewriting (`Instant::now()` -> `clock.now()`, `env::var("K")` ->
//!   `env.get(&bstd::var!("K"))`) with automatic narrowed capability parameter threading.
//! - Automatic disambiguation of colliding state-machine names across files of one crate.
//! - Graduation of zero-`std`, zero-external-dep crates to `#![cfg_attr(not(test), no_std)]`.

use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt::Write as _;

use blaze_own::Alloc;
use blaze_toml::{Document, Edit, Limits};
use syntax::{
    AstNode, Edition, SourceFile, SyntaxKind,
    ast::{self, HasArgList, HasGenericArgs, HasGenericParams, HasName, HasVisibility},
};

use crate::{
    analyze::{CrateAnalysis, DepSection, WorkspaceAnalysis, WorkspaceSnapshot},
    catalog::{BstdFeature, is_std_core_leaf, lookup_crate},
    questions::{AllocStrategy, CInteropChoice, ComptimeChoice, Decisions, DepChoice, SmLiftMode},
    sm_compiler::{
        SmAllocMode, SmRefusal, compile_file_functions_opts, compile_struct_sm, generate_blaze_c_toml_section,
        generate_c_interop_scaffold, generate_comptime_scaffold, to_pascal_case, write_newtypes_scaffold,
    },
};

/// One byte-range text replacement derived from an AST node's `TextRange`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpanEdit {
    pub start: usize,
    pub end: usize,
    pub replacement: String,
}

/// Apply an entire batch or preserve the original if any range is invalid or overlaps.
/// Same-position insertions keep caller order and precede a replacement starting there.
pub fn apply_span_edits(src: &str, edits: Vec<SpanEdit>) -> String {
    try_apply_span_edits(src, edits).unwrap_or_else(|| src.to_owned())
}

fn try_apply_span_edits(src: &str, mut edits: Vec<SpanEdit>) -> Option<String> {
    edits.sort_by_key(|edit| (edit.start, edit.end));
    let mut cursor = 0;
    let mut out = String::with_capacity(src.len());
    for edit in edits {
        // Both slices must exist, including for empty edits inside a multibyte character.
        out.push_str(src.get(cursor..edit.start)?);
        src.get(edit.start..edit.end)?;
        out.push_str(&edit.replacement);
        cursor = edit.end;
    }
    out.push_str(src.get(cursor..)?);
    Some(out)
}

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

/// Convert the whole workspace (or only crates matching `only_crates`) using `decisions`.
/// Unsupported policies leave the snapshot untouched with no converted crates.
/// Call [`Decisions::validate_conversion`] to obtain the policy diagnostic.
/// `alloc` is the scratch each manifest is parsed and edited in ([`rewrite_manifest`]).
pub fn convert_workspace(
    snapshot: &WorkspaceSnapshot,
    analysis: &WorkspaceAnalysis,
    decisions: &Decisions,
    only_crates: Option<&BTreeSet<String>>,
    alloc: Alloc<'_>,
) -> ConversionResult {
    if decisions.validate_conversion().is_err() {
        return ConversionResult { files: snapshot.files.clone(), ..ConversionResult::default() };
    }
    let mut out_files = snapshot.files.clone();
    let mut crate_summaries = Vec::new();
    let mut manifests = Vec::new();
    let mut crates_at_zero_before = 0usize;
    let mut crates_at_zero_after = 0usize;
    let mut total_external_edges_before = 0usize;
    let mut total_external_edges_after = 0usize;
    let mut total_lifted_machines = 0usize;
    let mut total_refactored_structs = 0usize;
    let mut total_comptime_scaffolds = 0usize;
    let mut total_c_interop_scaffolds = 0usize;
    let mut total_newtype_scaffolds = 0usize;

    let mut ws_files: Vec<WorkspaceFile> = Vec::new();
    for krate in &analysis.crates {
        if let Some(filter) = only_crates {
            if !filter.contains(&krate.name) {
                continue;
            }
        }
        let summary_idx = crate_summaries.len();
        manifests.push(krate.manifest_path.as_str());
        let summary = convert_one_crate(krate, decisions, &mut out_files, alloc);
        let crate_ident = krate.name.replace('-', "_");
        for rs_path in &krate.rs_files {
            if is_build_script(krate, rs_path) {
                continue;
            }
            if let Some(src) = out_files.get(rs_path).cloned() {
                ws_files.push(WorkspaceFile {
                    summary_idx,
                    crate_ident: crate_ident.clone(),
                    path: rs_path.clone(),
                    src,
                });
            }
        }
        if summary.external_deps_before == 0 {
            crates_at_zero_before += 1;
        }
        if summary.external_deps_after == 0 {
            crates_at_zero_after += 1;
        }
        total_external_edges_before += summary.external_deps_before;
        total_external_edges_after += summary.external_deps_after;
        total_lifted_machines += summary.lifted_machines.len();
        total_refactored_structs += summary.refactored_structs.len();
        if summary.comptime_scaffold_generated {
            total_comptime_scaffolds += 1;
        }
        if summary.c_interop_scaffold_generated {
            total_c_interop_scaffolds += 1;
        }
        if summary.newtype_scaffold_generated {
            total_newtype_scaffolds += 1;
        }
        crate_summaries.push(summary);
    }

    // SOTA 2: parameterize plain owned-heap structs with `<'a>` and explicit `bstd::mem::Alloc<'a>`
    // fields + update matching `impl<'a>` blocks when enabled.
    let alloc_strategy = decisions.alloc_strategy();
    let mut total_parameterized_structs = 0usize;
    let mut late_bstd = BTreeSet::new();
    if alloc_strategy == AllocStrategy::ExplicitAllocHandle && decisions.parameterize_struct_fields() {
        for wf in &mut ws_files {
            let mut updated = String::new();
            let stats = rewrite_struct_alloc_fields_into(&wf.src, &mut updated);
            if stats.structs_changed > 0 {
                late_bstd.insert(wf.summary_idx);
                wf.src = updated;
                total_parameterized_structs += stats.structs_changed;
                if let Some(summary) = crate_summaries.get_mut(wf.summary_idx) {
                    summary.ast_edits_applied += stats.edits_applied;
                }
            }
        }
    }

    // SOTA 1 (Pass B): whole-workspace cross-crate call-graph fixpoint threading `alloc` / `cx` /
    // `clock` / `env` / `rng`, explicit allocator lifetimes & return types, and intra- + cross-crate
    // call-site argument forwarding.
    let total_cross_crate_call_rewrites = propagate_and_rewrite_workspace_capabilities(
        &mut ws_files,
        alloc_strategy,
        &mut |summary_idx, edits| {
            if edits != 0 {
                late_bstd.insert(summary_idx);
            }
            if let Some(summary) = crate_summaries.get_mut(summary_idx) {
                summary.ast_edits_applied += edits;
            }
        },
    );
    for wf in ws_files {
        out_files.insert(wf.path, wf.src);
    }
    // A caller may first mention bstd when it forwards a capability to a
    // different crate. The original per-crate pass cannot see that edge.
    for index in late_bstd {
        let summary = &mut crate_summaries[index];
        if !summary.added_bstd {
            if let Some(manifest) = out_files.get_mut(manifests[index]) {
                let updated = rewrite_manifest(
                    manifest, &[], &[], true, decisions.bstd_path.as_deref(), &[], &[], None, alloc,
                );
                summary.added_bstd = *manifest != updated;
                *manifest = updated;
            }
        }
    }

    ConversionResult {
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
    }
}

fn is_build_script(krate: &CrateAnalysis, path: &str) -> bool {
    path.strip_suffix("build.rs").is_some_and(|prefix| {
        if krate.dir.is_empty() { prefix.is_empty() } else { prefix.strip_suffix('/') == Some(krate.dir.as_str()) }
    })
}

/// Aliases and optional dependencies have independent local names and feature
/// edges. A package-level path mapping cannot discharge those obligations.
fn protected_packages(src: &str, alloc: Alloc<'_>) -> Result<BTreeSet<String>, blaze_toml::Error> {
    Document::with_parsed(src, Limits::CARGO, alloc, |doc| {
        let mut protected = BTreeSet::new();
        let mut feature_deps = BTreeSet::new();
        if let Some(features) = doc.root().get("features") {
            for feature in features.children() {
                for entry in feature.children() {
                    if let Some(value) = entry.as_str() {
                        let dep = value.split('/').next().unwrap_or(value).trim_end_matches('?');
                        feature_deps.insert(dep.strip_prefix("dep:").unwrap_or(dep).to_owned());
                    }
                }
            }
        }
        if let Some(targets) = doc.root().get("target") {
            for target in targets.children() {
                if let Some(deps) = target.get("dependencies") {
                    for item in deps.children() {
                        let package = item.get("package").and_then(|p| p.as_str()).unwrap_or(item.key());
                        protected.insert(package.to_owned());
                    }
                }
            }
        }
        if let Some(deps) = doc.root().get("dependencies") {
            for item in deps.children() {
                let package = item.get("package").and_then(|p| p.as_str()).unwrap_or(item.key());
                if package != item.key() || feature_deps.contains(item.key())
                    || item.get("workspace").and_then(|p| p.as_bool()) == Some(true)
                    || item.get("optional").and_then(|p| p.as_bool()) == Some(true)
                {
                    protected.insert(package.to_owned());
                }
            }
        }
        protected
    })
}

fn convert_one_crate(
    krate: &CrateAnalysis,
    decisions: &Decisions,
    out_files: &mut BTreeMap<String, String>,
    alloc: Alloc<'_>,
) -> CrateConversionSummary {
    let ext_normal: Vec<&str> = krate
        .deps
        .iter()
        .filter(|d| d.section == DepSection::Normal && !d.is_workspace_internal)
        .map(|d| d.package.as_str())
        .collect();
    let external_deps_before = ext_normal.len();

    let mut replacements = Vec::new();
    let mut kept_deps = Vec::new();
    let mut active_crate_rewrites: Vec<(&'static str, &'static str)> = Vec::new();

    let protected = out_files.get(&krate.manifest_path).map(|text| protected_packages(text, alloc));
    for pkg in &ext_normal {
        if !matches!(&protected, Some(Ok(packages)) if !packages.contains(*pkg)) {
            kept_deps.push((*pkg).to_owned());
            continue;
        }
        let Some(mapping) = lookup_crate(pkg) else {
            kept_deps.push((*pkg).to_owned());
            continue;
        };
        match decisions.dep_choice(pkg) {
            DepChoice::ReplaceBstd => {
                active_crate_rewrites.extend_from_slice(mapping.path_rewrites);
                replacements.push((*pkg, mapping));
            }
            DepChoice::WrapSansIoTrait | DepChoice::KeepExternal => {
                kept_deps.push((*pkg).to_owned());
            }
        }
    }

    let mut ast_edits_applied = 0usize;
    let mut lifted_machines_code = String::new();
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
            *cand_fn_counts.entry(to_pascal_case(&f.name)).or_default() += 1;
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
        let (rewritten, edit_count, has_remaining_std) =
            rewrite_rust_source_expressions(slot, &active_crate_rewrites, alloc_strategy);
        ast_edits_applied += edit_count;
        if has_remaining_std {
            still_uses_std = true;
        }
        let src = core::mem::replace(slot, rewritten);
        // Include unresolved paths in attributes, macro input and extern crate
        // declarations. A mapped item name at the end of a path is not a root.
        let parsed = SourceFile::parse(slot, Edition::CURRENT);
        if !parsed.errors_with_bodies().is_empty() {
            complete = false;
            *slot = src;
            ast_edits_applied -= edit_count;
            continue;
        }
        let mut previous = None;
        let mut before_previous = None;
        let mut after_include = false;
        for token in parsed.tree().syntax().descendants_with_tokens().filter_map(|item| item.into_token()) {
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
            let compiled = match compile_file_functions_opts(&src, None, prefix, sm_alloc_mode) {
                Ok(compiled) => compiled,
                Err(refusal) => {
                    refused_lifts.push(RefusedLift { file: rs_path.clone(), refusal });
                    continue;
                }
            };
            for sm in compiled {
                if !candidates_in_file.contains(&sm.fn_name.as_str()) {
                    continue;
                }
                // Contain any residual collision (a user name can itself match
                // a generated file prefix) without dropping a machine.
                let collision = !used_machine_names.insert(sm.machine_name.clone());
                if collision {
                    let module = format!("lift_{}", lifted_machines.len());
                    let _ = writeln!(lifted_machines_code, "pub mod {module} {{");
                    lifted_machines.push(format!("{module}::{}", sm.machine_name));
                } else {
                    lifted_machines.push(sm.machine_name);
                }
                let _ = writeln!(lifted_machines_code, "// --- Source: {} ---", rs_path.replace(['\r', '\n'], " "));
                lifted_machines_code.push_str(&sm.sans_io_code);
                lifted_machines_code.push('\n');
                lifted_machines_code.push_str(&sm.bstd_driver_code);
                lifted_machines_code.push('\n');
                lifted_machines_code.push_str(&sm.sim_test_code);
                lifted_machines_code.push('\n');
                if collision {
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
                let _ = writeln!(lifted_machines_code, "pub mod {module} {{");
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
             #![forbid(unsafe_code)]\n\n",
        );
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
            if mapping.path_rewrites.is_empty() {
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
        added_bstd = needs_bstd && updated != *manifest_src
            && !krate.deps.iter().any(|dep| dep.section == DepSection::Normal
                && matches!(dep.package.as_str(), "blaze-std" | "bstd"));
        *manifest_src = updated;
    }

    let mut graduated_no_std = false;
    // Losing the std prelude can break an otherwise unchanged library. An
    // unresolved prelude name or opaque include blocks automatic graduation.
    let prelude_needed = ["std", "Vec", "Box", "String", "ToString", "ToOwned", "to_string", "to_owned",
        "print", "println", "eprint", "eprintln", "dbg", "format", "vec"]
        .iter().any(|name| remaining_names.contains(*name));
    if complete && !prelude_needed && !still_uses_std && kept_deps.is_empty() && !krate.is_proc_macro {
        let lib_path = if krate.dir.is_empty() {
            "src/lib.rs".to_owned()
        } else {
            format!("{}/src/lib.rs", krate.dir)
        };
        if let Some(lib_src) = out_files.get_mut(&lib_path) {
            let updated = insert_no_std_header(lib_src, false);
            graduated_no_std = updated != *lib_src;
            *lib_src = updated;
        }
    }

    CrateConversionSummary {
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
    }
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

/// Map a single leaf path under `std::` for `#![no_std]` foundation crates (`core` + `alloc`,
/// without pulling in `bstd` so crates below `bstd` never create circular dependencies).
pub fn map_std_leaf_no_std_core(rest: &str) -> (&'static str, String) {
    let mod_name = rest.split("::").next().unwrap_or("");
    if path_under(rest, "borrow::Cow") || path_under(rest, "borrow::ToOwned") {
        return ("alloc", rest.to_owned());
    }
    if is_std_core_leaf(mod_name, rest) {
        return ("core", rest.to_owned());
    }
    if path_under(rest, "sync::atomic") || path_under(rest, "time::Duration") {
        return ("core", rest.to_owned());
    }
    if rest.starts_with("alloc::")
        || rest == "alloc"
        || rest.starts_with("boxed::")
        || rest.starts_with("string::")
        || rest.starts_with("vec::")
        || rest.starts_with("rc::")
        || path_under(rest, "sync::Arc")
        || path_under(rest, "sync::Weak")
        || path_under(rest, "collections::BTreeMap")
        || path_under(rest, "collections::BTreeSet")
        || path_under(rest, "collections::VecDeque")
        || path_under(rest, "collections::BinaryHeap")
        || path_under(rest, "collections::btree_map")
        || path_under(rest, "collections::btree_set")
        || path_under(rest, "collections::vec_deque")
        || rest == "format"
    {
        return ("alloc", rest.to_owned());
    }
    ("std", rest.to_owned())
}

/// Only match complete path components. A longer identifier sharing a prefix
/// with a known type does not necessarily live in the same target module.
fn path_under(path: &str, prefix: &str) -> bool {
    path == prefix || path.strip_prefix(prefix).is_some_and(|tail| tail.starts_with("::"))
}

fn map_path(path: &str, core_only: bool, rewrites: &[(&str, &str)]) -> (String, bool, bool) {
    let absolute = if path.starts_with("::") { "::" } else { "" };
    let bare = &path[absolute.len()..];
    if let Some(rest) = bare.strip_prefix("std::") {
        let (target, mapped) = if core_only { map_std_leaf_no_std_core(rest) } else { map_std_leaf(rest) };
        return (format!("{absolute}{target}::{mapped}"), target == "std", target == "alloc");
    }
    for &(old, new) in rewrites {
        if !old.is_empty() && (path_under(bare, old) || (old.ends_with("::") && bare.starts_with(old))) {
            return (format!("{absolute}{new}{}", &bare[old.len()..]), false, false);
        }
    }
    (path.to_owned(), bare == "std", false)
}

/// Own the entire use tree, including the non-std siblings. A child path
/// in a use tree is relative to its parent and must never be edited alone.
fn rewrite_use(
    item: &ast::Use,
    core_only: bool,
    rewrites: &[(&str, &str)],
    edits: &mut Vec<SpanEdit>,
) -> (bool, bool) {
    let Some(tree) = item.use_tree() else { return (true, false) };
    let raw = tree.syntax().text().to_string();
    // Splitting cannot preserve the attachment of comments or the type-only
    // namespace of a grouped self import. Leave these imports intact.
    if raw.contains("/*") || raw.contains("//")
        || tree.syntax().descendants().any(|n| n.kind() == SyntaxKind::NAME_REF && n.text().to_string() == "self")
        || tree.syntax().descendants().filter_map(ast::UseTreeList::cast).any(|l| l.use_trees().next().is_none())
    {
        return (raw.contains("std"), false);
    }
    let mut leaves = Vec::new();
    flatten_use_tree("", &tree, &mut leaves);
    let mut remaining = false;
    let mut alloc = false;
    let mut changed = false;
    let mut groups: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut targets = Vec::new();
    for leaf in &leaves {
        let (path, alias) = match leaf.split_once(" as ") {
            Some((p, a)) => (p, Some(a)),
            None => (leaf.as_str(), None),
        };
        let (mut mapped, std, needs_alloc) = map_path(path, core_only, rewrites);
        remaining |= std;
        alloc |= needs_alloc;
        changed |= mapped != path;
        let old_name = path.rsplit("::").next().unwrap_or(path);
        if let Some(name) = alias {
            let _ = write!(mapped, " as {name}");
        } else if mapped.rsplit("::").next() != Some(old_name) {
            let _ = write!(mapped, " as {old_name}");
        }
        targets.push(mapped);
    }
    if changed {
        // Only split plain private imports. Attributes, docs and visibility
        // belong to the original item and must cover all its branches.
        let replacement = if targets.len() == 1 {
            targets.remove(0)
        } else if item.syntax().text().to_string() == format!("use {raw};")
            && targets.iter().all(|t| !t.starts_with("::") && t.contains("::"))
        {
            for target in &targets {
                let Some((root, tail)) = target.split_once("::") else { return (true, false) };
                groups.entry(root).or_default().push(tail.to_owned());
            }
            groups.into_iter().map(|(root, items)| {
                if items.len() == 1 { format!("{root}::{}", items[0]) }
                else { format!("{root}::{{{}}}", items.join(", ")) }
            }).collect::<Vec<_>>().join(";\nuse ")
        } else {
            format!("{{{}}}", targets.join(", "))
        };
        let range = tree.syntax().text_range();
        edits.push(SpanEdit { start: range.start().into(), end: range.end().into(), replacement });
    }
    (remaining, alloc)
}

fn is_editable_path(node: &syntax::SyntaxNode) -> bool {
    !node.parent().is_some_and(|p| p.kind() == SyntaxKind::PATH)
        && !node.ancestors().any(|a| matches!(a.kind(), SyntaxKind::USE | SyntaxKind::ATTR | SyntaxKind::MACRO_CALL))
}

/// Replace only the matched names. Generic arguments have their own paths,
/// and are visited independently with disjoint ranges.
fn rewrite_path(
    path: &ast::Path,
    src: &str,
    core_only: bool,
    rewrites: &[(&str, &str)],
    edits: &mut Vec<SpanEdit>,
) -> (bool, bool) {
    let mut names = Vec::new();
    for seg in path.segments() {
        let Some(name) = seg.name_ref() else { break };
        names.push(name);
        if seg.generic_arg_list().is_some() || seg.parenthesized_arg_list().is_some() {
            break;
        }
    }
    let Some(first) = names.first() else { return (false, false) };
    let parts: Vec<_> = names.iter().map(|n| n.text().to_string()).collect();
    let head = parts.join("::");
    let (mapped, remaining, alloc) = map_path(&head, core_only, rewrites);
    if head != mapped {
        let mut target: Vec<_> = mapped.split("::").collect();
        let mut len = names.len();
        while len > 1 && target.len() > 1 && target.last().copied() == Some(parts[len - 1].as_str()) {
            len -= 1;
            target.pop();
        }
        let start: usize = first.syntax().text_range().start().into();
        let end: usize = names[len - 1].syntax().text_range().end().into();
        if src[start..end].contains('/') {
            return (true, false);
        }
        edits.push(SpanEdit { start, end, replacement: target.join("::") });
    }
    (remaining, alloc)
}

/// Inspect identifier tokens in the final text, including opaque macro
/// arguments and attributes. A string or comment spelling std is harmless.
fn has_std_tokens(src: &str) -> bool {
    let parse = SourceFile::parse(src, Edition::CURRENT);
    if !parse.errors_with_bodies().is_empty() {
        return true;
    }
    let root = parse.tree();
    root.syntax().descendants_with_tokens().filter_map(|e| e.into_token()).any(|t| {
        t.kind() == SyntaxKind::IDENT && matches!(t.text(), "std" | "r#std")
            && !t.parent().is_some_and(|p| p.ancestors().any(|a| is_cfg_test_item(&a)))
    })
}

/// Rewrite one Rust source file to `#![no_std]` (`core::` + `alloc::`), preserving whitespace
/// inside generic arguments and splitting grouped `use std::{...};` imports cleanly.
/// Returns `(rewritten_source, edits_applied, has_remaining_std_use, needs_alloc_extern)`.
pub fn rewrite_rust_no_std_core(src: &str) -> (String, usize, bool, bool) {
    let parse = SourceFile::parse(src, Edition::CURRENT);
    let root = parse.tree();
    let mut edits = Vec::new();
    let mut has_remaining_std = false;
    let mut needs_alloc = false;
    if !parse.errors_with_bodies().is_empty() {
        return (src.to_owned(), 0, true, false);
    }
    let mut alloc_prelude_needed: BTreeSet<&'static str> = BTreeSet::new();
    let mut existing_imports: BTreeSet<String> = BTreeSet::new();
    let local_defs = shadowed_names(&root);
    if local_defs.contains("std") || local_defs.contains("*") {
        return (src.to_owned(), 0, true, false);
    }

    for node in root.syntax().descendants() {
        if node.ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        if let Some(tree) = ast::Use::cast(node).and_then(|u| u.use_tree()) {
            let mut leaves = Vec::new();
            flatten_use_tree("", &tree, &mut leaves);
            for leaf in leaves {
                if let Some(id) = leaf.rsplit("::").next().and_then(|p| p.split(" as ").last()) {
                    existing_imports.insert(id.trim().to_owned());
                }
            }
        }
    }

    for node in root.syntax().descendants() {
        if node.ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        if node.kind() == SyntaxKind::ATTR {
            let txt = node.text().to_string();
            has_remaining_std |= txt.contains("path") && txt.contains("..");
        } else if let Some(item) = ast::Use::cast(node.clone()) {
            let (remaining, alloc) = rewrite_use(&item, true, &[], &mut edits);
            has_remaining_std |= remaining;
            needs_alloc |= alloc;
        } else if let Some(path) = ast::Path::cast(node.clone()) {
            if !is_editable_path(&node) {
                continue;
            }
            let (remaining, alloc) = rewrite_path(&path, src, true, &[], &mut edits);
            has_remaining_std |= remaining;
            needs_alloc |= alloc;
            if let Some(name) = path.first_segment().and_then(|s| s.name_ref()) {
                let name = name.text().to_string();
                let first_seg = name.as_str();
                if !existing_imports.contains(first_seg) && !local_defs.contains(first_seg) {
                    let import = match first_seg {
                        "Vec" => "vec::Vec",
                        "String" => "string::String",
                        "Box" => "boxed::Box",
                        "ToOwned" => "borrow::ToOwned",
                        "ToString" => "string::ToString",
                        _ => continue,
                    };
                    needs_alloc = true;
                    alloc_prelude_needed.insert(import);
                }
            }
        } else if let Some(mc) = ast::MethodCallExpr::cast(node.clone()) {
            let m = mc.name_ref().map(|n| n.text().to_string()).unwrap_or_default();
            if m == "to_owned" && !existing_imports.contains("ToOwned") {
                needs_alloc = true;
                alloc_prelude_needed.insert("borrow::ToOwned");
            } else if m == "to_string" && !existing_imports.contains("ToString") {
                needs_alloc = true;
                alloc_prelude_needed.insert("string::ToString");
            }
        } else if let Some(mc) = ast::MacroCall::cast(node.clone()) {
            let mname = mc.path().map(|p| p.syntax().text().to_string()).unwrap_or_default();
            let leaf = mname.trim();
            if !existing_imports.contains(leaf) && !local_defs.contains(leaf) {
                if matches!(leaf, "format" | "vec") {
                    needs_alloc = true;
                    alloc_prelude_needed.insert(if leaf == "format" { "format" } else { "vec" });
                } else if matches!(leaf, "println" | "eprintln" | "print" | "eprint" | "thread_local") {
                    has_remaining_std = true;
                }
            }
        } else if let Some(e) = ast::ExternCrate::cast(node) {
            has_remaining_std |= e.name_ref().is_some_and(|n| n.text().to_string() == "std");
        }
    }

    let mut count = edits.len();
    let Some(mut rewritten) = try_apply_span_edits(src, edits) else {
        return (src.to_owned(), 0, true, false);
    };

    has_remaining_std |= has_std_tokens(&rewritten);
    // Imports in the file root are not visible inside inline modules.
    if !alloc_prelude_needed.is_empty()
        && root.syntax().descendants().filter_map(ast::Module::cast)
            .any(|m| m.item_list().is_some() && !is_cfg_test_item(m.syntax()))
    {
        has_remaining_std = true;
    }
    // Inject missing `alloc` prelude imports cleanly right after inner attributes / doc comments!
    if !has_remaining_std && !alloc_prelude_needed.is_empty() {
        let items: Vec<&str> = alloc_prelude_needed.into_iter().collect();
        let use_line = if items.len() == 1 {
            format!("use alloc::{};\n", items[0])
        } else {
            format!("use alloc::{{{}}};\n", items.join(", "))
        };
        let pos = after_header_insert_pos(&rewritten);
        let mut with_use = String::with_capacity(rewritten.len() + use_line.len() + 1);
        with_use.push_str(&rewritten[..pos]);
        if pos != 0 && !with_use.ends_with('\n') {
            with_use.push('\n');
        }
        with_use.push_str(&use_line);
        with_use.push_str(&rewritten[pos..]);
        rewritten = with_use;
        count += 1;
    }

    (rewritten, count, has_remaining_std, needs_alloc)
}

fn after_header_insert_pos(src: &str) -> usize {
    let root = SourceFile::parse(src, Edition::CURRENT).tree();
    for node in root.syntax().children() {
        if ast::Attr::cast(node.clone()).is_some_and(|a| a.excl_token().is_some())
            || ast::DocComment::cast(node.clone()).is_some_and(|d| d.kind().is_inner())
        {
            continue;
        }
        return node.text_range().start().into();
    }
    src.len()
}

fn is_cfg_test_item(node: &syntax::SyntaxNode) -> bool {
    if !matches!(
        node.kind(),
        SyntaxKind::MODULE
            | SyntaxKind::USE
            | SyntaxKind::FN
            | SyntaxKind::IMPL
            | SyntaxKind::MACRO_CALL
            | SyntaxKind::STRUCT
            | SyntaxKind::ENUM
            | SyntaxKind::STATIC
            | SyntaxKind::CONST
    ) {
        return false;
    }
    for attr in node.children().filter_map(ast::Attr::cast) {
        if attr.path().and_then(|path| path.segment()).and_then(|seg| seg.name_ref())
            .is_some_and(|name| name.text() == "test")
            || attr.syntax().text().to_string().split_whitespace().collect::<String>() == "#[cfg(test)]"
        {
            return true;
        }
    }
    false
}

/// Insert `#![cfg_attr(not(test), no_std)]` (and optional `extern crate alloc;`) cleanly after
/// leading crate doc comments (`//!`) and inner attributes (`#![...]`).
pub fn insert_no_std_header(lib_src: &str, add_extern_alloc: bool) -> String {
    let parse = SourceFile::parse(lib_src, Edition::CURRENT);
    if !parse.errors_with_bodies().is_empty() {
        return lib_src.to_owned();
    }
    let root = parse.tree();
    let already_no_std = root.syntax().children().filter_map(ast::Attr::cast).any(|a| {
        let text: String = a.syntax().text().to_string().split_whitespace().collect();
        matches!(text.as_str(), "#![no_std]" | "#![cfg_attr(not(test),no_std)]")
    });
    let already_alloc = root.syntax().children().filter_map(ast::ExternCrate::cast).any(|e| {
        e.rename().is_none() && e.name_ref().is_some_and(|name| name.text().to_string() == "alloc")
    });
    if already_no_std && (!add_extern_alloc || already_alloc) {
        return lib_src.to_owned();
    }
    let pos = after_header_insert_pos(lib_src);
    let mut out = lib_src[..pos].to_owned();
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
    if !already_no_std {
        out.push_str("#![cfg_attr(not(test), no_std)]\n");
    }
    if add_extern_alloc && !already_alloc {
        out.push_str("extern crate alloc;\n");
    }
    out.push_str(&lib_src[pos..]);
    out
}

/// Map a single leaf path under `std::` (e.g. `mem::swap`, `collections::HashMap`, `fs::read`)
/// into its `(target_root, leaf_path)` (`"core"`, `"bstd"`, or `"std"` if still std-only).
fn map_std_leaf(rest: &str) -> (&'static str, String) {
    let mod_name = rest.split("::").next().unwrap_or("");
    if is_std_core_leaf(mod_name, rest) {
        return ("core", rest.to_owned());
    }
    if path_under(rest, "sync::atomic") {
        return ("core", rest.to_owned());
    }
    match rest {
        "collections::HashMap" => ("bstd", "map::HashMap".to_owned()),
        "collections::HashSet" => ("bstd", "set::HashSet".to_owned()),
        "collections::BTreeMap" => ("bstd", "map::BTreeMap".to_owned()),
        "collections::BTreeSet" => ("bstd", "set::BTreeSet".to_owned()),
        "time::Duration" => ("core", "time::Duration".to_owned()),
        "time::Instant" => ("bstd", "clock::Instant".to_owned()),
        "sync::Mutex" => ("bstd", "sync::Lock".to_owned()),
        "sync::RwLock" => ("bstd", "sync::ReadLock".to_owned()),
        "sync::Arc" => ("bstd", "boxed::Arc".to_owned()),
        "rc::Rc" => ("bstd", "boxed::Rc".to_owned()),
        _ => ("std", rest.to_owned()),
    }
}

/// Flatten a `use` tree into individual `(full_path, alias)` leaves so grouped `use std::{...};`
/// imports can be cleanly partitioned into `core::`, `bstd::`, and remaining `std::`.
fn flatten_use_tree(prefix: &str, tree: &ast::UseTree, out: &mut Vec<String>) {
    let seg = tree.path().map(|p| {
        p.syntax()
            .text()
            .to_string()
            .chars()
            .filter(|c| !c.is_whitespace())
            .collect::<String>()
    });
    let combined = match (prefix.is_empty(), seg.as_deref()) {
        (true, Some(s)) => s.to_owned(),
        (false, Some("self")) => prefix.to_owned(),
        (false, Some(s)) => format!("{prefix}::{s}"),
        (_, None) => prefix.to_owned(),
    };
    if let Some(list) = tree.use_tree_list() {
        for child in list.use_trees() {
            flatten_use_tree(&combined, &child, out);
        }
    } else {
        let mut leaf = combined;
        if tree.star_token().is_some() {
            if !leaf.is_empty() {
                leaf.push_str("::*");
            }
        }
        if let Some(rename) = tree.rename() {
            let alias = rename.name().map(|n| n.text().to_string()).unwrap_or_else(|| "_".to_owned());
            let _ = write!(leaf, " as {alias}");
        }
        if !leaf.is_empty() {
            out.push(leaf);
        }
    }
}

/// Rewrite one Rust source file via `syntax::SourceFile::parse` + span-checked edits:
/// - Pass A: splits & rewrites grouped `use std::{...}`, third-party crate paths, `std::` paths,
///   implicit-heap calls (`Vec::new`, `Vec::with_capacity`, `String::new`, `String::with_capacity`,
///   `String::from`, `Box::new`, `Arc::new`, `Rc::new`, `BTreeMap::new`, `BTreeSet::new`,
///   `HashMap::new`, `HashMap::with_capacity`, `HashSet::new`, `"lit".to_string()`, array literal `.to_vec()`,
///   `format!`, `vec!`), and ambient capability calls (`Instant::now()`, `SystemTime::now()`,
///   `env::var("K")`, `rand::thread_rng()`).
/// - Pass B: propagates explicit `alloc` / `cx` / `clock` / `env` / `rng` parameters across the
///   call graph, adds explicit allocator lifetimes (`'a`) + rewrites heap return types, and forwards
///   arguments at intra-crate call sites.
pub fn rewrite_rust_source(
    src: &str,
    crate_rewrites: &[(&str, &str)],
    alloc_strategy: AllocStrategy,
) -> (String, usize, bool) {
    let (pass_a, count_a, has_remaining_std) =
        rewrite_rust_source_expressions(src, crate_rewrites, alloc_strategy);
    let mut bufs = [WorkspaceFile {
        summary_idx: 0,
        crate_ident: "local".to_owned(),
        path: "src/lib.rs".to_owned(),
        src: pass_a,
    }];
    let mut count_b = 0usize;
    // The count is of calls into another crate of the workspace: a one-file workspace has none.
    let cross_crate = propagate_and_rewrite_workspace_capabilities(
        &mut bufs,
        alloc_strategy,
        &mut |_, edits| count_b += edits,
    );
    assert_eq!(cross_crate, 0, "invariant one-crate-rewrite: rewrite_rust_source's one-file workspace forwarded {cross_crate} call(s) into another crate");
    let [file] = bufs;
    (file.src, count_a + count_b, has_remaining_std)
}

/// File-wide conservative guard. A local definition, alias or foreign glob
/// prevents us proving the meaning of an otherwise familiar bare name.
fn shadowed_names(root: &SourceFile) -> BTreeSet<String> {
    let mut shadowed = BTreeSet::new();
    for node in root.syntax().descendants() {
        if node.ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        if node.kind() == SyntaxKind::NAME {
            shadowed.insert(node.text().to_string().trim_start_matches("r#").to_owned());
        } else if let Some(tree) = ast::Use::cast(node).and_then(|u| u.use_tree()) {
            let mut leaves = Vec::new();
            flatten_use_tree("", &tree, &mut leaves);
            for leaf in leaves {
                let path = leaf.trim_start_matches("::");
                if let Some((_, alias)) = path.split_once(" as ") {
                    shadowed.insert(alias.trim_start_matches("r#").to_owned());
                } else if !path.starts_with("std::") && !path.starts_with("alloc::") && !path.starts_with("rand::")
                    && !matches!(path, "bstd::map::HashMap" | "bstd::set::HashSet" | "bstd::map::BTreeMap"
                        | "bstd::set::BTreeSet" | "bstd::boxed::Arc" | "bstd::boxed::Rc")
                {
                    if let Some(name) = path.rsplit("::").next() {
                        shadowed.insert(name.trim_start_matches("r#").to_owned());
                    }
                }
            }
        }
    }
    shadowed
}

/// Pass A: rewrite paths, grouped `use`, direct implicit-alloc expressions, and direct capability
/// calls inside threadable functions without modifying function signatures yet.
fn rewrite_rust_source_expressions(
    src: &str,
    crate_rewrites: &[(&str, &str)],
    alloc_strategy: AllocStrategy,
) -> (String, usize, bool) {
    let parse = SourceFile::parse(src, Edition::CURRENT);
    let root = parse.tree();
    let mut edits = Vec::new();
    let mut has_remaining_std = false;

    if !parse.errors_with_bodies().is_empty() {
        return (src.to_owned(), 0, true);
    }
    let mut collect_imports = BTreeSet::new();
    let shadowed = shadowed_names(&root);
    if shadowed.contains("std") || shadowed.contains("*") {
        return (src.to_owned(), 0, true);
    }
    let alloc_arg = match alloc_strategy {
        AllocStrategy::ExplicitAllocHandle => Some("alloc"),
        AllocStrategy::CxFrameScratch => Some("cx.frame().alloc()"),
        AllocStrategy::KeepAllocForNow => None,
    };
    // Descendants are in source order. Once an expression is replaced,
    // its callee must not receive an independent path edit.
    let mut covered_until = 0usize;
    for node in root.syntax().descendants() {
        let range = node.text_range();
        let start: usize = range.start().into();
        let end: usize = range.end().into();
        if start < covered_until || node.ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        if node.kind() == SyntaxKind::ATTR {
            let txt = node.text().to_string();
            has_remaining_std |= txt.contains("path") && txt.contains("..");
            covered_until = end;
        } else if let Some(item) = ast::Use::cast(node.clone()) {
            has_remaining_std |= rewrite_use(&item, false, crate_rewrites, &mut edits).0;
        } else if let Some(path) = ast::Path::cast(node.clone()) {
            // A qualified macro invocation can name a replaced dependency
            // (e.g. log::info!). Its token tree remains opaque.
            if is_editable_path(&node) || node.parent().is_some_and(|p| p.kind() == SyntaxKind::MACRO_CALL) {
                if let Some(name) = path.first_segment().and_then(|s| s.name_ref()) {
                    if shadowed.contains(&name.text().to_string()) {
                        continue;
                    }
                }
                has_remaining_std |= rewrite_path(&path, src, false, crate_rewrites, &mut edits).0;
            }
        } else if let Some(call) = ast::CallExpr::cast(node.clone()) {
            if enclosing_threadable_fn(&node).is_none() {
                continue;
            }
            let Some(ast::Expr::PathExpr(callee)) = call.expr() else { continue };
            let Some(args) = call.arg_list() else { continue };
            let callee_text = callee.syntax().text().to_string();
            let path: String = callee_text.split_whitespace().collect();
            let head = path.split("::").next().unwrap_or("");
            if shadowed.contains(head) || start != usize::from(callee.syntax().text_range().start()) {
                continue;
            }
            let mut iter = args.args();
            let Some(arg) = iter.next() else {
                if src[start..end].contains('/') {
                    continue;
                }
                let replacement = match (path.as_str(), alloc_arg) {
                    ("Instant::now" | "std::time::Instant::now", _) => "clock.now()".to_owned(),
                    ("SystemTime::now" | "std::time::SystemTime::now", _) => "clock.wall()".to_owned(),
                    ("rand::thread_rng" | "rand::rng" | "thread_rng", _) => "rng".to_owned(),
                    ("Vec::new", Some(a)) => format!("bstd::vec::Vec::new_in({a})"),
                    ("String::new", Some(a)) => format!("bstd::mem::String::new_in({a})"),
                    ("BTreeMap::new", Some(a)) => format!("bstd::map::BTreeMap::new_in({a})"),
                    ("BTreeSet::new", Some(a)) => format!("bstd::set::BTreeSet::new_in({a})"),
                    ("HashMap::new" | "FxHashMap::default", Some(a)) => format!(
                        "bstd::map::Map::new(bstd::map::MapOpts {{ hasher: bstd::hash::FixedState, alloc: {a}, capacity: None }})"
                    ),
                    ("HashSet::new" | "FxHashSet::default", Some(a)) => format!(
                        "bstd::set::Set::new(bstd::set::SetOpts {{ hasher: bstd::hash::FixedState, alloc: {a}, capacity: None }})"
                    ),
                    _ => continue,
                };
                edits.push(SpanEdit { start, end, replacement });
                covered_until = end;
                continue;
            };
            if iter.next().is_some() {
                continue;
            }
            let arg_start: usize = arg.syntax().text_range().start().into();
            let arg_end: usize = arg.syntax().text_range().end().into();
            if src[start..arg_start].contains('/') || src[arg_end..end].contains('/') {
                continue;
            }
            let string = arg.syntax().kind() == SyntaxKind::LITERAL && src[arg_start..arg_end].starts_with('"');
            let (prefix, suffix) = match (path.as_str(), alloc_arg) {
                ("env::var" | "std::env::var", _) if string => ("env.get(&bstd::var!(".to_owned(), "))".to_owned()),
                ("Vec::with_capacity", Some(a)) => ("bstd::vec::Vec::with_capacity_in(".to_owned(), format!(", {a})")),
                ("String::with_capacity", Some(a)) => ("bstd::mem::String::with_capacity_in(".to_owned(), format!(", {a})")),
                ("String::from", Some(a)) if string => ("bstd::mem::String::from_str_in(".to_owned(), format!(", {a})")),
                ("Box::new", Some(a)) => ("bstd::boxed::Box::new_in(".to_owned(), format!(", {a})")),
                ("Arc::new", Some(a)) => ("bstd::boxed::Arc::new_in(".to_owned(), format!(", {a})")),
                ("Rc::new", Some(a)) => ("bstd::boxed::Rc::new_in(".to_owned(), format!(", {a})")),
                ("HashMap::with_capacity", Some(a)) => (
                    format!("bstd::map::Map::new(bstd::map::MapOpts {{ hasher: bstd::hash::FixedState, alloc: {a}, capacity: Some("),
                    ") })".to_owned(),
                ),
                ("HashSet::with_capacity", Some(a)) => (
                    format!("bstd::set::Set::new(bstd::set::SetOpts {{ hasher: bstd::hash::FixedState, alloc: {a}, capacity: Some("),
                    ") })".to_owned(),
                ),
                _ => continue,
            };
            edits.push(SpanEdit { start, end: arg_start, replacement: prefix });
            edits.push(SpanEdit { start: arg_end, end, replacement: suffix });
            covered_until = arg_start;
        } else if let Some(mc) = ast::MethodCallExpr::cast(node.clone()) {
            let Some(a) = alloc_arg else { continue };
            if enclosing_threadable_fn(&node).is_none() || mc.arg_list().is_none_or(|al| al.args().next().is_some()) {
                continue;
            }
            let Some(name) = mc.name_ref() else { continue };
            let Some(recv) = mc.receiver() else { continue };
            let recv_end: usize = recv.syntax().text_range().end().into();
            if src[recv_end..end].contains('/') || start != usize::from(recv.syntax().text_range().start()) {
                continue;
            }
            let method = name.text().to_string();
            if method == "collect" && !shadowed.contains("Vec") {
                if let Some(generic) = mc.generic_arg_list() {
                    let ty: String = generic.syntax().text().to_string().split_whitespace().collect();
                    if matches!(ty.as_str(), "::<Vec<_>>" | "::<std::vec::Vec<_>>" | "::<alloc::vec::Vec<_>>") {
                        edits.push(SpanEdit {
                            start: name.syntax().text_range().start().into(),
                            end,
                            replacement: format!("collect_in({a})"),
                        });
                        // A root import is invisible inside inline modules.
                        // Insert once per scope, after its inner attributes.
                        let Some(scope) = node.ancestors().find(|ancestor| {
                            matches!(ancestor.kind(), SyntaxKind::ITEM_LIST | SyntaxKind::SOURCE_FILE)
                        }) else { return (src.to_owned(), 0, true) };
                        let Some(first) = scope.children().find_map(ast::Item::cast) else {
                            return (src.to_owned(), 0, true);
                        };
                        collect_imports.insert(usize::from(first.syntax().text_range().start()));
                    }
                }
            } else if mc.generic_arg_list().is_none() {
                if matches!(method.as_str(), "to_string" | "to_owned")
                    && recv.syntax().kind() == SyntaxKind::LITERAL && src[start..recv_end].starts_with('"')
                {
                    edits.push(SpanEdit { start, end, replacement: format!("bstd::mem::String::from_str_in({}, {a})", &src[start..recv_end]) });
                    covered_until = end;
                } else if method == "to_vec" && ast::ArrayExpr::cast(recv.syntax().clone()).is_some() {
                    edits.push(SpanEdit { start, end: start, replacement: "bstd::vec::Vec::from_slice_in(&(".to_owned() });
                    edits.push(SpanEdit { start: recv_end, end, replacement: format!("), {a})") });
                }
            }
        } else if let Some(mc) = ast::MacroCall::cast(node.clone()) {
            let Some(a) = alloc_arg else { continue };
            if enclosing_threadable_fn(&node).is_none() {
                continue;
            }
            let Some(path) = mc.path() else { continue };
            let name = path.syntax().text().to_string();
            let Some(tt) = mc.token_tree() else { continue };
            let start: usize = path.syntax().text_range().start().into();
            let open: usize = tt.syntax().text_range().start().into();
            let end: usize = tt.syntax().text_range().end().into();
            if shadowed.contains(name.split("::").next().unwrap_or(""))
                || src[start..open].contains('/') || end.saturating_sub(open) < 2
            {
                continue;
            }
            // Keep the complete token payload including a possible newline
            // terminating a // comment. The item's semicolon is outside tt.
            let inner = &src[open + 1..end - 1];
            let replacement = match name.as_str() {
                "format" | "std::format" | "alloc::format" => format!("bstd::mem::format_in!({a}, {inner})"),
                "vec" | "std::vec" | "alloc::vec" if inner.trim().is_empty() => format!("bstd::vec::Vec::new_in({a})"),
                "vec" | "std::vec" | "alloc::vec" => format!("bstd::vec::vec_in![{a}; {inner}]"),
                _ => continue,
            };
            edits.push(SpanEdit { start, end, replacement });
            covered_until = end;
        }
    }

    for pos in collect_imports {
        edits.push(SpanEdit { start: pos, end: pos, replacement: "use bstd::vec::CollectIn as _;\n".to_owned() });
    }
    let count = edits.len();
    let Some(rewritten) = try_apply_span_edits(src, edits) else {
        return (src.to_owned(), 0, true);
    };
    let remaining = has_remaining_std || has_std_tokens(&rewritten);
    (rewritten, count, remaining)
}

/// Capability or explicit allocator parameter threaded across a crate's call graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum CapParam {
    Alloc,
    Cx,
    Clock,
    Env,
    Rng,
}

impl CapParam {
    const fn param_name(self) -> &'static str {
        match self {
            Self::Alloc => "alloc",
            Self::Cx => "cx",
            Self::Clock => "clock",
            Self::Env => "env",
            Self::Rng => "rng",
        }
    }

    fn param_decl(self, alloc_lt: Option<&str>) -> String {
        match self {
            Self::Alloc => match alloc_lt {
                Some(lt) => format!("alloc: bstd::mem::Alloc<{lt}>"),
                None => "alloc: bstd::mem::Alloc<'_>".to_owned(),
            },
            Self::Cx => "cx: &bstd::Cx".to_owned(),
            Self::Clock => "clock: &bstd::clock::Clock".to_owned(),
            Self::Env => "env: &bstd::env::Env".to_owned(),
            Self::Rng => "rng: &mut bstd::rng::Rng".to_owned(),
        }
    }
}

#[derive(Debug, Clone)]
struct FnCapInfo {
    file_idx: usize,
    summary_idx: usize,
    crate_ident: String,
    fn_start: usize,
    name: String,
    is_pub: bool,
    is_method: bool,
    already_has: BTreeSet<CapParam>,
    needed: BTreeSet<CapParam>,
    /// Intra-crate free-fn calls (`foo(...)` or `mod::foo(...)`).
    free_callees: BTreeSet<String>,
    /// Cross-crate qualified or imported calls `(target_crate_ident, fn_name)`.
    cross_crate_callees: BTreeSet<(String, String)>,
    method_callees: BTreeSet<String>,
}

/// One workspace Rust source file buffered for whole-workspace Pass B propagation.
struct WorkspaceFile {
    summary_idx: usize,
    crate_ident: String,
    path: String,
    src: String,
}

/// Named result of [`rewrite_struct_alloc_fields_into`] (`newtypes-and-named-returns`, rule 85).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StructAllocStats {
    pub structs_changed: usize,
    pub edits_applied: usize,
}

/// Extract `use other_crate::...::item [as alias];` imports in a file for cross-crate call resolution.
fn collect_cross_crate_imports(
    root: &ast::SourceFile,
    known_crates: &BTreeSet<String>,
    own_crate: &str,
    emit: &mut impl FnMut(&str, &str, &str),
) {
    for node in root.syntax().descendants() {
        if node.kind() != SyntaxKind::USE {
            continue;
        }
        let Some(use_item) = ast::Use::cast(node) else { continue };
        let Some(tree) = use_item.use_tree() else { continue };
        let mut leaves = Vec::new();
        flatten_use_tree("", &tree, &mut leaves);
        for leaf in leaves {
            let (path_part, alias_part) = match leaf.split_once(" as ") {
                Some((p, a)) => (p.trim(), Some(a.trim())),
                None => (leaf.trim(), None),
            };
            let cleaned = path_part.strip_prefix("::").unwrap_or(path_part);
            let mut segs = cleaned.split("::");
            let Some(first) = segs.next() else { continue };
            if first == own_crate || !known_crates.contains(first) {
                continue;
            }
            let Some(last) = cleaned.rsplit("::").next() else { continue };
            if last == "*" || !last.starts_with(|c: char| c.is_ascii_lowercase()) {
                continue;
            }
            let local_name = alias_part.unwrap_or(last);
            emit(local_name, first, last);
        }
    }
}

/// Pass B (SOTA 1): whole-workspace cross-crate call-graph fixpoint that:
/// 1. Detects direct capability/allocator uses introduced by Pass A in every threadable function
///    (including `.collect_in(alloc)`),
/// 2. Propagates those parameters upward through both intra-crate AND cross-crate workspace-internal
///    callers (`other_crate::foo(...)` and `use other_crate::foo; foo(...)`) to a fixpoint,
/// 3. Rewrites every affected function's `ParamList`, generic lifetime (`'a` / `'alloc`), and
///    owned-heap return types (`String` / `Vec<T>` / `Box<T>` / `HashMap` / `BTreeMap` / etc.),
/// 4. Forwards the added arguments at every intra-crate and cross-crate call site (passing
///    `bstd::mem::Alloc::global()` at `main` / `#[test]` root boundaries).
///
/// Invokes `on_crate_edit(summary_idx, edits)` for each modified file and returns the total
/// cross-crate call-site rewrites applied.
fn propagate_and_rewrite_workspace_capabilities(
    files: &mut [WorkspaceFile],
    alloc_strategy: AllocStrategy,
    on_crate_edit: &mut impl FnMut(usize, usize),
) -> usize {
    let known_crates: BTreeSet<String> = files.iter().map(|wf| wf.crate_ident.clone()).collect();

    // 1. Collect all threadable functions & per-file cross-crate imports across the workspace.
    let mut modules = BTreeSet::new();
    let mut fns: Vec<FnCapInfo> = Vec::new();
    let mut file_imports: Vec<BTreeMap<String, (String, String)>> = Vec::with_capacity(files.len());

    for (file_idx, wf) in files.iter().enumerate() {
        let summary_idx = &wf.summary_idx;
        let crate_ident = &wf.crate_ident;
        let src = &wf.src;
        let parse = SourceFile::parse(src, Edition::CURRENT);
        if !parse.errors_with_bodies().is_empty() {
            file_imports.push(BTreeMap::new());
            continue;
        }
        let root = parse.tree();
        for module in root.syntax().descendants().filter_map(ast::Module::cast) {
            if let Some(name) = module.name() {
                modules.insert((*summary_idx, name.text().to_string()));
            }
        }
        let mut imports: BTreeMap<String, (String, String)> = BTreeMap::new();
        collect_cross_crate_imports(
            &root,
            &known_crates,
            crate_ident,
            &mut |local, krate, item| {
                imports.insert(local.to_owned(), (krate.to_owned(), item.to_owned()));
            },
        );
        for node in root.syntax().descendants() {
            let Some(func) = ast::Fn::cast(node) else { continue };
            if !is_threadable_fn(&func) {
                continue;
            }
            let Some(name_node) = func.name() else { continue };
            let name = name_node.text().to_string();
            let is_method = func
                .param_list()
                .is_some_and(|pl| pl.self_param().is_some());
            let is_pub = !is_method
                && func
                    .visibility()
                    .is_some_and(|v| v.syntax().text().to_string().trim() == "pub");

            let mut already_has = BTreeSet::new();
            if let Some(plist) = func.param_list() {
                for p in plist.params() {
                    if let Some(pat) = p.pat() {
                        let pname = pat.syntax().text().to_string();
                        let pname = pname.trim().trim_start_matches("mut ").trim();
                        for cap in [CapParam::Alloc, CapParam::Cx, CapParam::Clock, CapParam::Env, CapParam::Rng] {
                            if pname == cap.param_name() {
                                already_has.insert(cap);
                            }
                        }
                    }
                }
            }

            let mut needed = BTreeSet::new();
            let mut free_callees = BTreeSet::new();
            let mut cross_crate_callees = BTreeSet::new();
            let mut method_callees = BTreeSet::new();
            if let Some(body) = func.body() {
                scan_body_caps_and_callees(
                    body.syntax(),
                    alloc_strategy,
                    crate_ident,
                    &known_crates,
                    &imports,
                    &mut needed,
                    &mut free_callees,
                    &mut cross_crate_callees,
                    &mut method_callees,
                );
            }

            fns.push(FnCapInfo {
                file_idx,
                summary_idx: *summary_idx,
                crate_ident: crate_ident.clone(),
                fn_start: func.syntax().text_range().start().into(),
                name,
                is_pub,
                is_method,
                already_has,
                needed,
                free_callees,
                cross_crate_callees,
                method_callees,
            });
        }
        file_imports.push(imports);
    }

    // Build unambiguous lookup tables using borrowed `&str` keys (single pass: `Some(idx)` = unique,
    // `None` = ambiguous).
    let mut free_fn_idx: BTreeMap<(usize, &str), Option<usize>> = BTreeMap::new();
    let mut method_idx: BTreeMap<(usize, &str), Option<usize>> = BTreeMap::new();
    let mut ws_pub_fn_idx: BTreeMap<(&str, &str), Option<usize>> = BTreeMap::new();
    for (idx, f) in fns.iter().enumerate() {
        if !f.is_method {
            free_fn_idx.entry((f.summary_idx, f.name.as_str())).and_modify(|s| *s = None).or_insert(Some(idx));
            if f.is_pub {
                ws_pub_fn_idx.entry((f.crate_ident.as_str(), f.name.as_str())).and_modify(|s| *s = None).or_insert(Some(idx));
            }
        } else if !is_common_std_method(&f.name) {
            method_idx.entry((f.summary_idx, f.name.as_str())).and_modify(|s| *s = None).or_insert(Some(idx));
        }
    }

    // Propagate only newly required parameters. An existing parameter satisfies
    // the demand locally and must never change that function's callers.
    let mut callers = vec![Vec::new(); fns.len()];
    let mut needed_per_fn = vec![BTreeSet::new(); fns.len()];
    let mut work = Vec::new();
    for (idx, f) in fns.iter().enumerate() {
        for &cap in f.needed.difference(&f.already_has) {
            work.push((idx, cap));
        }
        for name in &f.free_callees {
            let leaf = if let Some((module, _)) = name.split_once("::") {
                if !matches!(module, "crate" | "self" | "super")
                    && !modules.contains(&(f.summary_idx, module.to_owned()))
                {
                    continue;
                }
                name.rsplit("::").next().unwrap_or(name)
            } else {
                name.as_str()
            };
            if let Some(&Some(target)) = free_fn_idx.get(&(f.summary_idx, leaf)) {
                callers[target].push(idx);
            }
        }
        for (krate, name) in &f.cross_crate_callees {
            if let Some(&Some(target)) = ws_pub_fn_idx.get(&(krate.as_str(), name.as_str())) {
                callers[target].push(idx);
            }
        }
        for name in &f.method_callees {
            if let Some(&Some(target)) = method_idx.get(&(f.summary_idx, name.as_str())) {
                callers[target].push(idx);
            }
        }
    }
    while let Some((idx, cap)) = work.pop() {
        if !fns[idx].already_has.contains(&cap) && needed_per_fn[idx].insert(cap) {
            work.extend(callers[idx].iter().map(|&caller| (caller, cap)));
        }
    }

    // Map `(file_idx, fn_start)` -> newly added `CapParam`s (excluding already_has).
    let mut added_by_fn: BTreeMap<(usize, usize), BTreeSet<CapParam>> = BTreeMap::new();
    let mut added_by_free_name: BTreeMap<(usize, &str), BTreeSet<CapParam>> = BTreeMap::new();
    let mut added_by_method_name: BTreeMap<(usize, &str), BTreeSet<CapParam>> = BTreeMap::new();
    let mut added_by_ws_pub_fn: BTreeMap<(&str, &str), BTreeSet<CapParam>> = BTreeMap::new();
    for (needed, f) in needed_per_fn.iter().zip(&fns) {
        let added: BTreeSet<CapParam> =
            needed.difference(&f.already_has).copied().collect();
        if added.is_empty() {
            continue;
        }
        added_by_fn.insert((f.file_idx, f.fn_start), added.iter().copied().collect());
        if !f.is_method {
            if matches!(free_fn_idx.get(&(f.summary_idx, f.name.as_str())), Some(Some(_))) {
                added_by_free_name.insert((f.summary_idx, f.name.as_str()), added.iter().copied().collect());
            }
            if f.is_pub && matches!(ws_pub_fn_idx.get(&(f.crate_ident.as_str(), f.name.as_str())), Some(Some(_))) {
                added_by_ws_pub_fn.insert((f.crate_ident.as_str(), f.name.as_str()), added);
            }
        } else if matches!(method_idx.get(&(f.summary_idx, f.name.as_str())), Some(Some(_))) {
            added_by_method_name.insert((f.summary_idx, f.name.as_str()), added);
        }
    }

    if added_by_fn.is_empty() {
        return 0;
    }

    // 3. Emit signature edits + intra-crate & cross-crate call-site argument forwarding.
    let mut cross_crate_rewrites = 0usize;
    let mut staged = Vec::new();

    for (file_idx, (wf, imports)) in files.iter_mut().zip(&file_imports).enumerate() {
        let summary_idx = &wf.summary_idx;
        let crate_ident = &wf.crate_ident;
        let src = &mut wf.src;
        let parse = SourceFile::parse(src, Edition::CURRENT);
        let root = parse.tree();
        if !parse.errors_with_bodies().is_empty() {
            continue;
        }
        let mut edits: Vec<SpanEdit> = Vec::new();
        let shadowed = shadowed_names(&root);

        for node in root.syntax().descendants() {
            if node.kind() == SyntaxKind::FN {
                let Some(func) = ast::Fn::cast(node) else { continue };
                let fn_start: usize = func.syntax().text_range().start().into();
                let Some(added) = added_by_fn.get(&(file_idx, fn_start)) else { continue };
                let Some(plist) = func.param_list() else { continue };
                let Some(rparen) = plist.r_paren_token() else { continue };

                let mut alloc_lt: Option<String> = None;
                if added.contains(&CapParam::Alloc) {
                    if let Some(ret_ty) = func.ret_type().and_then(|r| r.ty()) {
                        let raw_ret = ret_ty.syntax().text().to_string();
                        let chosen_lt = pick_fresh_alloc_lifetime(&func);
                        if let Some(rewritten_ret) = rewrite_owned_type(&raw_ret, &chosen_lt, &shadowed) {
                            if let Some(gpl) = func.generic_param_list() {
                                if let Some(langle) = gpl.l_angle_token() {
                                    let pos: usize = langle.text_range().end().into();
                                    let has_any = gpl.generic_params().next().is_some();
                                    let rep = if has_any {
                                        format!("{chosen_lt}, ")
                                    } else {
                                        chosen_lt.to_owned()
                                    };
                                    edits.push(SpanEdit { start: pos, end: pos, replacement: rep });
                                }
                            } else if let Some(name_tok) = func.name() {
                                let pos: usize = name_tok.syntax().text_range().end().into();
                                edits.push(SpanEdit {
                                    start: pos,
                                    end: pos,
                                    replacement: format!("<{chosen_lt}>"),
                                });
                            }
                            alloc_lt = Some(chosen_lt);
                            let rrange = ret_ty.syntax().text_range();
                            edits.push(SpanEdit {
                                start: rrange.start().into(),
                                end: rrange.end().into(),
                                replacement: rewritten_ret,
                            });
                        }
                    }
                }

                let ins_pos: usize = rparen.text_range().start().into();
                let has_existing = plist.self_param().is_some() || plist.params().next().is_some();
                let decls: Vec<String> = added.iter().map(|c| c.param_decl(alloc_lt.as_deref())).collect();
                let has_trailing_comma = follows_comma(&rparen);
                let text = if !has_existing {
                    decls.join(", ")
                } else if has_trailing_comma {
                    format!(" {}, ", decls.join(", "))
                } else {
                    format!(", {}", decls.join(", "))
                };
                edits.push(SpanEdit { start: ins_pos, end: ins_pos, replacement: text });
            } else if node.kind() == SyntaxKind::CALL_EXPR {
                let Some(call) = ast::CallExpr::cast(node) else { continue };
                let Some(compact) = called_path(&call) else { continue };
                let cleaned = compact.strip_prefix("::").unwrap_or(&compact);
                let leaf = cleaned.rsplit("::").next().unwrap_or(cleaned);
                if let Some((prefix, _)) = cleaned.rsplit_once("::") {
                    let parent_seg = prefix.rsplit("::").next().unwrap_or(prefix);
                    if parent_seg.starts_with(|c: char| c.is_ascii_uppercase()) {
                        continue;
                    }
                }

                // Resolve either cross-crate (`other_crate::...::fn` or imported `use other_crate::fn`)
                // or intra-crate (`fn` / `mod::fn`).
                let first_seg = cleaned.split("::").next().unwrap_or("");
                let (callee_added, is_cross_crate) = if cleaned.contains("::")
                    && first_seg != crate_ident.as_str()
                    && known_crates.contains(first_seg)
                {
                    match added_by_ws_pub_fn.get(&(first_seg, leaf)) {
                        Some(a) => (Some(a), true),
                        None => (None, false),
                    }
                } else if !cleaned.contains("::") {
                    if let Some((target_crate, orig_fn)) = imports.get(leaf) {
                        match added_by_ws_pub_fn.get(&(target_crate.as_str(), orig_fn.as_str())) {
                            Some(a) => (Some(a), true),
                            None => (None, false),
                        }
                    } else {
                        (added_by_free_name.get(&(*summary_idx, leaf)), false)
                    }
                } else if matches!(first_seg, "crate" | "self" | "super")
                    || modules.contains(&(*summary_idx, first_seg.to_owned()))
                {
                    (added_by_free_name.get(&(*summary_idx, leaf)), false)
                } else {
                    (None, false)
                };

                let Some(callee_added) = callee_added else { continue };
                let Some(arg_list) = call.arg_list() else { continue };
                let Some(rparen) = arg_list.r_paren_token() else { continue };
                if let Some(args_str) =
                    format_forwarded_args(call.syntax(), callee_added, file_idx, &added_by_fn)
                {
                    let ins_pos: usize = rparen.text_range().start().into();
                    let has_args = arg_list.args().next().is_some();
                    let has_trailing_comma = follows_comma(&rparen);
                    let text = if !has_args {
                        args_str
                    } else if has_trailing_comma {
                        format!(" {args_str}, ")
                    } else {
                        format!(", {args_str}")
                    };
                    edits.push(SpanEdit { start: ins_pos, end: ins_pos, replacement: text });
                    if is_cross_crate {
                        cross_crate_rewrites += 1;
                    }
                }
            } else if node.kind() == SyntaxKind::METHOD_CALL_EXPR {
                let Some(mc) = ast::MethodCallExpr::cast(node) else { continue };
                let Some(mname_ref) = mc.name_ref() else { continue };
                let mname = mname_ref.text().to_string();
                let Some(callee_added) = added_by_method_name.get(&(*summary_idx, mname.as_str())) else { continue };
                let Some(arg_list) = mc.arg_list() else { continue };
                let Some(rparen) = arg_list.r_paren_token() else { continue };
                if let Some(args_str) =
                    format_forwarded_args(mc.syntax(), callee_added, file_idx, &added_by_fn)
                {
                    let ins_pos: usize = rparen.text_range().start().into();
                    let has_args = arg_list.args().next().is_some();
                    let has_trailing_comma = follows_comma(&rparen);
                    let text = if !has_args {
                        args_str
                    } else if has_trailing_comma {
                        format!(" {args_str}, ")
                    } else {
                        format!(", {args_str}")
                    };
                    edits.push(SpanEdit { start: ins_pos, end: ins_pos, replacement: text });
                }
            }
        }

        if !edits.is_empty() {
            let count = edits.len();
            let Some(rewritten) = try_apply_span_edits(src, edits) else { return 0 };
            staged.push((file_idx, count, rewritten));
        }
    }

    for (idx, count, rewritten) in staged {
        files[idx].src = rewritten;
        on_crate_edit(files[idx].summary_idx, count);
    }
    cross_crate_rewrites
}

/// SOTA 2: Parameterize plain owned-heap structs (`struct Foo { items: Vec<String>, ... }`) with
/// an explicit allocator lifetime `struct Foo<'a>` and `bstd::mem::Alloc<'a>` field types, and
/// update matching inherent `impl<'a> Foo<'a>` blocks in the same file.
///
/// Skips `#[repr(C)]`, `#[repr(transparent)]`, `Serialize`/`Deserialize`/`Copy` derives, structs
/// already carrying `'a` or an `Allocator` parameter, and `#[cfg(test)]` items.
/// Writes the rewritten source into `out` and returns [`StructAllocStats`].
pub fn rewrite_struct_alloc_fields_into(
    src: &str,
    out: &mut impl core::fmt::Write,
) -> StructAllocStats {
    let parse = SourceFile::parse(src, Edition::CURRENT);
    if !parse.errors_with_bodies().is_empty() {
        let _ = out.write_str(src);
        return StructAllocStats::default();
    }
    let root = parse.tree();
    let mut edits: Vec<SpanEdit> = Vec::new();
    let shadowed = shadowed_names(&root);
    let mut parameterized_structs = BTreeSet::new();

    // 1. Inspect structs and rewrite owned-heap fields + add `'a` lifetime param.
    for node in root.syntax().descendants() {
        let Some(st) = ast::Struct::cast(node) else { continue };
        let st_syn = st.syntax();
        if st_syn.ancestors().any(|a| is_cfg_test_item(&a)) || is_cfg_test_item(st_syn) {
            continue;
        }
        // Skip structs nested inside function bodies.
        if st_syn.ancestors().skip(1).any(|a| a.kind() == SyntaxKind::FN) {
            continue;
        }
        let Some(name_tok) = st.name() else { continue };
        let sname = name_tok.text().to_string();

        let attr_txt: String = st
            .syntax()
            .children()
            .filter(|c| c.kind() == SyntaxKind::ATTR)
            .map(|c| c.text().to_string())
            .collect();
        let attr_txt: String = attr_txt.chars().filter(|c| !c.is_whitespace()).collect();
        if attr_txt.contains("repr(")
            || attr_txt.contains("Serialize")
            || attr_txt.contains("Deserialize")
            || attr_txt.contains("Copy")
        {
            continue;
        }

        if let Some(gpl) = st.generic_param_list() {
            let gtxt = gpl.syntax().text().to_string();
            if gtxt.contains("'a") || gtxt.contains("Allocator") || gtxt.contains("Alloc") {
                continue;
            }
        }

        let Some(ast::FieldList::RecordFieldList(rfl)) = st.field_list() else {
            continue;
        };

        let lt = fresh_alloc_lifetime(core::iter::once(st_syn));
        let mut field_edits: Vec<SpanEdit> = Vec::new();
        for field in rfl.fields() {
            if let Some(ty) = field.ty() {
                let raw = ty.syntax().text().to_string();
                if let Some(rewritten) = rewrite_owned_type(&raw, &lt, &shadowed) {
                    let r = ty.syntax().text_range();
                    field_edits.push(SpanEdit {
                        start: r.start().into(),
                        end: r.end().into(),
                        replacement: rewritten,
                    });
                }
            }
        }
        if field_edits.is_empty() {
            continue;
        }

        // Insert `'a` into struct's generic param list.
        if let Some(gpl) = st.generic_param_list() {
            if let Some(langle) = gpl.l_angle_token() {
                let pos: usize = langle.text_range().end().into();
                let has_any = gpl.generic_params().next().is_some();
                let rep = if has_any { format!("{lt}, ") } else { lt.clone() };
                edits.push(SpanEdit { start: pos, end: pos, replacement: rep });
            }
        } else {
            let pos: usize = name_tok.syntax().text_range().end().into();
            edits.push(SpanEdit { start: pos, end: pos, replacement: format!("<{lt}>") });
        }
        edits.extend(field_edits);
        parameterized_structs.insert((st_syn.parent().map(|p| p.text_range().start()), sname));
    }

    if parameterized_structs.is_empty() {
        let _ = out.write_str(src);
        return StructAllocStats::default();
    }

    // 2. Update matching inherent `impl` blocks in the same file (`impl Foo` -> `impl<'a> Foo<'a>`).
    for node in root.syntax().descendants() {
        let Some(imp) = ast::Impl::cast(node) else { continue };
        if imp.trait_().is_some() || imp.syntax().ancestors().any(|a| is_cfg_test_item(&a)) {
            continue;
        }
        let Some(ast::Type::PathType(self_ty)) = imp.self_ty() else { continue };
        let Some(path) = self_ty.path() else { continue };
        let Some(segment) = path.segment() else { continue };
        if path.qualifier().is_some() || segment.coloncolon_token().is_some() {
            continue;
        }
        let Some(name) = segment.name_ref() else { continue };
        let scope = imp.syntax().parent().map(|p| p.text_range().start());
        if !parameterized_structs.contains(&(scope, name.text().to_owned())) {
            continue;
        }
        let lt = fresh_alloc_lifetime(core::iter::once(imp.syntax()));
        if let Some(gpl) = imp.generic_param_list() {
            if let Some(langle) = gpl.l_angle_token() {
                let pos: usize = langle.text_range().end().into();
                let replacement = if gpl.generic_params().next().is_some() { format!("{lt}, ") } else { lt.clone() };
                edits.push(SpanEdit { start: pos, end: pos, replacement });
            }
        } else if let Some(impl_tok) = imp.impl_token() {
            let pos: usize = impl_tok.text_range().end().into();
            edits.push(SpanEdit { start: pos, end: pos, replacement: format!("<{lt}>") });
        }
        if let Some(list) = segment.generic_arg_list() {
            if let Some(open) = list.l_angle_token() {
                let pos: usize = open.text_range().end().into();
                edits.push(SpanEdit { start: pos, end: pos, replacement: format!("{lt}, ") });
            }
        } else {
            let pos: usize = name.syntax().text_range().end().into();
            edits.push(SpanEdit { start: pos, end: pos, replacement: format!("<{lt}>") });
        }
    }

    let edits_applied = edits.len();
    let structs_changed = parameterized_structs.len();
    let Some(rewritten) = try_apply_span_edits(src, edits) else {
        let _ = out.write_str(src);
        return StructAllocStats::default();
    };
    if out.write_str(&rewritten).is_err() {
        return StructAllocStats::default();
    }
    StructAllocStats { structs_changed, edits_applied }
}

fn called_path(call: &ast::CallExpr) -> Option<String> {
    let ast::Expr::PathExpr(expr) = call.expr()? else { return None };
    let path = expr.path()?;
    let mut names = Vec::new();
    for segment in path.segments() {
        names.push(segment.name_ref()?.text().to_string());
    }
    Some(names.join("::"))
}

fn follows_comma(close: &syntax::SyntaxToken) -> bool {
    core::iter::successors(close.prev_sibling_or_token(), |e| e.prev_sibling_or_token())
        .find(|e| !e.kind().is_trivia())
        .is_some_and(|e| e.kind() == SyntaxKind::COMMA)
}

fn format_forwarded_args(
    call_node: &syntax::SyntaxNode,
    callee_added: &BTreeSet<CapParam>,
    file_idx: usize,
    added_by_fn: &BTreeMap<(usize, usize), BTreeSet<CapParam>>,
) -> Option<String> {
    let enclosing = call_node.ancestors().skip(1).find_map(ast::Fn::cast)?;
    let fn_start: usize = enclosing.syntax().text_range().start().into();
    let caller_is_threadable = is_threadable_fn(&enclosing);
    let caller_has_added = added_by_fn.get(&(file_idx, fn_start));

    let mut existing_params: BTreeSet<String> = BTreeSet::new();
    if let Some(plist) = enclosing.param_list() {
        for p in plist.params() {
            if let Some(pat) = p.pat() {
                let pname = pat.syntax().text().to_string();
                existing_params.insert(pname.trim().trim_start_matches("mut ").trim().to_owned());
            }
        }
    }

    let mut args = Vec::with_capacity(callee_added.len());
    for &cap in callee_added {
        let in_scope = existing_params.contains(cap.param_name())
            || (caller_is_threadable && caller_has_added.is_some_and(|s| s.contains(&cap)));
        if in_scope {
            args.push(cap.param_name());
        } else if !caller_is_threadable && cap == CapParam::Alloc {
            // Root boundary (`main` / `#[test]`): supply explicit global allocator handle.
            args.push("bstd::mem::Alloc::global()");
        } else {
            // Non-threadable caller missing a non-global capability: do not emit broken syntax.
            return None;
        }
    }
    Some(args.join(", "))
}

fn record_alloc_arg(arg: &ast::Expr, needed: &mut BTreeSet<CapParam>) {
    if arg.syntax().text() == "alloc" {
        needed.insert(CapParam::Alloc);
    } else if arg.syntax().text() == "cx.frame().alloc()" {
        needed.insert(CapParam::Cx);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-pass body scanner recording direct capability uses and intra/cross-crate callees"
)]
fn scan_body_caps_and_callees(
    body: &syntax::SyntaxNode,
    alloc_strategy: AllocStrategy,
    own_crate: &str,
    known_crates: &BTreeSet<String>,
    imports: &BTreeMap<String, (String, String)>,
    needed: &mut BTreeSet<CapParam>,
    free_callees: &mut BTreeSet<String>,
    cross_crate_callees: &mut BTreeSet<(String, String)>,
    method_callees: &mut BTreeSet<String>,
) {
    // A plain local named rng, env or clock is not evidence for adding a
    // parameter. A let binding takes effect only after its initializer.
    let mut locals = BTreeMap::new();
    for node in body.descendants() {
        // Don't bleed nested `fn` bodies into the outer function.
        if node.kind() == SyntaxKind::FN {
            continue;
        }
        if node.ancestors().skip(1).take_while(|a| *a != *body).any(|a| a.kind() == SyntaxKind::FN) {
            continue;
        }
        if let Some(stmt) = ast::LetStmt::cast(node.clone()) {
            if let (Some(pat), Some(scope)) = (stmt.pat(), node.parent()) {
                for binding in pat.syntax().descendants().filter_map(ast::IdentPat::cast) {
                    if let Some(name) = binding.name() {
                        if matches!(name.text(), "rng" | "env" | "clock") {
                            locals.entry((scope.text_range().start(), name.text().to_owned()))
                                .or_insert(node.text_range().end());
                        }
                    }
                }
            }
            continue;
        }
        let is_local = |name: &str| {
            node.ancestors().filter(|scope| scope.kind() == SyntaxKind::STMT_LIST).any(|scope| {
                locals.get(&(scope.text_range().start(), name.to_owned()))
                    .is_some_and(|&end| end <= node.text_range().start())
            })
        };
        if node.kind() == SyntaxKind::CALL_EXPR {
            let Some(call) = ast::CallExpr::cast(node.clone()) else { continue };
            let Some(compact) = called_path(&call) else { continue };
            let cleaned = compact.strip_prefix("::").unwrap_or(&compact);
            if cleaned.starts_with("bstd::vec::Vec::")
                || cleaned.starts_with("bstd::mem::String::")
                || cleaned.starts_with("bstd::boxed::Box::new_in")
                || cleaned.starts_with("bstd::boxed::Arc::new_in")
                || cleaned.starts_with("bstd::boxed::Rc::new_in")
                || cleaned.starts_with("bstd::map::BTreeMap::new_in")
                || cleaned.starts_with("bstd::set::BTreeSet::new_in")
                || cleaned.starts_with("bstd::map::Map::new")
                || cleaned.starts_with("bstd::set::Set::new")
            {
                if alloc_strategy != AllocStrategy::KeepAllocForNow {
                    if let Some(arg) = call.arg_list().and_then(|al| al.args().last()) {
                        if let ast::Expr::RecordExpr(record) = &arg {
                            if let Some(fields) = record.record_expr_field_list() {
                                for field in fields.fields() {
                                    if field.name_ref().is_some_and(|name| name.text() == "alloc") {
                                        if let Some(value) = field.expr() {
                                            record_alloc_arg(&value, needed);
                                        }
                                    }
                                }
                            }
                        } else {
                            record_alloc_arg(&arg, needed);
                        }
                    }
                }
                continue;
            }
            let leaf = cleaned.rsplit("::").next().unwrap_or(cleaned);
            let is_type_assoc = cleaned
                .rsplit_once("::")
                .is_some_and(|(pfx, _)| pfx.rsplit("::").next().unwrap_or(pfx).starts_with(|c: char| c.is_ascii_uppercase()));
            if !is_type_assoc && !leaf.is_empty() {
                let first_seg = cleaned.split("::").next().unwrap_or("");
                if cleaned.contains("::") && first_seg != own_crate && known_crates.contains(first_seg) {
                    cross_crate_callees.insert((first_seg.to_owned(), leaf.to_owned()));
                } else if !cleaned.contains("::") {
                    if let Some((target_crate, orig_fn)) = imports.get(leaf) {
                        cross_crate_callees.insert((target_crate.clone(), orig_fn.clone()));
                    } else {
                        free_callees.insert(leaf.to_owned());
                    }
                } else {
                    free_callees.insert(cleaned.to_owned());
                }
            }
        } else if node.kind() == SyntaxKind::METHOD_CALL_EXPR {
            let Some(mc) = ast::MethodCallExpr::cast(node.clone()) else { continue };
            let Some(mname_ref) = mc.name_ref() else { continue };
            let mname = mname_ref.text().to_string();
            if mname == "collect_in" {
                if alloc_strategy != AllocStrategy::KeepAllocForNow {
                    if let Some(arg) = mc.arg_list().and_then(|al| al.args().next()) {
                        record_alloc_arg(&arg, needed);
                    }
                }
                continue;
            }
            if let Some(ast::Expr::PathExpr(recv)) = mc.receiver() {
                let rtxt = recv.syntax().text().to_string();
                let rtrim = rtxt.trim();
                if matches!(rtrim, "clock" | "rng" | "env") && is_local(rtrim) {
                    continue;
                }
                if rtrim == "clock" && matches!(mname.as_str(), "now" | "wall" | "after" | "sleep") {
                    needed.insert(CapParam::Clock);
                    continue;
                }
                if rtrim == "env" && matches!(mname.as_str(), "get" | "may_read" | "each") {
                    needed.insert(CapParam::Env);
                    continue;
                }
                if rtrim == "rng" {
                    needed.insert(CapParam::Rng);
                    continue;
                }
            }
            method_callees.insert(mname);
        } else if node.kind() == SyntaxKind::MACRO_CALL {
            let Some(mc) = ast::MacroCall::cast(node) else { continue };
            let mpath = mc.path().map(|p| p.syntax().text().to_string()).unwrap_or_default();
            let compact: String = mpath.chars().filter(|c| !c.is_whitespace()).collect();
            if compact == "bstd::mem::format_in" || compact == "bstd::vec::vec_in" {
                if let Some(tree) = mc.token_tree() {
                    let raw = tree.syntax().text().to_string();
                    let args = raw.get(1..).unwrap_or("").trim_start();
                    if args.starts_with("cx.frame().alloc(),") || args.starts_with("cx.frame().alloc();") {
                        needed.insert(CapParam::Cx);
                    } else if args.starts_with("alloc,") || args.starts_with("alloc;") {
                        needed.insert(CapParam::Alloc);
                    }
                }
            }
        } else if node.kind() == SyntaxKind::PATH_EXPR {
            if node.text().to_string().trim() == "rng" && !is_local("rng") {
                needed.insert(CapParam::Rng);
            }
        }
    }
}

fn is_common_std_method(name: &str) -> bool {
    matches!(
        name,
        "new"
            | "default"
            | "len"
            | "is_empty"
            | "push"
            | "pop"
            | "get"
            | "get_mut"
            | "insert"
            | "remove"
            | "clear"
            | "extend"
            | "contains"
            | "clone"
            | "fmt"
            | "from"
            | "into"
            | "iter"
            | "iter_mut"
            | "into_iter"
            | "next"
            | "map"
            | "filter"
            | "collect"
            | "unwrap"
            | "expect"
            | "ok"
            | "err"
            | "as_str"
            | "as_bytes"
            | "as_slice"
            | "to_string"
            | "to_owned"
            | "to_vec"
            | "read"
            | "write"
            | "flush"
            | "eq"
            | "cmp"
            | "hash"
            | "drop"
    )
}

fn pick_fresh_alloc_lifetime(func: &ast::Fn) -> String {
    let outer = func.syntax().ancestors().find_map(ast::Impl::cast)
        .and_then(|imp| imp.generic_param_list());
    fresh_alloc_lifetime(core::iter::once(func.syntax()).chain(outer.iter().map(|g| g.syntax())))
}

fn fresh_alloc_lifetime<'a>(scopes: impl Iterator<Item = &'a syntax::SyntaxNode>) -> String {
    let mut taken = BTreeSet::new();
    for scope in scopes {
        for token in scope.descendants_with_tokens().filter_map(|e| e.into_token()) {
            if token.kind() == SyntaxKind::LIFETIME_IDENT {
                taken.insert(token.text().to_string());
            }
        }
    }
    let mut candidate = "'a".to_owned();
    if taken.contains(&candidate) {
        candidate = "'alloc".to_owned();
        let mut index = 0usize;
        while taken.contains(&candidate) {
            index += 1;
            candidate = format!("'alloc{index}");
        }
    }
    candidate
}

/// Recursively rewrite an owned-heap return type (`String`, `Vec<T>`, `Box<T>`, `Arc<T>`, `Rc<T>`,
/// `BTreeMap<K, V>`, `BTreeSet<T>`, `HashMap<K, V>`, `HashSet<T>`, nested inside `Result`,
/// `Option`, tuples, etc.) into explicit-allocator `bstd` types parameterized by `bstd::mem::Alloc<lt>`.
/// Returns `None` if no heap container was rewritten.
pub fn rewrite_return_type_with_alloc(ty_text: &str, lt: &str) -> Option<String> {
    rewrite_owned_type(ty_text, lt, &BTreeSet::new())
}

fn rewrite_owned_type(ty_text: &str, lt: &str, shadowed: &BTreeSet<String>) -> Option<String> {
    // Parse a single type and walk only its owned type arguments. In particular,
    // commas inside const expressions, token trees and comments are never separators.
    const PREFIX: &str = "type Output = ";
    let source = format!("{PREFIX}{ty_text};");
    let parse = SourceFile::parse(&source, Edition::CURRENT);
    if !parse.errors().is_empty() {
        return None;
    }
    let root = parse.tree();
    let alias = root.syntax().children().find_map(ast::TypeAlias::cast)?;
    let ty = alias.ty()?;
    if ty.syntax().text().to_string() != ty_text.trim() {
        return None;
    }
    let mut pending = vec![ty];
    let mut edits = Vec::new();
    while let Some(ty) = pending.pop() {
        if matches!(ty.syntax().kind(), SyntaxKind::TUPLE_TYPE | SyntaxKind::PAREN_TYPE) {
            pending.extend(ty.syntax().children().filter_map(ast::Type::cast));
            continue;
        }
        let ast::Type::PathType(pt) = ty else { continue };
        let path = pt.path()?;
        let segment = path.segment()?;
        let Some(name) = segment.name_ref() else { continue };
        let start = usize::from(path.syntax().text_range().start()) - PREFIX.len();
        let end = usize::from(name.syntax().text_range().end()) - PREFIX.len();
        let head = ty_text.get(start..end)?;
        if !head.contains("::") && (shadowed.contains(head) || shadowed.contains("*")) {
            continue;
        }
        let Some(list) = segment.generic_arg_list() else {
            if matches!(head, "String" | "std::string::String" | "alloc::string::String") {
                edits.push(SpanEdit {
                    start,
                    end,
                    replacement: format!("bstd::mem::String<bstd::mem::Alloc<{lt}>>"),
                });
            }
            continue;
        };
        let mut arity = 0;
        for arg in list.generic_args() {
            arity += 1;
            if let ast::GenericArg::TypeArg(arg) = arg {
                pending.push(arg.ty()?);
            }
        }
        let (target, hash) = match (head, arity) {
            ("Vec" | "std::vec::Vec" | "alloc::vec::Vec", 1) => ("bstd::vec::Vec", ""),
            ("Box" | "std::boxed::Box" | "alloc::boxed::Box", 1) => ("bstd::boxed::Box", ""),
            ("Arc" | "std::sync::Arc" | "alloc::sync::Arc", 1) => ("bstd::boxed::Arc", ""),
            ("Rc" | "std::rc::Rc" | "alloc::rc::Rc", 1) => ("bstd::boxed::Rc", ""),
            ("BTreeMap" | "std::collections::BTreeMap" | "alloc::collections::BTreeMap", 2) => ("bstd::map::BTreeMap", ""),
            ("BTreeSet" | "std::collections::BTreeSet" | "alloc::collections::BTreeSet", 1) => ("bstd::set::BTreeSet", ""),
            ("HashMap" | "std::collections::HashMap" | "FxHashMap" | "bstd::map::HashMap", 2) => {
                ("bstd::map::Map", "bstd::hash::FixedState, ")
            }
            ("HashSet" | "std::collections::HashSet" | "FxHashSet" | "bstd::set::HashSet", 1) => {
                ("bstd::set::Set", "bstd::hash::FixedState, ")
            }
            _ => continue,
        };
        let close = list.r_angle_token()?;
        let pos = usize::from(close.text_range().start()) - PREFIX.len();
        let separator = if follows_comma(&close) { " " } else { ", " };
        edits.push(SpanEdit { start, end, replacement: target.to_owned() });
        edits.push(SpanEdit {
            start: pos,
            end: pos,
            replacement: format!("{separator}{hash}bstd::mem::Alloc<{lt}>"),
        });
    }
    if edits.is_empty() { None } else { try_apply_span_edits(ty_text, edits) }
}

fn is_threadable_fn(func: &ast::Fn) -> bool {
    let fname = func.name().map(|n| n.text().to_string()).unwrap_or_default();
    if fname == "main" || fname.is_empty() {
        return false;
    }
    if func.body().is_none() || func.abi().is_some() || func.const_token().is_some() {
        return false;
    }
    // Skip trait impl methods (trait fixes signature).
    for outer in func.syntax().ancestors().skip(1) {
        if outer.kind() == SyntaxKind::TRAIT {
            return false;
        }
        if let Some(imp) = ast::Impl::cast(outer) {
            if imp.trait_().is_some() {
                return false;
            }
            break;
        }
    }
    // Skip `#[test]` or `#[cfg(test)]` functions.
    if func.syntax().ancestors().any(|a| is_cfg_test_item(&a)) {
        return false;
    }
    true
}

/// Find the enclosing threadable non-trait, non-`main`, non-`#[test]` function.
fn enclosing_threadable_fn(node: &syntax::SyntaxNode) -> Option<ast::Fn> {
    for anc in node.ancestors().skip(1) {
        if let Some(func) = ast::Fn::cast(anc) {
            return if is_threadable_fn(&func) { Some(func) } else { None };
        }
    }
    None
}

/// Losslessly rewrite a crate's `Cargo.toml` using `blaze-toml::Document` + `Edit`, the
/// document parsed and edited in `alloc` (scratch: nothing made in it outlives the call).
#[expect(
    clippy::too_many_arguments,
    reason = "single manifest transformation entry point covering normal deps, build deps, bstd features, and blaze C units"
)]
pub fn rewrite_manifest(
    src: &str,
    remove_deps: &[String],
    remove_build_deps: &[String],
    add_bstd: bool,
    bstd_path: Option<&str>,
    bstd_features: &[String],
    extra_blaze_crates: &[String],
    blaze_c_section: Option<&str>,
    alloc: Alloc<'_>,
) -> String {
    // Finish removals first. Their spans belong to the original document only.
    let Ok(Some(mut current)) = Document::with_parsed(src, Limits::CARGO, alloc, |doc| {
        let mut edit = Edit::new_in(doc, alloc);
        for (section, names) in [("dependencies", remove_deps), ("build-dependencies", remove_build_deps)] {
            let Some(table) = doc.root().get(section) else { continue };
            let packages: BTreeSet<&str> = names.iter().map(String::as_str).collect();
            for item in table.children() {
                // Decisions are keyed by package. An unrelated package can reuse a
                // removed package's name as its local alias.
                let package = item.get("package").and_then(|p| p.as_str()).unwrap_or(item.key());
                if packages.contains(package) && edit.remove(item).is_err() {
                    return None;
                }
            }
        }
        match edit.finish() {
            Ok(text) => Some(text.as_str().to_owned()),
            Err(_) => None,
        }
    }) else {
        return src.to_owned();
    };

    let Ok((has_c, features)) = Document::with_parsed(&current, Limits::CARGO, alloc, |doc| {
        let features = doc.root().get("dependencies")
            .and_then(|table| table.get("bstd").or_else(|| table.get("blaze-std")))
            .map(|dep| {
                let mut present = BTreeSet::new();
                let array = dep.get("features").map(|items| {
                    for item in items.children() {
                        if let Some(name) = item.as_str() {
                            present.insert(name.to_owned());
                        }
                    }
                    (items.is_array(), items.span(), items.is_empty())
                });
                (dep.origin(), dep.span(), dep.is_empty(), array, present)
            });
        let has_c = doc.root().get("package")
            .and_then(|item| item.get("metadata"))
            .and_then(|item| item.get("blaze"))
            .and_then(|item| item.get("c"))
            .is_some();
        (has_c, features)
    }) else {
        return src.to_owned();
    };

    // Add only missing features, retaining comments and the spelling of
    // existing entries. Subtables can precede their parent's header.
    if let Some((kind, range, empty, array, mut present)) = features {
        let missing: Vec<String> = bstd_features.iter()
            .filter(|name| add_bstd && present.insert((*name).clone()))
            .map(|name| toml_string(name))
            .collect();
        if !missing.is_empty() {
            use blaze_toml::Origin;
            let values = missing.join(", ");
            if let Some((is_array, span, empty)) = array {
                if !is_array {
                    return src.to_owned();
                }
                let comma = if empty { "" } else { ", " };
                current.insert_str(span.start + 1, &format!("{values}{comma}"));
            } else {
                let entry = format!("features = [{values}]");
                match kind {
                    Origin::Inline => {
                        let comma = if empty { "" } else { ", " };
                        current.insert_str(range.start + 1, &format!("{entry}{comma}"));
                    }
                    Origin::Header => insert_after_header(&mut current, range.end, &entry),
                    Origin::Dotted => {
                        let line = current[..range.start].rfind('\n').map_or(0, |at| at + 1);
                        let key = current[line..range.end].trim_start_matches('\u{feff}').to_owned();
                        let pos = range.end - key.len();
                        current.insert_str(pos, &format!("{key}.{entry}\n"));
                    }
                    Origin::Value => {
                        let version = &current[range.clone()];
                        let spec = format!("{{ version = {version}, {entry} }}");
                        current.replace_range(range, &spec);
                    }
                    Origin::Implicit => return src.to_owned(),
                }
            }
        }
    }

    let Ok((origin, span, mut keys)) = Document::with_parsed(&current, Limits::CARGO, alloc, |doc| {
        if let Some(table) = doc.root().get("dependencies") {
            let keys: BTreeSet<String> = table.children().map(|item| item.key().to_owned()).collect();
            (table.origin(), table.span(), keys)
        } else {
            (blaze_toml::Origin::Implicit, 0..0, BTreeSet::new())
        }
    }) else {
        return src.to_owned();
    };
    let had_entries = !keys.is_empty();
    let mut additions = Vec::new();
    if add_bstd && !keys.contains("blaze-std") && keys.insert("bstd".to_owned()) {
        let mut spec = match bstd_path {
            Some(path) => format!("package = \"blaze-std\", path = {}", toml_string(path)),
            None => "workspace = true".to_owned(),
        };
        if !bstd_features.is_empty() {
            let features: Vec<String> = bstd_features.iter().map(|name| toml_string(name)).collect();
            let _ = write!(spec, ", features = [{}]", features.join(", "));
        }
        additions.push(format!("bstd = {{ {spec} }}"));
    }
    for extra in extra_blaze_crates {
        if keys.insert(extra.clone()) {
            let mut key = blaze_own::String::new_in(alloc);
            blaze_toml::write_key(extra, &mut key);
            additions.push(format!("{} = {{ workspace = true }}", key.as_str()));
        }
    }
    if !additions.is_empty() {
        use blaze_toml::Origin;
        match origin {
            Origin::Header => {
                // Only the parser can tell a header from text in a multiline value.
                // Insert immediately after its physical line, including any comment.
                insert_after_header(&mut current, span.end, &additions.join("\n"));
            }
            Origin::Implicit => {
                current.push_str("\n[dependencies]\n");
                current.push_str(&additions.join("\n"));
                current.push('\n');
            }
            Origin::Dotted => {
                let mut entries = String::new();
                for entry in additions {
                    let _ = writeln!(entries, "dependencies.{entry}");
                }
                let pos = current.strip_prefix('\u{feff}').map_or(0, |_| '\u{feff}'.len_utf8());
                current.insert_str(pos, &entries);
            }
            Origin::Inline => {
                let mut entries = additions.join(", ");
                if had_entries {
                    entries.push_str(", ");
                }
                current.insert_str(span.start + 1, &entries);
            }
            Origin::Value => return src.to_owned(),
        }
    }

    if let Some(section) = blaze_c_section {
        if !has_c {
            current.push_str("\n\n");
            current.push_str(section);
        }
    }
    // Never publish half a transaction if the final combination is invalid.
    match Document::with_parsed(&current, Limits::CARGO, alloc, |_| ()) {
        Ok(()) => current,
        Err(_) => src.to_owned(),
    }
}

fn insert_after_header(text: &mut String, end: usize, entries: &str) {
    let pos = match text[end..].find('\n') {
        Some(offset) => end + offset + 1,
        None => {
            text.push('\n');
            text.len()
        }
    };
    text.insert_str(pos, &format!("{entries}\n"));
}

/// A single TOML basic string, also usable as a quoted key. Rust's debug
/// escaping uses \xNN and \u{...}, which TOML does not accept.
pub(crate) fn toml_string(value: &str) -> String {
    let mut quoted = String::from("\"");
    for ch in value.chars() {
        match ch {
            '"' => quoted.push_str("\\\""),
            '\\' => quoted.push_str("\\\\"),
            '\n' => quoted.push_str("\\n"),
            '\r' => quoted.push_str("\\r"),
            '\t' => quoted.push_str("\\t"),
            '\0'..='\u{8}' | '\u{b}' | '\u{c}' | '\u{e}'..='\u{1f}' | '\u{7f}' => {
                let _ = write!(quoted, "\\u{:04X}", ch as u32);
            }
            other => quoted.push(other),
        }
    }
    quoted.push('"');
    quoted
}
