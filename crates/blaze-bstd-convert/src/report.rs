//! Human-readable Markdown/terminal reports and strict JSON reports (`blaze-json`).

use alloc::{borrow::ToOwned, format, string::String, vec::Vec};

use blaze_data::{Map, ToValue, Value};
use blaze_json::{BytesAs, KeyOrder, Style, WriteOptions, to_string_in};
use blaze_own::{Alloc, CollectIn, String as OwnString};

use crate::{
    analyze::WorkspaceAnalysis,
    catalog::{DepDisposition, lookup_crate},
    questions::Question,
    rewrite::ConversionResult,
};

// Markdown only formats strings, counts and our own refusal messages into a String.
fn append_line(out: &mut String, args: core::fmt::Arguments<'_>) {
    blaze_own::text::format_into(out, args);
    out.push('\n');
}

/// Render a concise, data-rich Markdown summary of [`WorkspaceAnalysis`].
pub fn render_analysis_markdown(analysis: &WorkspaceAnalysis) -> String {
    let mut out = String::new();
    let total_crates = analysis.crates.len();
    let zero_already = analysis
        .crates
        .iter()
        .filter(|c| c.external_normal_deps().next().is_none())
        .count();
    let zero_direct = analysis
        .crates
        .iter()
        .filter(|c| c.can_reach_zero_external_deps_direct())
        .count();
    let zero_with_decisions = analysis
        .crates
        .iter()
        .filter(|c| c.can_reach_zero_external_deps_with_decisions())
        .count();

    append_line(&mut out, format_args!("# blaze-bstd-convert Analysis Report\n"));
    append_line(&mut out, format_args!("- **Workspace crates**: {total_crates} ({} `.rs` files, {} functions)", analysis.total_rs_files, analysis.total_functions));
    append_line(&mut out, format_args!("- **Crates already at 0 external normal deps**: {zero_already} / {total_crates}"));
    append_line(&mut out, format_args!("- **Crates with direct catalog targets for every external normal dependency**: {zero_direct} / {total_crates}"));
    append_line(&mut out, format_args!("- **Crates covered when including targets requiring decisions**: {zero_with_decisions} / {total_crates}"));
    append_line(&mut out, format_args!("- **Direct ambient IO / effect sites**: {}", analysis.total_effect_sites));
    append_line(&mut out, format_args!("- **Multi-step IO / async functions to compile into sans-IO state machines**: {}", analysis.total_sm_fn_candidates));
    append_line(&mut out, format_args!("- **Implicit-state / mixed-IO structs to split**: {}", analysis.total_sm_struct_candidates));
    append_line(&mut out, format_args!("- **Custom proc-macro crates (recommended for `comptime`/`const` reflection)**: {}", analysis.total_proc_macro_crates));
    append_line(&mut out, format_args!(
        "- **C/C++ interop crates (`bindgen`/`cc`/`cmake`/`cxx`/`pkg-config`, recommended for `blaze::c::import!` / `blaze::cpp::import!`)**: {}",
        analysis.total_c_interop_crates
    ));
    append_line(&mut out, format_args!(
        "- **Bare-primitive domain sites (recommended for `bstd::newtype::newtype!` / `bstd::id::id!`)**: {}\n",
        analysis.total_newtype_candidates
    ));

    if analysis.crates.iter().any(|c| !c.advisories.is_empty()) {
        append_line(&mut out, format_args!("## blaze-2026.11 migration advisories\n"));
        for site in analysis.crates.iter().flat_map(|c| &c.advisories) {
            append_line(&mut out, format_args!(
                "- `{}:{}` [{}] {}", site.file, site.line, site.rule, site.detail
            ));
        }
        out.push('\n');
    }

    // External dependency table sorted by usage count.
    let mut deps: Vec<(&String, &alloc::collections::BTreeSet<String>)> =
        analysis.external_dep_users.iter().collect();
    deps.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(b.0)));

    if !deps.is_empty() {
        append_line(&mut out, format_args!("## External Dependencies ({} unique crates)\n", deps.len()));
        append_line(&mut out, format_args!("| Crate | Users | Disposition | `bstd` / `blaze-*` Target |"));
        append_line(&mut out, format_args!("|---|---:|---|---|"));
        for (pkg, users) in deps {
            let (disp, target) = match lookup_crate(pkg) {
                Some(m) => (disposition_label(m.disposition), m.target),
                None => ("unknown (ask)", "user decision"),
            };
            append_line(&mut out, format_args!("| `{pkg}` | {} | {disp} | {target} |", users.len()));
        }
        out.push('\n');
    }

    // Top sans-IO state-machine function candidates.
    let mut sm_fns: Vec<(&str, &crate::analyze::FnAnalysis)> = analysis
        .crates
        .iter()
        .flat_map(|c| {
            c.functions
                .iter()
                .filter(|f| f.is_sm_candidate())
                .map(move |f| (c.name.as_str(), f))
        })
        .collect();
    sm_fns.sort_by(|a, b| b.1.direct_effects.len().cmp(&a.1.direct_effects.len()));

    if !sm_fns.is_empty() {
        append_line(&mut out, format_args!("## Top Sans-IO State-Machine Candidates (showing up to 20 of {})\n", sm_fns.len()));
        append_line(&mut out, format_args!("| Crate | Function | Location | IO Sites | Async | Effects |"));
        append_line(&mut out, format_args!("|---|---|---|---:|---|---|"));
        for (cname, f) in sm_fns.into_iter().take(20) {
            let effs: Vec<&str> = f.transitive_effects.iter().map(|e| e.variant_stem()).collect();
            append_line(&mut out, format_args!(
                "| `{cname}` | `{}` | `{}:{}` | {} | {} | {} |",
                f.qualified_name,
                f.file,
                f.line,
                f.direct_effects.len(),
                if f.is_async { "yes" } else { "no" },
                effs.join(", ")
            ));
        }
        out.push('\n');
    }

    // Custom proc-macro crates.
    let mut pm_crates = analysis
        .crates
        .iter()
        .filter(|c| c.is_proc_macro || !c.proc_macro_entries.is_empty()).peekable();
    if pm_crates.peek().is_some() {
        append_line(&mut out, format_args!("## Custom Proc-Macro Crates -> `comptime` / `const` Reflection\n"));
        for c in pm_crates {
            append_line(&mut out, format_args!("- **`{}`** (`{}`): {} entry point(s)", c.name, c.manifest_path, c.proc_macro_entries.len()));
            for e in &c.proc_macro_entries {
                let label = e.derive_name.as_deref().unwrap_or(&e.fn_name);
                append_line(&mut out, format_args!(
                    "  - `#[{}({})]` at `{}:{}` -> {}",
                    e.kind.as_str(),
                    label,
                    e.file,
                    e.line,
                    e.pattern.comptime_recommendation()
                ));
            }
        }
        out.push('\n');
    }

    // C / C++ interop crates (`bindgen`, `cc`, `cmake`, `cxx`, `autocxx`, `pkg-config`).
    let mut c_crates = analysis
        .crates
        .iter()
        .filter_map(|c| c.c_interop.as_ref().map(|info| (c, info))).peekable();
    if c_crates.peek().is_some() {
        append_line(&mut out, format_args!("## C / C++ Interop Crates -> `blaze::c::import!` / `blaze::cpp::import!`\n"));
        for (c, info) in c_crates {
            let tools: Vec<&str> = info.tools.iter().map(String::as_str).collect();
            append_line(&mut out, format_args!(
                "- **`{}`** (`{}`): tools `{}` -> migration scaffold for `{}` + `[package.metadata.blaze.c]`",
                c.name,
                c.manifest_path,
                tools.join(", "),
                info.import_macro()
            ));
            if !info.headers.is_empty() {
                append_line(&mut out, format_args!("  - headers: `{}`", info.headers.join("`, `")));
            }
            if !info.source_files.is_empty() {
                append_line(&mut out, format_args!("  - sources: {} file(s)", info.source_files.len()));
            }
            if !info.out_dir_includes.is_empty() {
                append_line(&mut out, format_args!("  - `OUT_DIR` includes: `{}`", info.out_dir_includes.join("`, `")));
            }
        }
        out.push('\n');
    }

    // Implicit-state structs.
    let structs = analysis
        .crates
        .iter()
        .flat_map(|c| c.struct_sm_candidates.iter().map(move |s| (c.name.as_str(), s)));
    if analysis.total_sm_struct_candidates > 0 {
        append_line(&mut out, format_args!("## Implicit-State / Mixed-IO Structs (showing up to 20 of {})\n", analysis.total_sm_struct_candidates));
        for (cname, s) in structs.take(20) {
            append_line(&mut out, format_args!(
                "- `{cname}::{}` (`{}:{}`): {} (IO fields: {}, phase: {}, bools: {}, options: {})",
                s.name,
                s.file,
                s.line,
                s.reason(),
                s.io_fields.len(),
                s.phase_fields.len(),
                s.bool_flag_fields.len(),
                s.option_fields.len()
            ));
        }
        out.push('\n');
    }

    out
}

/// Render [`Question`]s as clean Markdown for review by a human or agent.
pub fn render_questions_markdown(questions: &[Question]) -> String {
    let mut out = String::new();
    append_line(&mut out, format_args!("# Conversion Decisions Needed ({} questions)\n", questions.len()));
    for (idx, q) in questions.iter().enumerate() {
        append_line(&mut out, format_args!("## {}. `{}` [{}]\n", idx + 1, q.id, q.category.as_str()));
        append_line(&mut out, format_args!("{}\n", q.prompt));
        if !q.affected.is_empty() {
            append_line(&mut out, format_args!("Affected (sample):"));
            for item in q.affected.iter().take(8) {
                append_line(&mut out, format_args!("- {item}"));
            }
            if q.affected.len() > 8 {
                append_line(&mut out, format_args!("- ... and {} more", q.affected.len().saturating_sub(8)));
            }
            out.push('\n');
        }
        for opt in &q.options {
            let rec = if opt.recommended { " *(Recommended)*" } else { "" };
            append_line(&mut out, format_args!("- **`{}`**{rec}: {} — {}", opt.key, opt.label, opt.impact));
        }
        out.push('\n');
    }
    out
}

/// Render [`ConversionResult`] scoreboard as Markdown.
pub fn render_conversion_markdown(res: &ConversionResult) -> String {
    let mut out = String::new();
    let total = res.crate_summaries.len();
    append_line(&mut out, format_args!("# blaze-bstd-convert Conversion Scoreboard\n"));
    append_line(&mut out, format_args!("- **Crates converted**: {total}"));
    append_line(&mut out, format_args!(
        "- **Crates at 0 external normal deps**: {} -> **{}** / {total}",
        res.crates_at_zero_before, res.crates_at_zero_after
    ));
    append_line(&mut out, format_args!(
        "- **Total external normal dependency edges**: {} -> **{}**",
        res.total_external_edges_before, res.total_external_edges_after
    ));
    append_line(&mut out, format_args!("- **Explicit sans-IO state machines compiled**: {}", res.total_lifted_machines));
    append_line(&mut out, format_args!("- **Mixed-IO / implicit-state structs split**: {}", res.total_refactored_structs));
    append_line(&mut out, format_args!("- **Structs with converted collection fields**: {}", res.total_parameterized_structs));
    append_line(&mut out, format_args!(
        "- **Cross-crate capability/allocator call sites forwarded**: {}",
        res.total_cross_crate_call_rewrites
    ));
    append_line(&mut out, format_args!("- **Custom proc-macro `comptime` scaffolds emitted**: {}", res.total_comptime_scaffolds));
    append_line(&mut out, format_args!(
        "- **C/C++ `blaze::c::import!` / `blaze::cpp::import!` scaffolds emitted**: {}",
        res.total_c_interop_scaffolds
    ));
    append_line(&mut out, format_args!(
        "- **Explicit `bstd::newtype::newtype!` modules emitted**: {}\n",
        res.total_newtype_scaffolds
    ));

    let changed = res
        .crate_summaries
        .iter()
        .filter(|s| {
            !s.removed_deps.is_empty()
                || !s.lifted_machines.is_empty()
                || !s.refactored_structs.is_empty()
                || s.comptime_scaffold_generated
                || s.c_interop_scaffold_generated
                || s.newtype_scaffold_generated
                || s.graduated_no_std
                || s.added_bstd
                || !s.added_blaze_crates.is_empty()
                || s.ast_edits_applied > 0
        });
    let touched = changed.clone().count();
    if touched != 0 {
        append_line(&mut out, format_args!("## Per-Crate Results ({} touched)\n", touched));
        append_line(&mut out, format_args!("| Crate | Ext Deps | Removed | Kept | AST Edits | Sans-IO SMs | Struct Splits | `no_std` |"));
        append_line(&mut out, format_args!("|---|---|---|---|---:|---:|---:|---|"));
        for s in changed {
            append_line(&mut out, format_args!(
                "| `{}` | {} -> {} | {} | {} | {} | {} | {} | {} |",
                s.crate_name,
                s.external_deps_before,
                s.external_deps_after,
                s.removed_deps.join(", "),
                s.kept_deps.join(", "),
                s.ast_edits_applied,
                s.lifted_machines.len(),
                s.refactored_structs.len(),
                if s.graduated_no_std { "yes" } else { "-" }
            ));
        }
    }

    // Every file whose functions were not lifted, with the refusal that named why: none is
    // dropped from the report (each is a function left as it was written).
    let refused = res
        .crate_summaries
        .iter()
        .flat_map(|s| s.refused_lifts.iter().map(move |r| (s.crate_name.as_str(), r)));
    let refusals = refused.clone().count();
    if refusals != 0 {
        append_line(&mut out, format_args!("\n## Refused Lifts ({})\n", refusals));
        append_line(&mut out, format_args!("| Crate | File | Refusal |"));
        append_line(&mut out, format_args!("|---|---|---|"));
        for (crate_name, r) in refused {
            append_line(&mut out, format_args!("| `{crate_name}` | `{}` | {} |", r.file, r.refusal));
        }
    }
    out
}

/// Serialize [`WorkspaceAnalysis`] summary to strict JSON via `blaze-json`, the document's tree
/// built in `alloc` (scratch: nothing made in it outlives the call).
pub fn render_analysis_json(analysis: &WorkspaceAnalysis, alloc: Alloc<'_>) -> Result<String, crate::ConvertError> {
    let mut root = Map::new_in(alloc);
    root.insert(
        OwnString::from_str_in("crates", alloc),
        analysis.crates.len().to_value(alloc),
    );
    root.insert(
        OwnString::from_str_in("rs_files", alloc),
        analysis.total_rs_files.to_value(alloc),
    );
    root.insert(
        OwnString::from_str_in("functions", alloc),
        analysis.total_functions.to_value(alloc),
    );
    root.insert(
        OwnString::from_str_in("effect_sites", alloc),
        analysis.total_effect_sites.to_value(alloc),
    );
    root.insert(
        OwnString::from_str_in("sm_fn_candidates", alloc),
        analysis.total_sm_fn_candidates.to_value(alloc),
    );
    root.insert(
        OwnString::from_str_in("sm_struct_candidates", alloc),
        analysis.total_sm_struct_candidates.to_value(alloc),
    );
    root.insert(
        OwnString::from_str_in("proc_macro_crates", alloc),
        analysis.total_proc_macro_crates.to_value(alloc),
    );
    root.insert(
        OwnString::from_str_in("c_interop_crates", alloc),
        analysis.total_c_interop_crates.to_value(alloc),
    );

    let advisories = analysis.crates.iter().flat_map(|c| &c.advisories).map(|site| {
        let mut entry = Map::new_in(alloc);
        for (key, text) in [("file", site.file.as_str()), ("rule", site.rule), ("detail", site.detail)] {
            entry.insert(OwnString::from_str_in(key, alloc), Value::Text(OwnString::from_str_in(text, alloc)));
        }
        entry.insert(OwnString::from_str_in("line", alloc), site.line.to_value(alloc));
        Value::Map(entry)
    });
    root.insert(OwnString::from_str_in("advisories", alloc), Value::List(advisories.collect_in(alloc)));

    let deps = analysis
        .external_dep_users
        .iter()
        .map(|(pkg, users)| {
            let mut entry = Map::new_in(alloc);
            entry.insert(
                OwnString::from_str_in("package", alloc),
                Value::Text(OwnString::from_str_in(pkg, alloc)),
            );
            entry.insert(
                OwnString::from_str_in("users", alloc),
                users.len().to_value(alloc),
            );
            let disp = lookup_crate(pkg)
                .map(|m| disposition_label(m.disposition))
                .unwrap_or("unknown");
            entry.insert(
                OwnString::from_str_in("disposition", alloc),
                Value::Text(OwnString::from_str_in(disp, alloc)),
            );
            Value::Map(entry)
        });
    root.insert(
        OwnString::from_str_in("external_deps", alloc),
        Value::List(deps.collect_in(alloc)),
    );

    let opts = WriteOptions {
        keys: KeyOrder::Sorted,
        style: Style::Pretty { indent: 2 },
        bytes: BytesAs::Refuse,
    };
    let out = to_string_in(&Value::Map(root), opts, alloc)
        .map_err(|e| crate::ConvertError::JsonWrite { detail: format!("{e}") })?;
    Ok(out.as_str().to_owned())
}

fn disposition_label(d: DepDisposition) -> &'static str {
    match d {
        DepDisposition::DirectBstd => "direct-bstd",
        DepDisposition::NeedsDecision => "needs-decision",
        DepDisposition::KeepExternal => "keep-external",
        DepDisposition::Unknown => "unknown",
    }
}
