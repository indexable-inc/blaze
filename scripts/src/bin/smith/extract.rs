//! Real-world leaf & 1-hop standalone slice extraction, normalized failure-signature
//! deduplication, and `--add-canary` export formatting for `crates/blaze-ladder/tests/canary_ladder.rs`.
//!
//! Pure `#![blaze::sans_io]` over [`super::slicer::CrateSliceIndex`] (`blaze_zir` + `blaze_surface`).

#![blaze::sans_io]

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
};

use blaze_hash::fnv::fnv1a_64;
use blaze_own::Alloc;
use blaze_zir::Extensions;

use super::slicer::{CrateSliceIndex, SliceItemKind};

fn is_pascal_case_type(ident: &str) -> bool {
    let mut chars = ident.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_uppercase() && chars.any(|c| c.is_ascii_lowercase())
}

/// Configuration for leaf & 1-hop slice extraction over real workspaces or files.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SliceConfig {
    /// Maximum dependency hop depth: `0` = leaf functions only, `1` = 1-hop closure (default).
    pub(crate) max_depth: u8,
    /// Minimum line count for an emitted standalone slice (filters out trivial 1-liners).
    pub(crate) min_lines: usize,
    /// Maximum line count for an emitted standalone slice (keeps slices compact & fast).
    pub(crate) max_lines: usize,
    /// When `true`, synthesize minimal placeholder structs for unresolved PascalCase external
    /// types instead of skipping the slice.
    pub(crate) include_stubs: bool,
    /// Maximum number of slices to emit across a workspace/file walk (`0` = unlimited).
    pub(crate) limit: usize,
    /// Syntax extensions passed to `blaze_zir` (`Extensions::NONE` or `Extensions::ALL_BLAZE`).
    pub(crate) extensions: Extensions,
    /// Whether to include `#[test]` / `#[cfg(test)]` functions as slice targets.
    pub(crate) include_tests: bool,
}

impl Default for SliceConfig {
    fn default() -> Self {
        Self {
            max_depth: 1,
            min_lines: 6,
            max_lines: 120,
            include_stubs: false,
            limit: 0,
            extensions: Extensions::NONE,
            include_tests: false,
        }
    }
}

/// One standalone leaf (`depth == 0`) or 1-hop (`depth == 1`) `.rs` slice extracted from real code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ExtractedSlice {
    pub(crate) source_file: String,
    pub(crate) target_fn: String,
    pub(crate) depth: u8,
    pub(crate) included_items: Vec<String>,
    pub(crate) stubbed_types: Vec<String>,
    pub(crate) line_count: usize,
    pub(crate) source: String,
}

/// Extracts leaf (`depth == 0`) and 1-hop (`depth <= 1`) slices from a single `.rs` source string.
pub(crate) fn extract_slices_from_source(
    file_rel: &str,
    source: &str,
    config: &SliceConfig,
    alloc: Alloc<'_>,
) -> Vec<ExtractedSlice> {
    let mut files = BTreeMap::new();
    files.insert(file_rel.to_owned(), source.to_owned());
    extract_slices_from_crate(&files, config, alloc)
}

/// Extracts leaf (`depth == 0`) and 1-hop (`depth <= 1`) slices across all `.rs` files of a crate.
pub(crate) fn extract_slices_from_crate(
    files: &BTreeMap<String, String>,
    config: &SliceConfig,
    alloc: Alloc<'_>,
) -> Vec<ExtractedSlice> {
    let index = CrateSliceIndex::build(files, config.extensions, alloc);
    let mut slices = Vec::new();
    for i in 0..index.items.len() {
        if index.items[i].kind != SliceItemKind::Fn {
            continue;
        }
        if let Some(slice) = slice_for_fn(&index, i, config) {
            slices.push(slice);
            if config.limit > 0 && slices.len() >= config.limit {
                break;
            }
        }
    }
    slices
}

fn slice_for_fn(
    index: &CrateSliceIndex,
    root_idx: usize,
    config: &SliceConfig,
) -> Option<ExtractedSlice> {
    let root = index.items.get(root_idx)?;
    if root.kind != SliceItemKind::Fn {
        return None;
    }
    if root.is_test_item && !config.include_tests {
        return None;
    }
    let target_fn = root.name.clone()?;

    let mut selected: BTreeSet<usize> = BTreeSet::new();
    selected.insert(root_idx);

    for (i, it) in index.items.iter().enumerate() {
        if it.file_rel == root.file_rel && it.is_std_use {
            selected.insert(i);
        }
    }

    let mut direct_defs: BTreeMap<String, String> = BTreeMap::new();
    let mut unresolved_types: BTreeSet<String> = BTreeSet::new();

    for ident in &root.refs {
        if let Some(def_indices) = index.defs_by_name.get(ident) {
            if config.max_depth == 0 {
                return None;
            }
            let chosen = def_indices
                .iter()
                .copied()
                .find(|&idx| index.items[idx].file_rel == root.file_rel)
                .or_else(|| def_indices.first().copied());
            if let Some(def_idx) = chosen {
                selected.insert(def_idx);
                direct_defs.insert(ident.clone(), index.items[def_idx].file_rel.clone());
            }
        } else if is_pascal_case_type(ident) {
            unresolved_types.insert(ident.clone());
        }
    }

    if config.max_depth >= 1 {
        for (def_name, def_file) in &direct_defs {
            if let Some(impl_indices) = index.impls_by_target.get(def_name) {
                for &impl_idx in impl_indices {
                    let imp_file = &index.items[impl_idx].file_rel;
                    if imp_file == &root.file_rel || imp_file == def_file {
                        selected.insert(impl_idx);
                    }
                }
            }
        }
    }

    if !config.include_stubs && !unresolved_types.is_empty() {
        return None;
    }

    let mut out = String::new();
    let depth = u8::from(!direct_defs.is_empty());
    drop(writeln!(
        out,
        "//! Extracted {depth}-hop slice: `{}::{}`",
        root.file_rel, target_fn
    ));

    let mut stubbed_types = Vec::new();
    if config.include_stubs && !unresolved_types.is_empty() {
        for ty_name in &unresolved_types {
            drop(writeln!(
                out,
                "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\npub struct {ty_name};"
            ));
            stubbed_types.push(ty_name.clone());
        }
        out.push('\n');
    }

    let mut included_items = Vec::new();
    for &idx in &selected {
        let it = &index.items[idx];
        if let Some(name) = &it.name {
            included_items.push(name.clone());
        } else if it.kind == SliceItemKind::Impl && !it.impl_targets.is_empty() {
            included_items.push(format!("impl({})", it.impl_targets.join(",")));
        }
        out.push_str(it.text.trim());
        out.push_str("\n\n");
    }

    if target_fn != "main"
        && !selected.iter().any(|&idx| {
            index.items[idx].kind == SliceItemKind::Fn
                && index.items[idx].name.as_deref() == Some("main")
        })
    {
        out.push_str("fn main() {}\n");
    }

    let line_count = out.lines().count();
    if line_count < config.min_lines || (config.max_lines > 0 && line_count > config.max_lines) {
        return None;
    }

    Some(ExtractedSlice {
        source_file: root.file_rel.clone(),
        target_fn,
        depth,
        included_items,
        stubbed_types,
        line_count,
        source: out,
    })
}

// =============================================================================
// Normalized Failure-Signature Deduplicator (1,000 Slices -> 5 Distinct Bugs)
// =============================================================================

fn signature_parts(kind_tag: &str, raw_output: &str) -> (String, String) {
    let root_line = pick_root_diagnostic_line(raw_output);
    let normalized = scrub_volatile_tokens(root_line);
    let truncated: String = normalized.chars().take(128).collect();
    let hash32 = fnv1a_64(format!("{kind_tag}:{truncated}").as_bytes()) & 0xffff_ffff;
    (format!("{kind_tag}-{hash32:08x}"), truncated)
}

/// Extracts and normalizes the root failure line from compiler/runtime stderr/stdout so transient
/// paths, line/column numbers, hex addresses, and seed IDs collapse into one canonical signature.
pub(crate) fn normalize_failure_signature(kind_tag: &str, raw_output: &str) -> String {
    let (cid, truncated) = signature_parts(kind_tag, raw_output);
    format!("{cid}: {truncated}")
}

/// Computes a short deterministic cluster ID (`<kind_tag>-<8 hex chars>`).
pub(crate) fn failure_cluster_id(kind_tag: &str, raw_output: &str) -> String {
    signature_parts(kind_tag, raw_output).0
}

fn pick_root_diagnostic_line(raw: &str) -> &str {
    for line in raw.lines() {
        let t = line.trim();
        if t.contains("panicked at")
            || t.contains("internal compiler error")
            || t.contains("SIGSEGV")
            || t.contains("SIGABRT")
            || t.contains("SIGBUS")
            || t.contains("CHECKSUM_DIVERGENCE")
            || t.contains("MODE_DIVERGENCE")
        {
            return t;
        }
    }
    for line in raw.lines() {
        let t = line.trim();
        if t.starts_with("error[") || t.starts_with("error:") || t.contains("refused:") {
            return t;
        }
    }
    raw.lines().map(str::trim).find(|l| !l.is_empty()).unwrap_or("empty-output")
}

/// Scrubs volatile paths, `:line:col`, hex addresses (`0x...`), and numeric counters without regex.
fn scrub_volatile_tokens(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut first = true;
    for word in line.split_whitespace() {
        if !first {
            out.push(' ');
        }
        first = false;

        if word.starts_with("/tmp/")
            || word.starts_with("/private/tmp/")
            || word.starts_with("/dev/shm/")
            || word.starts_with("/Volumes/")
            || word.starts_with("/Users/")
            || word.starts_with("/home/")
        {
            if let Some(base) = word.rsplit('/').next() {
                let stem = base.split(':').next().unwrap_or("<file>");
                out.push_str("<path>/");
                out.push_str(stem);
            } else {
                out.push_str("<path>");
            }
            continue;
        }
        if word.starts_with("0x")
            && word.len() > 2
            && word[2..].bytes().all(|b| b.is_ascii_hexdigit())
        {
            out.push_str("<hex>");
            continue;
        }
        if let Some(rs_pos) = word.find(".rs:") {
            out.push_str(&word[..rs_pos + 3]);
            out.push_str(":<loc>");
            continue;
        }
        if !word.is_empty() && word.bytes().all(|b| b.is_ascii_digit()) {
            out.push_str("<n>");
            continue;
        }
        if word
            .strip_suffix("ms")
            .or_else(|| word.strip_suffix("us"))
            .or_else(|| word.strip_suffix("ns"))
            .or_else(|| word.strip_suffix('s'))
            .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        {
            out.push_str("<dur>");
            continue;
        }
        out.push_str(word);
    }
    out
}

/// One deduplicated root bug cluster aggregating identical normalized failure signatures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FailureCluster {
    pub(crate) cluster_id: String,
    pub(crate) signature: String,
    pub(crate) kind_tag: String,
    pub(crate) hits: usize,
    pub(crate) first_example: String,
    pub(crate) examples: Vec<String>,
    pub(crate) sample_source: String,
}

/// Deduplicates failures across parallel fuzz seeds or extracted real-world slices.
#[derive(Debug, Default)]
pub(crate) struct FailureClusterer {
    by_id: BTreeMap<String, FailureCluster>,
}

impl FailureClusterer {
    pub(crate) fn new() -> Self {
        Self { by_id: BTreeMap::new() }
    }

    /// Records one failing seed/slice and returns `(cluster_id, is_new_cluster)`.
    pub(crate) fn record(
        &mut self,
        kind_tag: &str,
        raw_output: &str,
        example_label: &str,
        source: &str,
    ) -> (String, bool) {
        let cluster_id = failure_cluster_id(kind_tag, raw_output);
        let signature = normalize_failure_signature(kind_tag, raw_output);
        if let Some(existing) = self.by_id.get_mut(&cluster_id) {
            existing.hits += 1;
            if existing.examples.len() < 8 {
                existing.examples.push(example_label.to_owned());
            }
            if !source.is_empty() && source.len() < existing.sample_source.len() {
                existing.sample_source = source.to_owned();
            }
            (cluster_id, false)
        } else {
            self.by_id.insert(
                cluster_id.clone(),
                FailureCluster {
                    cluster_id: cluster_id.clone(),
                    signature,
                    kind_tag: kind_tag.to_owned(),
                    hits: 1,
                    first_example: example_label.to_owned(),
                    examples: vec![example_label.to_owned()],
                    sample_source: source.to_owned(),
                },
            );
            (cluster_id, true)
        }
    }

    /// Returns all distinct failure clusters sorted by hit count descending, then cluster ID.
    pub(crate) fn ranked(&self) -> Vec<&FailureCluster> {
        let mut out: Vec<&FailureCluster> = self.by_id.values().collect();
        out.sort_by(|a, b| b.hits.cmp(&a.hits).then_with(|| a.cluster_id.cmp(&b.cluster_id)));
        out
    }

    pub(crate) fn distinct_count(&self) -> usize {
        self.by_id.len()
    }
}

// =============================================================================
// Automatic `--add-canary` Exporter for `crates/blaze-ladder/tests/canary_ladder.rs`
// =============================================================================

/// Target rung format in `crates/blaze-ladder/tests/canary_ladder.rs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CanaryRung {
    /// Rung 0–2 `std` canary (`#![no_main]` + `extern "C" fn main() -> i32`, run via `assert_std_pass`).
    Std,
    /// Rung 3 Blaze 2040 edition canary (`edition = "blaze-2026.11"`, run via `run_no_core`).
    Blaze2040,
}

/// Metadata embedded in an auto-generated `canary_ladder.rs` regression test.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CanaryMeta {
    pub(crate) test_name: String,
    pub(crate) origin: String,
    pub(crate) signature: String,
    pub(crate) rung: CanaryRung,
    pub(crate) expected_exit: i32,
}

/// Formats a minimized reproducer as a drop-in `#[test]` function matching
/// `crates/blaze-ladder/tests/canary_ladder.rs`'s exact harness conventions.
pub(crate) fn format_canary_test(source: &str, meta: &CanaryMeta) -> String {
    let fn_name = sanitize_rust_ident(&meta.test_name);
    let body = adapt_source_for_canary(source, meta.rung);
    let mut out = String::new();
    drop(writeln!(out, "// Auto-exported by `blaze-smith` / `perses --add-canary`"));
    drop(writeln!(out, "// origin: {}", meta.origin.escape_debug()));
    drop(writeln!(out, "// signature: {}", meta.signature.escape_debug()));
    drop(writeln!(out, "#[test]"));
    drop(writeln!(out, "fn {fn_name}() {{"));
    let count = body.split('"').skip(1)
        .map(|suffix| suffix.bytes().take_while(|&b| b == b'#').count())
        .max().unwrap_or(0) + 1;
    if count > 255 || body.contains('\r') {
        drop(writeln!(out, "    const SRC: &str = {body:?};"));
    } else {
        let hashes = "#".repeat(count);
        drop(writeln!(out, "    const SRC: &str = r{hashes}\""));
        out.push_str(body.trim_end());
        out.push('\n');
        drop(writeln!(out, "\"{hashes};"));
    }
    match meta.rung {
        CanaryRung::Std => {
            drop(writeln!(out, "    assert_std_pass(\"{fn_name}\", SRC);"));
        }
        CanaryRung::Blaze2040 => {
            drop(writeln!(
                out,
                "    let got = run_no_core(\"blaze-2026.11\", OverflowChecks::Off, BLAZE_2040_HEAD, SRC);"
            ));
            drop(writeln!(
                out,
                "    assert_eq!(got, Ok({}), \"{fn_name} canary failed: {{got:?}}\");",
                meta.expected_exit
            ));
        }
    }
    drop(writeln!(out, "}}"));
    out
}

fn adapt_source_for_canary(source: &str, rung: CanaryRung) -> String {
    let cleaned = if rung == CanaryRung::Blaze2040 {
        // `run_no_core` prepends `BLAZE_2040_HEAD` (which already contains items), so inner
        // `#![...]` crate attributes in `SRC` would be a syntax error if kept.
        strip_leading_inner_attrs(source)
    } else {
        source.trim().to_owned()
    };
    let trimmed = cleaned.trim();
    if trimmed.contains("pub extern \"C\" fn main()") {
        return trimmed.to_owned();
    }
    let mut out = String::new();
    if rung == CanaryRung::Std && !trimmed.contains("#![no_main]") {
        out.push_str("#![no_main]\n\n");
    }
    if trimmed.contains("fn main()") {
        let renamed = trimmed.replacen("fn main()", "fn repro_entry()", 1);
        out.push_str(&renamed);
        out.push_str(
            "\n\n// SAFETY: exported C entry point for this isolated in-process JIT canary.\n\
             #[unsafe(no_mangle)]\n\
             pub extern \"C\" fn main() -> i32 {\n    repro_entry();\n    0\n}\n",
        );
    } else {
        out.push_str(trimmed);
        out.push_str(
            "\n\n// SAFETY: exported C entry point for this isolated in-process JIT canary.\n\
             #[unsafe(no_mangle)]\n\
             pub extern \"C\" fn main() -> i32 {\n    0\n}\n",
        );
    }
    out
}

fn strip_leading_inner_attrs(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    let mut in_header = true;
    for line in source.lines() {
        let t = line.trim();
        if in_header && (t.is_empty() || t.starts_with("#![") || t.starts_with("//!")) {
            continue;
        }
        in_header = false;
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn sanitize_rust_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 8);
    if !raw.starts_with("canary_") {
        out.push_str("canary_");
    }
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else if !out.ends_with('_') {
            out.push('_');
        }
    }
    while out.ends_with('_') {
        out.pop();
    }
    if out.is_empty() || out == "canary" {
        "canary_minimized_repro".to_owned()
    } else {
        out
    }
}
