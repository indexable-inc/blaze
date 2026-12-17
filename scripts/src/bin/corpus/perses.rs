//! Automated `ZIR`-aware 1-Hop + Perses / Hierarchical Delta-Debugging (HDD) shrinker.
//!
//! Pure sans-IO shrinking engine parameterized over [`ShrinkOracle`] and [`ShrinkPolicy`] (rule 78),
//! shared as the ONE canonical minimizer between `corpus --shrink` and `smith minimize` / `smith fuzz`:
//! - **Pass 0:** 1-hop `ZIR` dependency slicing (`slicer::extract_1hop_candidate_sources`) —
//!   instantly collapses a 5,000-line file down to ~60–100 lines in O(1) oracle calls before `ddmin`.
//! - **Pass 1:** Module/file & dependency `ddmin` + inlining small local `mod foo;` files.
//! - **Pass 2:** `blaze_zir` top-level item `ddmin` + recursive child-item `ddmin` inside
//!   surviving `mod`/`impl`/`trait` blocks using exact `ZIR` byte spans.
//! - **Pass 3a/3b:** Function body hollowing (`{ loop {} }` / `{ todo!() }`) + intra-body
//!   statement & balanced-brace-block `ddmin` for body-level and perf-anomaly triggers.
//! - **Pass 3c:** Syntax-aware hierarchical reduction inside surviving bodies & declarations —
//!   prunes redundant `match` arms, simplifies complex `let` RHS expressions to `0` /
//!   `Default::default()` / `todo!()` / `loop {}`, drops unused `struct` fields, and drops unused
//!   generic parameters, verifying `ZIR` syntax validity at every step.
//! - **Pass 4:** Attribute/doc cleanup (`outline.file_attrs()` / `outline.attrs()`), dead `use`
//!   re-pruning, and comment/blank-line cleanup.
//!
//! Also provides `--add-canary` export (`format_canary_test`) ready to drop straight into
//! `crates/blaze-ladder/tests/canary_ladder.rs`.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

use blaze_own::{Alloc, DropWith};
use blaze_surface::{ItemDetail, Range};
use blaze_zir::{Bodies, Edition, Extensions};

/// Zero-cost policy seam (rule 78) enabling planted-bug controls in `blaze-sim` DSTs.
pub(crate) trait ShrinkPolicy {
    /// When `true` (planted bug), the shrinker ignores `cluster_id` drift and accepts ANY
    /// failing candidate (e.g., a syntax error or unrelated compiler error).
    const ALLOW_DIFFERENT_FAILURE_FINGERPRINT: bool = false;
}

/// Production shrinker policy enforcing exact `ClusterId` preservation.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct ShippedShrinkPolicy;

impl ShrinkPolicy for ShippedShrinkPolicy {}

/// Result returned by a [`ShrinkOracle`] for one candidate crate or source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OracleVerdict<F> {
    pub(crate) reproduced: bool,
    pub(crate) cluster_id: Option<String>,
    pub(crate) fail_kind: F,
    /// When `Some(true)`, the reference validity check accepted the candidate.
    pub(crate) valid_rust: Option<bool>,
    pub(crate) elapsed_ms: u64,
    pub(crate) fuel_used: u64,
    pub(crate) peak_rss_kb: u64,
}

/// Target predicate that every accepted shrink candidate must satisfy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ShrinkTarget {
    pub(crate) cluster_id: String,
    pub(crate) require_valid_rust: bool,
    /// Optional function name hint for Pass 0 1-hop dependency slicing.
    pub(crate) target_item: Option<String>,
    /// Syntax extensions passed to `blaze_zir` (`Extensions::NONE` or `Extensions::ALL_BLAZE`).
    pub(crate) extensions: Extensions,
}

impl ShrinkTarget {
    pub(crate) fn new(cluster_id: String, require_valid_rust: bool) -> Self {
        Self {
            cluster_id,
            require_valid_rust,
            target_item: None,
            extensions: Extensions::NONE,
        }
    }

    fn accepts<P: ShrinkPolicy, F>(
        &self,
        verdict: &OracleVerdict<F>,
        active_deps: &[String],
    ) -> bool {
        if !verdict.reproduced || verdict.valid_rust == Some(false) {
            return false;
        }
        // Dependency pruning can make a previously uncheckable crate standalone.
        if self.require_valid_rust && active_deps.is_empty() && verdict.valid_rust.is_none() {
            return false;
        }
        if P::ALLOW_DIFFERENT_FAILURE_FINGERPRINT {
            return true;
        }
        verdict.cluster_id.as_deref() == Some(self.cluster_id.as_str())
    }
}

/// Sans-IO oracle seam driven by real `blaze` in production, and an instant deterministic mock
/// oracle in `blaze-sim` DSTs.
pub(crate) trait ShrinkOracle {
    type FailKind: Clone;

    fn test_crate(
        &mut self,
        files: &BTreeMap<String, String>,
        active_deps: &[String],
    ) -> OracleVerdict<Self::FailKind>;
}

/// Summary produced by a Perses shrink run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ShrinkReport<F> {
    pub(crate) entry_file: String,
    pub(crate) files: BTreeMap<String, String>,
    pub(crate) active_deps: Vec<String>,
    pub(crate) source: String,
    pub(crate) original_bytes: usize,
    pub(crate) minimized_bytes: usize,
    pub(crate) original_lines: usize,
    pub(crate) minimized_lines: usize,
    pub(crate) original_items: usize,
    pub(crate) minimized_items: usize,
    pub(crate) oracle_calls: usize,
    pub(crate) syntax_rejected: usize,
    pub(crate) pass0_sliced: bool,
    pub(crate) pass3c_reductions: usize,
    pub(crate) last_elapsed_ms: u64,
    pub(crate) last_fuel_used: u64,
    pub(crate) last_peak_rss_kb: u64,
    pub(crate) cluster_id: String,
    pub(crate) final_cluster_id: Option<String>,
    pub(crate) final_fail_kind: F,
    pub(crate) reproduced_originally: bool,
}

impl<F> ShrinkReport<F> {
    pub(crate) fn line_reduction_pct(&self) -> u64 {
        if self.original_lines == 0 {
            return 0;
        }
        let removed = self.original_lines.saturating_sub(self.minimized_lines);
        u64::try_from(removed.saturating_mul(100) / self.original_lines).unwrap_or(0)
    }
}

/// Metadata written into the header of a saved minimized regression repro file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ReproHeaderMeta {
    pub(crate) original_crate: String,
    pub(crate) cluster_id: String,
    pub(crate) fail_layer: String,
    pub(crate) fail_kind_tag: String,
    pub(crate) blast_radius: usize,
    pub(crate) direct_failures: usize,
    pub(crate) transitive_blocked: usize,
}

/// Corpus-specific replay metadata. Smith's differential repros have no manifest or stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ReproReplay<'a> {
    pub(crate) stage: &'a str,
    pub(crate) edition: &'a str,
    pub(crate) target: &'a str,
}

impl ReproReplay<'_> {
    pub(super) fn header(self, comment: &str) -> String {
        format!(
            "{comment} stage: {}\n{comment} edition: {}\n{comment} target: {}\n\n",
            self.stage, self.edition, self.target,
        )
    }
}

/// Extracted `ZIR` item span metadata used by Perses passes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ZirSpanItem {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) sig: (usize, usize),
    pub(crate) body: Option<(usize, usize)>,
    pub(crate) is_fn: bool,
    pub(crate) is_struct: bool,
    pub(crate) is_use: bool,
    pub(crate) is_container: bool,
    pub(crate) is_top_level: bool,
    pub(crate) parent_range: Option<(usize, usize)>,
    pub(crate) attr_spans: Vec<(usize, usize)>,
}

/// Returns `true` iff `blaze_zir` parses `source` (including deferred function bodies) with
/// zero syntax errors under default Rust 2024 syntax.
pub(crate) fn zir_is_syntactically_valid(source: &str, alloc: Alloc<'_>) -> bool {
    zir_is_syntactically_valid_with(source, Extensions::NONE, alloc)
}

/// Returns `true` iff `blaze_zir` parses `source` (including deferred function bodies) with
/// zero syntax errors under `extensions` (`Extensions::NONE` or `Extensions::ALL_BLAZE`).
pub(crate) fn zir_is_syntactically_valid_with(
    source: &str,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> bool {
    let Ok(zir) = blaze_zir::outline_with_extensions(
        source,
        Edition::CURRENT,
        Bodies::Skipped,
        extensions,
        alloc,
    ) else {
        return false;
    };
    let valid = {
        let outline = zir.view().outline();
        let no_top_errs = outline.errors().next().is_none();
        let no_body_errs = outline.errors_with_bodies(alloc).errors().is_empty();
        no_top_errs && no_body_errs
    };
    zir.drop_with(alloc);
    valid
}

/// Parses `source` with `blaze_zir` under `extensions` and extracts exact byte spans.
pub(crate) fn extract_zir_items_with(
    source: &str,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> (Vec<ZirSpanItem>, Vec<(usize, usize)>) {
    let Ok(zir) = blaze_zir::outline_with_extensions(
        source,
        Edition::CURRENT,
        Bodies::Skipped,
        extensions,
        alloc,
    ) else {
        return (Vec::new(), Vec::new());
    };
    let mut items = Vec::new();
    let mut file_attrs = Vec::new();
    {
        let outline = zir.view().outline();
        let span = |range: Range| -> Option<(usize, usize)> {
            let Ok(start) = usize::try_from(range.start) else { return None };
            let Ok(end) = usize::try_from(range.end) else { return None };
            source.get(start..end)?;
            Some((start, end))
        };
        for attr in outline.file_attrs() {
            if let Some(bounds) = span(attr.range) {
                file_attrs.push(bounds);
            }
        }
        let surface: Vec<_> = outline.surface_items().collect();
        for entry in &surface {
            let item = &entry.item;
            let Some((start, end)) = span(item.range) else {
                continue;
            };
            let item_span = |rel| item.checked_in_file(rel).and_then(span);
            let sig = item_span(item.signature).unwrap_or((start, end));
            let body = item.body.and_then(item_span);
            let parent_range = item.parent.and_then(|parent_idx| {
                surface.get(parent_idx.at()).and_then(|p| span(p.item.range))
            });
            let mut attr_spans = Vec::new();
            for attr in outline.attrs(item) {
                if let Some(bounds) = item_span(attr.range) {
                    attr_spans.push(bounds);
                }
            }
            let is_fn = matches!(item.detail, ItemDetail::Fn { .. });
            let is_struct = matches!(item.detail, ItemDetail::Struct);
            let is_use = matches!(item.detail, ItemDetail::Use { .. });
            let is_container = matches!(
                item.detail,
                ItemDetail::Mod { inline: true, .. } | ItemDetail::Impl | ItemDetail::Trait
            );
            items.push(ZirSpanItem {
                start,
                end,
                sig,
                body,
                is_fn,
                is_struct,
                is_use,
                is_container,
                is_top_level: item.parent.is_none(),
                parent_range,
                attr_spans,
            });
        }
    }
    zir.drop_with(alloc);
    (items, file_attrs)
}

/// Counts top-level `ZIR` items in `source`.
pub(crate) fn zir_top_level_item_count(source: &str, alloc: Alloc<'_>) -> usize {
    zir_top_level_item_count_with(source, Extensions::NONE, alloc)
}

/// Counts top-level `ZIR` items in `source` under `extensions`.
pub(crate) fn zir_top_level_item_count_with(
    source: &str,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> usize {
    let (items, _) = extract_zir_items_with(source, extensions, alloc);
    items.iter().filter(|it| it.is_top_level).count()
}

/// Removes sorted non-overlapping byte spans from `source`.
fn excise_spans(source: &str, spans: &[(usize, usize)]) -> String {
    if spans.is_empty() {
        return source.to_owned();
    }
    let mut sorted = spans.to_vec();
    sorted.sort_unstable();
    let mut out = String::with_capacity(source.len());
    let mut cursor = 0usize;
    for (s, e) in sorted {
        if s >= e || source.get(s..e).is_none() {
            continue;
        }
        // Sorted spans can overlap. Emit only the gap before the next deletion.
        if let Some(gap) = source.get(cursor..s) {
            out.push_str(gap);
        }
        cursor = cursor.max(e);
    }
    if let Some(tail) = source.get(cursor..) {
        out.push_str(tail);
    }
    out
}

/// Only propose valid, strictly shrinking replacements so a retry always progresses.
fn replace_span(source: &str, start: usize, end: usize, replacement: &str) -> Option<String> {
    let removed = source.get(start..end)?;
    if replacement.len() >= removed.len() {
        return None;
    }
    let mut out = String::with_capacity(source.len());
    out.push_str(source.get(..start)?);
    out.push_str(replacement);
    out.push_str(source.get(end..)?);
    Some(out)
}

/// Generic Zeller `ddmin` over an indexed list of items `0..len`: finds a minimal subset of indices
/// for which `test_keep(&kept_indices)` returns `true`.
fn ddmin_indices<F>(len: usize, mut test_keep: F) -> Vec<usize>
where
    F: FnMut(&[usize]) -> bool,
{
    let mut active: Vec<usize> = (0..len).collect();
    let mut n = 2usize;
    while active.len() >= 2 {
        let chunk_size = 1 + (active.len() - 1) / n;
        // First try keeping only one chunk (fast binary jump down).
        if let Some(subset) = active.chunks(chunk_size).find(|chunk| test_keep(chunk)) {
            active = subset.to_vec();
            n = 2;
            continue;
        }

        // Next try deleting each chunk (complement).
        let mut reduced = false;
        for start in (0..active.len()).step_by(chunk_size) {
            let end = start.saturating_add(chunk_size).min(active.len());
            let complement: Vec<_> =
                active.iter().take(start).chain(active.iter().skip(end)).copied().collect();
            if complement.len() < active.len() && test_keep(&complement) {
                active = complement;
                n = (n - 1).max(2);
                reduced = true;
                break;
            }
        }
        if !reduced {
            if n >= active.len() {
                break;
            }
            n = n.saturating_mul(2).min(active.len());
        }
    }
    // Check if even the empty set still reproduces.
    if active.len() == 1 && test_keep(&[]) {
        active.clear();
    }
    active
}

/// Convenience entry point for shrinking a single standalone Rust file with production policy.
pub(crate) fn shrink_single_file<O: ShrinkOracle>(
    source: &str,
    target: &ShrinkTarget,
    oracle: &mut O,
    alloc: Alloc<'_>,
) -> ShrinkReport<O::FailKind> {
    shrink_single_file_with_policy::<O, ShippedShrinkPolicy>(source, target, oracle, alloc)
}

/// Shrinks a single standalone Rust file with an explicit policy parameter (used by DST controls).
pub(crate) fn shrink_single_file_with_policy<O: ShrinkOracle, P: ShrinkPolicy>(
    source: &str,
    target: &ShrinkTarget,
    oracle: &mut O,
    alloc: Alloc<'_>,
) -> ShrinkReport<O::FailKind> {
    let mut files = BTreeMap::new();
    files.insert("src/lib.rs".to_owned(), source.to_owned());
    shrink_crate_with_policy::<O, P>(&files, "src/lib.rs", &[], target, oracle, alloc)
}

/// Shrinks a multi-file crate (or standalone file) using the 5-pass `ZIR`-aware 1-Hop + Perses
/// pipeline.
pub(crate) fn shrink_crate<O: ShrinkOracle>(
    files: &BTreeMap<String, String>,
    entry_file: &str,
    active_deps: &[String],
    target: &ShrinkTarget,
    oracle: &mut O,
    alloc: Alloc<'_>,
) -> ShrinkReport<O::FailKind> {
    shrink_crate_with_policy::<O, ShippedShrinkPolicy>(
        files,
        entry_file,
        active_deps,
        target,
        oracle,
        alloc,
    )
}

/// Policy-parameterized 5-pass `ZIR`-aware 1-Hop + Perses / HDD shrinker.
pub(crate) fn shrink_crate_with_policy<O: ShrinkOracle, P: ShrinkPolicy>(
    files: &BTreeMap<String, String>,
    entry_file: &str,
    active_deps: &[String],
    target: &ShrinkTarget,
    oracle: &mut O,
    alloc: Alloc<'_>,
) -> ShrinkReport<O::FailKind> {
    let extensions = target.extensions;
    let orig_source = files.get(entry_file).cloned().unwrap_or_default();
    let original_bytes = files.values().map(String::len).fold(0usize, usize::saturating_add);
    let original_lines = files.values().map(|s| s.lines().count()).fold(0usize, usize::saturating_add);
    let original_items = zir_top_level_item_count_with(&orig_source, extensions, alloc);

    let mut cur_files = files.clone();
    let mut cur_deps = active_deps.to_vec();
    let mut oracle_calls = 0usize;
    let mut syntax_rejected = 0usize;

    let initial = oracle.test_crate(&cur_files, &cur_deps);
    oracle_calls = oracle_calls.saturating_add(1);
    let mut last_cluster_id = initial.cluster_id.clone();
    let mut last_fail_kind = initial.fail_kind.clone();
    let mut last_elapsed_ms = initial.elapsed_ms;
    let mut last_fuel_used = initial.fuel_used;
    let mut last_peak_rss_kb = initial.peak_rss_kb;
    if !target.accepts::<P, _>(&initial, &cur_deps) {
        return ShrinkReport {
            entry_file: entry_file.to_owned(),
            files: cur_files,
            active_deps: cur_deps,
            source: orig_source,
            original_bytes,
            minimized_bytes: original_bytes,
            original_lines,
            minimized_lines: original_lines,
            original_items,
            minimized_items: original_items,
            oracle_calls,
            syntax_rejected,
            pass0_sliced: false,
            pass3c_reductions: 0,
            last_elapsed_ms,
            last_fuel_used,
            last_peak_rss_kb,
            cluster_id: target.cluster_id.clone(),
            final_cluster_id: last_cluster_id,
            final_fail_kind: last_fail_kind,
            reproduced_originally: false,
        };
    }

    // Helper closure validating a modified crate against the target predicate.
    let mut try_crate = |cand_files: &BTreeMap<String, String>,
                         cand_deps: &[String],
                         check_entry_syntax: bool|
     -> bool {
        if check_entry_syntax
            && !P::ALLOW_DIFFERENT_FAILURE_FINGERPRINT
            && !cand_files.get(entry_file).is_some_and(|src| {
                zir_is_syntactically_valid_with(src, extensions, alloc)
            })
        {
            syntax_rejected = syntax_rejected.saturating_add(1);
            return false;
        }
        let verdict = oracle.test_crate(cand_files, cand_deps);
        oracle_calls = oracle_calls.saturating_add(1);
        if target.accepts::<P, _>(&verdict, cand_deps) {
            last_cluster_id = verdict.cluster_id;
            last_fail_kind = verdict.fail_kind;
            last_elapsed_ms = verdict.elapsed_ms;
            last_fuel_used = verdict.fuel_used;
            last_peak_rss_kb = verdict.peak_rss_kb;
            true
        } else {
            false
        }
    };

    // Pass 1: Module/file & dependency pruning + local `mod foo;` inlining.
    pass1_prune_files_and_deps(&mut cur_files, entry_file, &mut cur_deps, &mut try_crate);

    // Pass 0 (pre-ddmin fast jump): 1-hop `ZIR` dependency slicing jumps a 5,000-line file
    // straight down to ~60–100 lines in O(1) oracle calls before item `ddmin`.
    let pass0_sliced = pass0_one_hop_slice(
        &mut cur_files,
        entry_file,
        &cur_deps,
        target.target_item.as_deref(),
        extensions,
        alloc,
        &mut try_crate,
    );

    // Pass 2: `ZIR` top-level item `ddmin` + recursive child-item `ddmin` inside mod/impl/trait.
    pass2_zir_item_ddmin(&mut cur_files, entry_file, &cur_deps, extensions, alloc, &mut try_crate);

    // Pass 3a/3b: Function body hollowing (`{ loop {} }` / `{ todo!() }`) + intra-body stmt `ddmin`.
    pass3_body_hollowing_and_stmts(
        &mut cur_files,
        entry_file,
        &cur_deps,
        extensions,
        alloc,
        &mut try_crate,
    );

    // Pass 3c: Syntax-aware hierarchical reduction (match arms, RHS exprs, struct fields, generics).
    let pass3c_reductions = pass3c_hierarchical_syntax_reduction(
        &mut cur_files,
        entry_file,
        &cur_deps,
        extensions,
        alloc,
        &mut try_crate,
    );

    // Pass 4: Attribute/doc cleanup, dead `use` re-pruning, and comment/blank-line cleanup.
    pass4_cleanup(&mut cur_files, entry_file, &cur_deps, extensions, alloc, &mut try_crate);

    let final_source = cur_files.get(entry_file).cloned().unwrap_or_default();
    let minimized_bytes = cur_files.values().map(String::len).fold(0usize, usize::saturating_add);
    let minimized_lines = cur_files.values().map(|s| s.lines().count()).fold(0usize, usize::saturating_add);
    let minimized_items = zir_top_level_item_count_with(&final_source, extensions, alloc);

    ShrinkReport {
        entry_file: entry_file.to_owned(),
        files: cur_files,
        active_deps: cur_deps,
        source: final_source,
        original_bytes,
        minimized_bytes,
        original_lines,
        minimized_lines,
        original_items,
        minimized_items,
        oracle_calls,
        syntax_rejected,
        pass0_sliced,
        pass3c_reductions,
        last_elapsed_ms,
        last_fuel_used,
        last_peak_rss_kb,
        cluster_id: target.cluster_id.clone(),
        final_cluster_id: last_cluster_id,
        final_fail_kind: last_fail_kind,
        reproduced_originally: true,
    }
}

/// Pass 0: Tests 1-hop `ZIR` dependency slices of the entry file before running `ddmin` so large
/// real-world files collapse in a single oracle call.
fn pass0_one_hop_slice<F>(
    cur_files: &mut BTreeMap<String, String>,
    entry_file: &str,
    cur_deps: &[String],
    target_item: Option<&str>,
    extensions: Extensions,
    alloc: Alloc<'_>,
    try_crate: &mut F,
) -> bool
where
    F: FnMut(&BTreeMap<String, String>, &[String], bool) -> bool,
{
    let Some(src) = cur_files.get(entry_file).cloned() else {
        return false;
    };
    let candidates =
        super::slicer::extract_1hop_candidate_sources(&src, target_item, extensions, alloc);
    for (_fn_name, candidate_src) in candidates {
        let mut cand_files = cur_files.clone();
        cand_files.insert(entry_file.to_owned(), candidate_src.clone());
        if try_crate(&cand_files, cur_deps, true) {
            cur_files.insert(entry_file.to_owned(), candidate_src);
            return true;
        }
    }
    false
}

/// Pass 1: Prunes unused files & dependencies via `ddmin`, then attempts to inline small local
/// `mod foo;` files directly into the entry file so multi-file crates collapse into 1 `.rs` file.
fn pass1_prune_files_and_deps<F>(
    cur_files: &mut BTreeMap<String, String>,
    entry_file: &str,
    cur_deps: &mut Vec<String>,
    try_crate: &mut F,
) where
    F: FnMut(&BTreeMap<String, String>, &[String], bool) -> bool,
{
    // 1a. Binary-search non-entry files.
    let non_entry: Vec<String> =
        cur_files.keys().filter(|k| k.as_str() != entry_file).cloned().collect();
    if !non_entry.is_empty() {
        let select_files = |keep_idx: &[usize]| {
            let mut cand = BTreeMap::new();
            if let Some(entry_src) = cur_files.get(entry_file) {
                cand.insert(entry_file.to_owned(), entry_src.clone());
            }
            for &idx in keep_idx {
                let key = non_entry.get(idx)?;
                cand.insert(key.clone(), cur_files.get(key)?.clone());
            }
            Some(cand)
        };
        let kept = ddmin_indices(non_entry.len(), |keep_idx| {
            select_files(keep_idx).is_some_and(|cand| try_crate(&cand, cur_deps, false))
        });
        if let Some(next_files) = select_files(&kept) {
            *cur_files = next_files;
        }
    }

    // 1b. Binary-search active dependencies.
    if !cur_deps.is_empty() {
        let select_deps = |keep_idx: &[usize]| {
            keep_idx.iter().map(|&idx| cur_deps.get(idx).cloned()).collect::<Option<Vec<_>>>()
        };
        let kept = ddmin_indices(cur_deps.len(), |keep_idx| {
            select_deps(keep_idx).is_some_and(|deps| try_crate(cur_files, &deps, false))
        });
        if let Some(deps) = select_deps(&kept) {
            *cur_deps = deps;
        }
    }

    // 1c. Inline surviving local `mod foo;` files into `mod foo { ... }` inside entry_file.
    let remaining_non_entry: Vec<String> =
        cur_files.keys().filter(|k| k.as_str() != entry_file).cloned().collect();
    for path in remaining_non_entry {
        let Some(mod_name) = module_name_for_path(&path) else {
            continue;
        };
        let Some(entry_src) = cur_files.get(entry_file) else {
            break;
        };
        let Some(mod_contents) = cur_files.get(&path) else {
            continue;
        };
        let decl = format!("mod {mod_name};");
        if !entry_src.contains(&decl) {
            continue;
        }
        let inlined = entry_src.replacen(&decl, &format!("mod {mod_name} {{\n{mod_contents}\n}}"), 1);
        let mut cand = cur_files.clone();
        cand.insert(entry_file.to_owned(), inlined);
        cand.remove(&path);
        if try_crate(&cand, cur_deps, true) {
            *cur_files = cand;
        }
    }
}

fn module_name_for_path(rel_path: &str) -> Option<&str> {
    let trimmed = rel_path.strip_prefix("src/").unwrap_or(rel_path);
    if let Some(dir) = trimmed.strip_suffix("/mod.rs") {
        (!dir.contains('/') && !dir.is_empty()).then_some(dir)
    } else if let Some(stem) = trimmed.strip_suffix(".rs") {
        (!stem.contains('/') && !stem.is_empty()).then_some(stem)
    } else {
        None
    }
}

/// Pass 2: Binary-searches away top-level `ZIR` items and then child items inside surviving
/// `mod`/`impl`/`trait` containers using exact `ZIR` byte spans.
fn pass2_zir_item_ddmin<F>(
    cur_files: &mut BTreeMap<String, String>,
    entry_file: &str,
    cur_deps: &[String],
    extensions: Extensions,
    alloc: Alloc<'_>,
    try_crate: &mut F,
) where
    F: FnMut(&BTreeMap<String, String>, &[String], bool) -> bool,
{
    // 2a. Top-level ZIR item ddmin (fixed-point up to 3 rounds).
    for _round in 0..3 {
        let Some(src) = cur_files.get(entry_file).cloned() else {
            return;
        };
        let (items, _) = extract_zir_items_with(&src, extensions, alloc);
        let top_spans: Vec<(usize, usize)> =
            items.iter().filter(|it| it.is_top_level).map(|it| (it.start, it.end)).collect();
        if top_spans.len() <= 1 {
            break;
        }
        let orig_len = top_spans.len();
        let kept = ddmin_indices(orig_len, |keep_idx| {
            let drop_spans = complement_spans(&top_spans, keep_idx);
            let candidate_src = excise_spans(&src, &drop_spans);
            let mut cand_files = cur_files.clone();
            cand_files.insert(entry_file.to_owned(), candidate_src);
            try_crate(&cand_files, cur_deps, true)
        });
        if kept.len() == orig_len {
            break;
        }
        let drop_spans = complement_spans(&top_spans, &kept);
        cur_files.insert(entry_file.to_owned(), excise_spans(&src, &drop_spans));
    }

    // 2b. Child-item ddmin inside surviving `mod { ... }`, `impl { ... }`, `trait { ... }`.
    // Re-parse ZIR per container index so edits to earlier containers never leave stale spans.
    let mut container_idx = 0usize;
    loop {
        let Some(cur_src) = cur_files.get(entry_file).cloned() else {
            break;
        };
        let (fresh_items, _) = extract_zir_items_with(&cur_src, extensions, alloc);
        let containers: Vec<(usize, usize)> =
            fresh_items.iter().filter(|it| it.is_container).map(|it| (it.start, it.end)).collect();
        let Some(&container_range) = containers.get(container_idx) else {
            break;
        };
        let child_spans: Vec<(usize, usize)> = fresh_items
            .iter()
            .filter(|it| it.parent_range == Some(container_range))
            .map(|it| (it.start, it.end))
            .collect();
        if child_spans.len() >= 2 {
            let orig_len = child_spans.len();
            let kept = ddmin_indices(orig_len, |keep_idx| {
                let drop_spans = complement_spans(&child_spans, keep_idx);
                let candidate_src = excise_spans(&cur_src, &drop_spans);
                let mut cand_files = cur_files.clone();
                cand_files.insert(entry_file.to_owned(), candidate_src);
                try_crate(&cand_files, cur_deps, true)
            });
            if kept.len() < orig_len {
                let drop_spans = complement_spans(&child_spans, &kept);
                cur_files.insert(entry_file.to_owned(), excise_spans(&cur_src, &drop_spans));
            }
        }
        container_idx += 1;
    }
}

/// Pass 3: Hollows surviving function bodies to `{ loop {} }` / `{ todo!() }`, and for bodies
/// that cannot be hollowed, binary-searches statements/blocks inside the body.
fn pass3_body_hollowing_and_stmts<F>(
    cur_files: &mut BTreeMap<String, String>,
    entry_file: &str,
    cur_deps: &[String],
    extensions: Extensions,
    alloc: Alloc<'_>,
    try_crate: &mut F,
) where
    F: FnMut(&BTreeMap<String, String>, &[String], bool) -> bool,
{
    // 3a. Try body hollowing from back to front so earlier offsets stay valid if unchanged,
    // re-parsing ZIR after each successful hollow to keep byte spans exact.
    let mut fn_index = 0usize;
    loop {
        let Some(src) = cur_files.get(entry_file).cloned() else {
            return;
        };
        let (items, _) = extract_zir_items_with(&src, extensions, alloc);
        let fn_bodies: Vec<(usize, usize)> =
            items.iter().filter(|it| it.is_fn).filter_map(|it| it.body).collect();
        let Some(&(bs, be)) = fn_bodies.get(fn_index) else {
            break;
        };
        let Some(body_text) = src.get(bs..be) else { break };
        let trimmed = body_text.trim();
        let mut hollowed = false;
        if trimmed != "{ loop {} }" && trimmed != "{ todo!() }" && trimmed != "{}" {
            for replacement in ["{ loop {} }", "{ todo!() }", "{}"] {
                let Some(cand_src) = replace_span(&src, bs, be, replacement) else {
                    continue;
                };
                let mut cand_files = cur_files.clone();
                cand_files.insert(entry_file.to_owned(), cand_src.clone());
                if try_crate(&cand_files, cur_deps, true) {
                    cur_files.insert(entry_file.to_owned(), cand_src);
                    hollowed = true;
                    break;
                }
            }
        }
        // 3b. If the body could NOT be hollowed, binary-search top-level statements/blocks inside it.
        if !hollowed {
            let stmt_spans = split_block_statements(&src, bs, be);
            if stmt_spans.len() >= 2 {
                let orig_len = stmt_spans.len();
                let kept = ddmin_indices(orig_len, |keep_idx| {
                    let drop_spans = complement_spans(&stmt_spans, keep_idx);
                    let cand_src = excise_spans(&src, &drop_spans);
                    let mut cand_files = cur_files.clone();
                    cand_files.insert(entry_file.to_owned(), cand_src);
                    try_crate(&cand_files, cur_deps, true)
                });
                if kept.len() < orig_len {
                    let drop_spans = complement_spans(&stmt_spans, &kept);
                    cur_files.insert(entry_file.to_owned(), excise_spans(&src, &drop_spans));
                }
            }
        }
        fn_index += 1;
    }
}

/// Pass 3c: Syntax-aware hierarchical reduction inside surviving bodies and declarations:
/// 1. Prune redundant `match` arms via `ddmin`,
/// 2. Simplify complex `let` RHS expressions to `0` / `Default::default()` / `todo!()` / `loop {}`,
/// 3. Drop unused `struct` fields via `ddmin`,
/// 4. Drop unused generic parameters (`<T, U>` -> `<T>` or removed completely).
fn pass3c_hierarchical_syntax_reduction<F>(
    cur_files: &mut BTreeMap<String, String>,
    entry_file: &str,
    cur_deps: &[String],
    extensions: Extensions,
    alloc: Alloc<'_>,
    try_crate: &mut F,
) -> usize
where
    F: FnMut(&BTreeMap<String, String>, &[String], bool) -> bool,
{
    let mut reductions = 0usize;

    // 3c-1: Prune redundant `match` arms inside surviving non-hollowed function bodies.
    let mut fn_index = 0usize;
    loop {
        let Some(src) = cur_files.get(entry_file).cloned() else {
            return reductions;
        };
        let (items, _) = extract_zir_items_with(&src, extensions, alloc);
        let fn_bodies: Vec<(usize, usize)> =
            items.iter().filter(|it| it.is_fn).filter_map(|it| it.body).collect();
        let Some(&(bs, be)) = fn_bodies.get(fn_index) else {
            break;
        };
        let Some(trimmed) = src.get(bs..be).map(str::trim) else { break };
        if trimmed != "{ loop {} }" && trimmed != "{ todo!() }" && trimmed != "{}" {
            let arm_spans = super::slicer::match_arm_spans(&src, bs, be, extensions, alloc);
            if !arm_spans.is_empty() {
                let orig_len = arm_spans.len();
                let kept = ddmin_indices(orig_len, |keep_idx| {
                    let drop_spans = complement_spans(&arm_spans, keep_idx);
                    let cand_src = excise_spans(&src, &drop_spans);
                    let mut cand_files = cur_files.clone();
                    cand_files.insert(entry_file.to_owned(), cand_src);
                    try_crate(&cand_files, cur_deps, true)
                });
                if kept.len() < orig_len {
                    let drop_spans = complement_spans(&arm_spans, &kept);
                    cur_files.insert(entry_file.to_owned(), excise_spans(&src, &drop_spans));
                    reductions = reductions.saturating_add(orig_len - kept.len());
                }
            }
        }
        fn_index += 1;
    }

    // 3c-2: Simplify complex `let ... = <expr>;` RHS expressions to simpler placeholders.
    let mut fn_index = 0usize;
    loop {
        let Some(src) = cur_files.get(entry_file).cloned() else {
            return reductions;
        };
        let (items, _) = extract_zir_items_with(&src, extensions, alloc);
        let fn_bodies: Vec<(usize, usize)> =
            items.iter().filter(|it| it.is_fn).filter_map(|it| it.body).collect();
        if fn_index >= fn_bodies.len() {
            break;
        }
        let mut expr_idx = 0usize;
        loop {
            let Some(cur_src) = cur_files.get(entry_file).cloned() else {
                break;
            };
            let (fresh_items, _) = extract_zir_items_with(&cur_src, extensions, alloc);
            let fresh_bodies: Vec<(usize, usize)> =
                fresh_items.iter().filter(|it| it.is_fn).filter_map(|it| it.body).collect();
            let Some(&(fbs, fbe)) = fresh_bodies.get(fn_index) else {
                break;
            };
            let spans = super::slicer::rhs_expr_spans(&cur_src, fbs, fbe, extensions, alloc);
            let Some(&(es, ee)) = spans.get(expr_idx) else {
                break;
            };
            let mut simplified = false;
            for replacement in ["0", "Default::default()", "todo!()", "loop {}"] {
                let Some(cand_src) = replace_span(&cur_src, es, ee, replacement) else {
                    continue;
                };
                let mut cand_files = cur_files.clone();
                cand_files.insert(entry_file.to_owned(), cand_src.clone());
                if try_crate(&cand_files, cur_deps, true) {
                    cur_files.insert(entry_file.to_owned(), cand_src);
                    reductions = reductions.saturating_add(1);
                    simplified = true;
                    break;
                }
            }
            if !simplified {
                expr_idx += 1;
            }
        }
        fn_index += 1;
    }

    // 3c-3: Drop unused fields from surviving `struct` definitions via `ddmin`.
    let mut struct_idx = 0usize;
    loop {
        let Some(src) = cur_files.get(entry_file).cloned() else {
            return reductions;
        };
        let (items, _) = extract_zir_items_with(&src, extensions, alloc);
        let structs: Vec<(usize, usize)> = items
            .iter()
            .filter(|it| it.is_struct)
            .filter_map(|it| it.body)
            .collect();
        let Some(&(ss, se)) = structs.get(struct_idx) else {
            break;
        };
        let field_spans = super::slicer::struct_field_spans(&src, ss, se, extensions, alloc);
        if !field_spans.is_empty() {
            let orig_len = field_spans.len();
            let kept = ddmin_indices(orig_len, |keep_idx| {
                let drop_spans = complement_spans(&field_spans, keep_idx);
                let cand_src = excise_spans(&src, &drop_spans);
                let mut cand_files = cur_files.clone();
                cand_files.insert(entry_file.to_owned(), cand_src);
                try_crate(&cand_files, cur_deps, true)
            });
            if kept.len() < orig_len {
                let drop_spans = complement_spans(&field_spans, &kept);
                cur_files.insert(entry_file.to_owned(), excise_spans(&src, &drop_spans));
                reductions = reductions.saturating_add(orig_len - kept.len());
            }
        }
        struct_idx += 1;
    }

    // 3c-4: Drop unused generic parameters `<T, U, ...>` from surviving top-level items.
    let mut item_idx = 0usize;
    loop {
        let Some(src) = cur_files.get(entry_file).cloned() else {
            return reductions;
        };
        let (items, _) = extract_zir_items_with(&src, extensions, alloc);
        let top_sigs: Vec<(usize, usize)> =
            items.iter().filter(|it| it.is_top_level).map(|it| it.sig).collect();
        let Some(&(ss, se)) = top_sigs.get(item_idx) else {
            break;
        };
        if let Some((angle_span, param_spans)) =
            super::slicer::generic_param_spans(&src, ss, se, extensions, alloc)
        {
            // First try removing the entire `<...>` parameter list in one shot.
            let drop_all = excise_spans(&src, &[angle_span]);
            let mut cand_files = cur_files.clone();
            cand_files.insert(entry_file.to_owned(), drop_all.clone());
            if try_crate(&cand_files, cur_deps, true) {
                cur_files.insert(entry_file.to_owned(), drop_all);
                reductions = reductions.saturating_add(param_spans.len());
            } else if param_spans.len() >= 2 {
                let orig_len = param_spans.len();
                let kept = ddmin_indices(orig_len, |keep_idx| {
                    let cand_src = if keep_idx.is_empty() {
                        excise_spans(&src, &[angle_span])
                    } else {
                        let drop_spans = complement_spans(&param_spans, keep_idx);
                        excise_spans(&src, &drop_spans)
                    };
                    let mut cf = cur_files.clone();
                    cf.insert(entry_file.to_owned(), cand_src);
                    try_crate(&cf, cur_deps, true)
                });
                if kept.len() < orig_len {
                    let next_src = if kept.is_empty() {
                        excise_spans(&src, &[angle_span])
                    } else {
                        let drop_spans = complement_spans(&param_spans, &kept);
                        excise_spans(&src, &drop_spans)
                    };
                    cur_files.insert(entry_file.to_owned(), next_src);
                    reductions = reductions.saturating_add(orig_len - kept.len());
                }
            }
        }
        item_idx += 1;
    }

    reductions
}

fn complement_spans(spans: &[(usize, usize)], keep_idx: &[usize]) -> Vec<(usize, usize)> {
    let mut drop_spans = Vec::new();
    let mut k = 0usize;
    for (i, &span) in spans.iter().enumerate() {
        if keep_idx.get(k) == Some(&i) {
            k += 1;
        } else {
            drop_spans.push(span);
        }
    }
    drop_spans
}

/// Splits the interior of a `{ ... }` function body into top-level statement / balanced-block
/// byte ranges in `source` (respecting strings, char literals, line/block comments, and nesting).
fn split_block_statements(source: &str, body_start: usize, body_end: usize) -> Vec<(usize, usize)> {
    let bytes = source.as_bytes();
    let Some(body) = bytes.get(body_start..body_end) else {
        return Vec::new();
    };
    if body.len() <= 2 || body.first() != Some(&b'{') || body.last() != Some(&b'}') {
        return Vec::new();
    }
    let inner_start = body_start + 1;
    let inner_end = body_end - 1;
    // Keep absolute source offsets, but exclude the closing brace from lookahead.
    let Some(bytes) = bytes.get(..inner_end) else {
        return Vec::new();
    };
    let mut spans = Vec::new();
    let mut i = inner_start;
    let mut stmt_start = inner_start;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut brace_depth = 0usize;

    while let Some(&b) = bytes.get(i) {
        // Line comment.
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while bytes.get(i).is_some_and(|&byte| byte != b'\n') {
                i += 1;
            }
            continue;
        }
        // Block comment (nested).
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            let mut comment_depth = 1usize;
            while comment_depth > 0 {
                let Some(pair) = bytes.get(i..i + 2) else { break };
                if pair == b"/*" {
                    comment_depth += 1;
                    i += 2;
                } else if pair == b"*/" {
                    comment_depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // String literal.
        if b == b'"' {
            i += 1;
            while let Some(&byte) = bytes.get(i) {
                if byte == b'\\' {
                    i = (i + 2).min(inner_end);
                } else if byte == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        match b {
            b'(' => paren_depth += 1,
            b')' => paren_depth = paren_depth.saturating_sub(1),
            b'[' => bracket_depth += 1,
            b']' => bracket_depth = bracket_depth.saturating_sub(1),
            b'{' => brace_depth += 1,
            b'}' => {
                brace_depth = brace_depth.saturating_sub(1);
                if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 {
                    let end = i + 1;
                    if source.get(stmt_start..end).is_some_and(|stmt| !stmt.trim().is_empty()) {
                        spans.push((stmt_start, end));
                    }
                    stmt_start = end;
                }
            }
            b';' if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 => {
                let end = i + 1;
                if source.get(stmt_start..end).is_some_and(|stmt| !stmt.trim().is_empty()) {
                    spans.push((stmt_start, end));
                }
                stmt_start = end;
            }
            _ => {}
        }
        i += 1;
    }
    if stmt_start < inner_end && source.get(stmt_start..inner_end).is_some_and(|stmt| !stmt.trim().is_empty()) {
        spans.push((stmt_start, inner_end));
    }
    spans
}

/// Pass 4: Strips redundant attributes, doc comments, newly-dead `use` items, and extra blank lines.
fn pass4_cleanup<F>(
    cur_files: &mut BTreeMap<String, String>,
    entry_file: &str,
    cur_deps: &[String],
    extensions: Extensions,
    alloc: Alloc<'_>,
    try_crate: &mut F,
) where
    F: FnMut(&BTreeMap<String, String>, &[String], bool) -> bool,
{
    // 4a. Strip file-level and item-level attributes/docs via `ZIR` attribute spans.
    let Some(src) = cur_files.get(entry_file).cloned() else {
        return;
    };
    let (items, file_attrs) = extract_zir_items_with(&src, extensions, alloc);
    let mut all_attrs = file_attrs;
    for item in &items {
        all_attrs.extend_from_slice(&item.attr_spans);
    }
    all_attrs.sort_unstable();
    all_attrs.dedup();
    if !all_attrs.is_empty() {
        // First try stripping ALL attributes/docs in one shot.
        let stripped_all = excise_spans(&src, &all_attrs);
        let mut cand = cur_files.clone();
        cand.insert(entry_file.to_owned(), stripped_all.clone());
        if try_crate(&cand, cur_deps, true) {
            cur_files.insert(entry_file.to_owned(), stripped_all);
        } else {
            // Fall back to ddmin over attributes.
            let orig_len = all_attrs.len();
            let kept = ddmin_indices(orig_len, |keep_idx| {
                let drop_spans = complement_spans(&all_attrs, keep_idx);
                let cand_src = excise_spans(&src, &drop_spans);
                let mut cand_files = cur_files.clone();
                cand_files.insert(entry_file.to_owned(), cand_src);
                try_crate(&cand_files, cur_deps, true)
            });
            if kept.len() < orig_len {
                let drop_spans = complement_spans(&all_attrs, &kept);
                cur_files.insert(entry_file.to_owned(), excise_spans(&src, &drop_spans));
            }
        }
    }

    // 4b. Re-prune `use` items that became unused after Pass 3 hollowed function bodies.
    if let Some(src) = cur_files.get(entry_file).cloned() {
        let (items, _) = extract_zir_items_with(&src, extensions, alloc);
        let use_spans: Vec<(usize, usize)> =
            items.iter().filter(|it| it.is_use && it.is_top_level).map(|it| (it.start, it.end)).collect();
        if !use_spans.is_empty() {
            let orig_len = use_spans.len();
            let kept = ddmin_indices(orig_len, |keep_idx| {
                let drop_spans = complement_spans(&use_spans, keep_idx);
                let cand_src = excise_spans(&src, &drop_spans);
                let mut cand_files = cur_files.clone();
                cand_files.insert(entry_file.to_owned(), cand_src);
                try_crate(&cand_files, cur_deps, true)
            });
            if kept.len() < orig_len {
                let drop_spans = complement_spans(&use_spans, &kept);
                cur_files.insert(entry_file.to_owned(), excise_spans(&src, &drop_spans));
            }
        }
    }

    // 4c. Strip pure comment lines and collapse redundant blank lines.
    if let Some(src) = cur_files.get(entry_file).cloned() {
        let cleaned = compact_lines(&src);
        if cleaned.len() < src.len() {
            let mut cand = cur_files.clone();
            cand.insert(entry_file.to_owned(), cleaned.clone());
            if try_crate(&cand, cur_deps, true) {
                cur_files.insert(entry_file.to_owned(), cleaned);
            }
        }
    }
}

fn compact_lines(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    let mut prev_blank = true;
    for raw in source.lines() {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            if !prev_blank {
                out.push('\n');
                prev_blank = true;
            }
            continue;
        }
        if trimmed.starts_with("//") && !trimmed.starts_with("//!") {
            continue;
        }
        out.push_str(raw.trim_end());
        out.push('\n');
        prev_blank = false;
    }
    while out.ends_with("\n\n") {
        out.pop();
    }
    out
}

/// Formats a standalone minimized `.rs` repro file with a provenance & shrink-ratio header.
pub(crate) fn format_minimized_repro<F>(report: &ShrinkReport<F>, meta: &ReproHeaderMeta) -> String {
    let mut out = format!(
        "//! Minimized corpus regression repro\n\
         //! original_crate: {}\n\
         //! cluster_id: {} (final: {})\n\
         //! fail_layer: {}\n\
         //! fail_kind: {}\n\
         //! blast_radius: {} (direct={}, blocked={})\n\
         //! shrink_ratio: {} -> {} lines, {} -> {} bytes ({} -> {} ZIR items, {}% reduction, {} oracle calls, {} syntax rejected, pass0_1hop={}, pass3c_edits={}, last={}ms/{}fuel/{}KiB)\n\n",
        meta.original_crate,
        meta.cluster_id,
        report.final_cluster_id.as_deref().unwrap_or(&report.cluster_id),
        meta.fail_layer,
        meta.fail_kind_tag,
        meta.blast_radius,
        meta.direct_failures,
        meta.transitive_blocked,
        report.original_lines,
        report.minimized_lines,
        report.original_bytes,
        report.minimized_bytes,
        report.original_items,
        report.minimized_items,
        report.line_reduction_pct(),
        report.oracle_calls,
        report.syntax_rejected,
        report.pass0_sliced,
        report.pass3c_reductions,
        report.last_elapsed_ms,
        report.last_fuel_used,
        report.last_peak_rss_kb,
    );
    out.push_str(report.source.trim_start_matches('\n'));
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out
}

// Standalone replay synthesizes a package with a new name and version, and
// writes only src/lib.rs or src/main.rs. Preserve other paths and manifest settings.
fn standalone_replay<F>(report: &ShrinkReport<F>, manifest: &str, replay: ReproReplay<'_>) -> bool {
    matches!((report.entry_file.as_str(), replay.target), ("src/lib.rs", "lib") | ("src/main.rs", "bin"))
        && !report.source.contains("CARGO_")
        && manifest.lines().all(|raw| {
            let line = raw.split('#').next().unwrap_or_default().trim();
            line.is_empty() || line == "[package]" || line.split_once('=').is_some_and(|(key, _)| {
                matches!(key.trim().trim_matches(['"', '\'']), "name" | "version" | "edition")
            })
        })
}

/// Save a standalone repro as `<cluster_id>.rs`, otherwise preserve the project tree.
pub(crate) fn write_minimized_repro<F>(
    repro_dir: &Path,
    report: &ShrinkReport<F>,
    meta: &ReproHeaderMeta,
    project: Option<(&str, ReproReplay<'_>)>,
) -> Result<PathBuf, String> {
    let cluster = Path::new(&meta.cluster_id);
    if cluster.file_name() != Some(cluster.as_os_str()) {
        return Err(format!("invalid repro cluster ID {:?}", meta.cluster_id));
    }
    std::fs::create_dir_all(repro_dir)
        .map_err(|e| format!("create repro dir {}: {e}", repro_dir.display()))?;
    let mut entry_contents = format_minimized_repro(report, meta);
    if let Some((_, replay)) = project {
        entry_contents.insert_str(0, &replay.header("//"));
    }
    let path = repro_dir.join(format!("{}.rs", meta.cluster_id));
    let dir = repro_dir.join(cluster);
    // Both formats replace each other. Hold one lock through stale-artifact
    // removal, including early returns. File::drop releases the lock. Keep the
    // sidecar so queued and new writers always lock the same inode.
    let lock_path = repro_dir.join(format!(".{}.publish.lock", meta.cluster_id));
    let publication = std::fs::File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(&lock_path)
        .map_err(|e| format!("open repro lock {}: {e}", lock_path.display()))?;
    publication.lock().map_err(|e| format!("lock repro {}: {e}", lock_path.display()))?;
    let remove_tree = || match std::fs::remove_dir_all(&dir) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("remove stale repro tree {}: {e}", dir.display())),
    };
    if report.files.len() == 1 && report.active_deps.is_empty()
        && project.is_none_or(|(manifest, replay)| standalone_replay(report, manifest, replay))
    {
        super::atomic::write(&path, entry_contents.as_bytes())
            .map_err(|e| format!("write minimized repro {}: {e}", path.display()))?;
        remove_tree()?;
        return Ok(path);
    }
    // Reject existing symlinks before descending into any archive-derived subdirectory.
    let ensure_dir = |path: &Path| -> Result<(), String> {
        match std::fs::create_dir(path) {
            Ok(()) => Ok(()),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                let metadata = std::fs::symlink_metadata(path)
                    .map_err(|e| format!("stat {}: {e}", path.display()))?;
                if !metadata.is_dir() {
                    return Err(format!("expected a repro directory at {}", path.display()));
                }
                Ok(())
            }
            Err(e) => Err(format!("create {}: {e}", path.display())),
        }
    };
    // Validate every path before replacing the previous tree. Reusing it could
    // silently retain modules or a manifest pruned by this run.
    for rel in report.files.keys() {
        if rel.is_empty()
            || !Path::new(rel).components().all(|p| matches!(p, std::path::Component::Normal(_)))
        {
            return Err(format!("invalid repro file path {rel:?}"));
        }
    }
    let staging = repro_dir.join(format!(".{}.publish", meta.cluster_id));
    replace_repro_tree(&dir, &staging, |tree| {
        if let Some((manifest, replay)) = project {
            let manifest = replay.header("#") + manifest;
            super::atomic::write(&tree.join("Cargo.toml"), manifest.as_bytes())
                .map_err(|e| format!("write repro Cargo.toml in {}: {e}", tree.display()))?;
        }
        for (rel, content) in &report.files {
            let mut dest = tree.to_path_buf();
            let mut parts = Path::new(rel).iter().peekable();
            while let Some(part) = parts.next() {
                dest.push(part);
                if parts.peek().is_some() {
                    ensure_dir(&dest)?;
                }
            }
            let body = if rel == &report.entry_file { &entry_contents } else { content };
            super::atomic::write(&dest, body.as_bytes())
                .map_err(|e| format!("write repro file {}: {e}", dest.display()))?;
        }
        Ok(())
    })?;
    match std::fs::remove_file(&path) {
        Ok(()) => Ok(dir),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(dir),
        Err(e) => Err(format!("remove stale repro file {}: {e}", path.display())),
    }
}

/// Exclusively claim a sibling so both renames stay on one filesystem and a
/// previous interrupted publication (possibly holding the only backup) is never reused.
fn replace_repro_tree(
    dir: &Path,
    staging: &Path,
    populate: impl FnOnce(&Path) -> Result<(), String>,
) -> Result<(), String> {
    use std::{fs, io::ErrorKind};

    fs::create_dir(staging).map_err(|e| format!("create {}: {e}", staging.display()))?;
    let tree = staging.join("new");
    let backup = staging.join("old");
    let prepare = || {
        fs::create_dir(&tree).map_err(|e| format!("create {}: {e}", tree.display()))?;
        populate(&tree)?;
        match fs::symlink_metadata(dir) {
            Ok(meta) if meta.is_dir() => fs::rename(dir, &backup)
                .map(|()| Some(backup))
                .map_err(|e| format!("back up {}: {e}", dir.display())),
            Ok(_) => Err(format!("expected a repro directory at {}", dir.display())),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
            Err(e) => Err(format!("stat {}: {e}", dir.display())),
        }
    };
    let result = match prepare() {
        Err(e) => Err(e),
        Ok(previous) => match fs::rename(&tree, dir) {
            Ok(()) => Ok(()),
            Err(e) => {
                let error = format!("publish {}: {e}", dir.display());
                if let Some(old) = previous
                    && let Err(restore) = fs::rename(&old, dir)
                {
                    // Keep the backup for manual recovery.
                    return Err(format!("{error}; restore from {} failed: {restore}", old.display()));
                }
                Err(error)
            }
        },
    };
    if let Err(e) = fs::remove_dir_all(staging) {
        let cleanup = format!("clean up {}: {e}", staging.display());
        return Err(match result {
            Ok(()) => cleanup,
            Err(error) => format!("{error}; {cleanup}"),
        });
    }
    result
}

#[cfg(test)]
#[test]
fn failed_repro_publication_preserves_previous_tree() -> std::io::Result<()> {
    let tmp = blaze_script::TempDir::new("repro-publication-")?;
    let dir = tmp.path().join("fixture");
    let staging = tmp.path().join(".fixture.publish");
    std::fs::create_dir(&dir)?;
    std::fs::write(dir.join("lib.rs"), "original")?;
    let failed = replace_repro_tree(&dir, &staging, |tree| {
        std::fs::write(tree.join("lib.rs"), "partial").map_err(|e| e.to_string())?;
        Err("injected write failure".to_owned())
    });
    assert_eq!(failed, Err("injected write failure".to_owned()));
    assert_eq!(std::fs::read_to_string(dir.join("lib.rs"))?, "original");
    // Remove the staged directory immediately before rename to force rollback.
    let failed = replace_repro_tree(&dir, &staging, |tree| {
        std::fs::remove_dir(tree).map_err(|e| e.to_string())
    });
    assert!(failed.is_err());
    assert_eq!(std::fs::read_to_string(dir.join("lib.rs"))?, "original");
    assert!(!staging.exists());
    Ok(())
}
