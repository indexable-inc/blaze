//! Output formatters for `bfind`:
//! - `Pretty`: crisp human + AI-agent view with dedicated `DIRS` section, diversified `RESULTS`,
//!   folded cluster hints, exact timing/count summary, and unmistakable overflow spill-file footer.
//! - `Tab`: compact LLM-first `blaze-tab` format (40-60% fewer tokens than JSON).
//! - `Json`: strict RFC 8259 JSON via `blaze-json`.
//! - `Paths`: newline-separated paths for shell pipelines.
//! - `Spill`: complete untruncated plain-text report saved automatically when matches exceed limit.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit allocators.

use core::fmt::Write as _;

use blaze_data::{Int, Map as DataMap, Value};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};

use crate::rank::{ClusterKind, CorpusStats, EntryKind, MatchTags, RankedHit, SearchOutcome};
use crate::tokenize::{
    TokenIter, eq_ignore_ascii_case, file_extension, find_token_sequence_span_from, split_path,
    starts_with_ignore_ascii_case, to_ascii_lowercase_in,
};

/// Gruvbox-inspired `rg`-style ANSI truecolor palette (used ONLY in `Pretty` mode when color is enabled).
pub const ANSI_MATCH_RED: &str = "\x1b[1;38;2;234;105;98m";
const ANSI_HEADER_YELLOW: &str = "\x1b[1;38;2;216;166;87m";
const ANSI_PATH_MAGENTA: &str = "\x1b[38;2;211;134;155m";
const ANSI_LINE_GREEN: &str = "\x1b[38;2;169;182;101m";
const ANSI_MUTED_STONE: &str = "\x1b[38;2;146;131;116m";
const ANSI_WARN_YELLOW: &str = "\x1b[38;2;216;166;87m";
const ANSI_BOLD: &str = "\x1b[1m";
pub const ANSI_RESET: &str = "\x1b[0m";

/// Index freshness status reported in structured (`--format tab|json`) metadata and timing diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexFreshness {
    /// Served from an up-to-date cached index (within staleness TTL or synchronously refreshed via `--refresh`).
    Fresh,
    /// Served immediately from cached index while a detached background refresh updates it asynchronously.
    ServingCachedBgRefreshing,
    /// Served directly from cached index without refreshing (`--no-refresh` on a stale index).
    Cached,
    /// Built or rebuilt the index during this request (`--reindex` or first cold build).
    ColdBuilt,
    /// Direct filesystem walk without a persistent index (`--no-index`, `--names-only` cold, etc.).
    Unindexed,
}

impl IndexFreshness {
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fresh => "fresh",
            Self::ServingCachedBgRefreshing => "serving-cached-bg-refreshing",
            Self::Cached => "cached",
            Self::ColdBuilt => "cold-built",
            Self::Unindexed => "unindexed",
        }
    }
}

/// Supported CLI output formats.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputFormat {
    Pretty,
    Tab,
    Json,
    Paths,
}

impl OutputFormat {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "pretty" | "text" => Some(Self::Pretty),
            "tab" => Some(Self::Tab),
            "json" => Some(Self::Json),
            "paths" | "plain" => Some(Self::Paths),
            _ => None,
        }
    }
}

/// Display metadata passed to the renderer.
#[derive(Clone, Copy, Debug)]
pub struct RenderMeta<'a> {
    pub query: &'a str,
    pub root_display: &'a str,
    pub elapsed_ms: u64,
    pub use_color: bool,
    pub spill_path: Option<&'a str>,
    pub highlight_terms: &'a [&'a str],
    pub case_sensitive: bool,
    pub index_freshness: IndexFreshness,
    /// When true, print the transparent 5-signal breakdown (`lexical`, `frecency`, `navboost_vote`,
    /// `authority`, `rrf`, `total`) beneath every hit in `Pretty` output.
    pub show_explain: bool,
}

/// Renders the primary stdout output in the requested format.
pub fn render_output<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    format: OutputFormat,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> OwnString<SharedAlloc<'a>> {
    match format {
        OutputFormat::Pretty => render_pretty(outcome, stats, meta, alloc),
        OutputFormat::Paths => render_paths(outcome, alloc),
        OutputFormat::Tab => render_structured(outcome, stats, meta, true, alloc),
        OutputFormat::Json => render_structured(outcome, stats, meta, false, alloc),
    }
}

/// Cap on rows written into an automatic overflow spill file (fast < 5 ms write even for 60k hits).
const MAX_SPILL_ROWS: usize = 2_500;

/// Renders the COMPLETE (up to `MAX_SPILL_ROWS`) plain-text spill file of ranked matches.
pub fn render_spill_file<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> OwnString<SharedAlloc<'a>> {
    let mut out = OwnString::new_in(alloc);
    let written = outcome.all_ranked.len().min(MAX_SPILL_ROWS);
    let _ = writeln!(
        out,
        "# bfind full ranked results\n# query: {}\n# root: {}\n# total_matches: {} (showing top {} in this file) across {} projects · {} ms ({} files, {} dirs scanned, {} files read)",
        meta.query,
        meta.root_display,
        outcome.all_ranked.len(),
        written,
        outcome.total_projects,
        meta.elapsed_ms,
        stats.total_files_scanned,
        stats.total_dirs_scanned,
        stats.total_files_read,
    );
    if let Some(lim) = stats.hit_limit {
        let _ = writeln!(out, "# WARNING: walk stopped early at bound: {lim}");
    }
    let _ = writeln!(out);

    for (idx, hit) in outcome.all_ranked.iter().take(MAX_SPILL_ROWS).enumerate() {
        let slash = if hit.kind == EntryKind::Dir { "/" } else { "" };
        let mut tag_buf = OwnString::new_in(alloc);
        write_tags(hit.tags, &mut tag_buf);
        let _ = writeln!(
            out,
            "{:>4}. [{:>6.1}] {}{}  [{}]",
            idx + 1,
            hit.score,
            hit.rel_path.as_str(),
            slash,
            tag_buf.as_str(),
        );
        for snip in hit.snippets.iter() {
            let _ = writeln!(out, "      L{}: {}", snip.line_no, snip.text.as_str());
        }
    }
    out
}

fn render_pretty<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> OwnString<SharedAlloc<'a>> {
    let mut out = OwnString::new_in(alloc);
    let (bold, header, path_col, line_green, stone, warn, reset) = if meta.use_color {
        (
            ANSI_BOLD,
            ANSI_HEADER_YELLOW,
            ANSI_PATH_MAGENTA,
            ANSI_LINE_GREEN,
            ANSI_MUTED_STONE,
            ANSI_WARN_YELLOW,
            ANSI_RESET,
        )
    } else {
        ("", "", "", "", "", "", "")
    };

    if outcome.top_dirs.is_empty() && outcome.top_results.is_empty() {
        let _ = writeln!(
            out,
            "{stone}No matches for {:?} in {} ({} files, {} dirs scanned in {} ms){reset}",
            meta.query,
            meta.root_display,
            stats.total_files_scanned,
            stats.total_dirs_scanned,
            meta.elapsed_ms
        );
        if let Some(lim) = stats.hit_limit {
            let _ = writeln!(out, "{warn}warning: walk stopped early at limit ({lim}){reset}");
        }
        return out;
    }

    // 1. Dedicated top directories section (instant project/folder discovery!).
    if !outcome.top_dirs.is_empty() {
        let _ = writeln!(out, "{header}DIRS{reset}");
        for (i, d) in outcome.top_dirs.iter().enumerate() {
            let root_mark = if d.tags.is_project_root { " [project]" } else { "" };
            let mut tbuf = OwnString::new_in(alloc);
            write_tags(d.tags, &mut tbuf);
            let _ = write!(out, "  {stone}{:>2}.{reset} ", i + 1);
            write_highlighted(&mut out, d.rel_path.as_str(), path_col, meta, alloc);
            let _ = writeln!(
                out,
                "{path_col}/{reset}{line_green}{root_mark}{reset}  {stone}[{} · score {:.1}]{reset}",
                tbuf.as_str(),
                d.score
            );
            if meta.show_explain {
                write_explain_line(&mut out, d, stone, reset);
            }
        }
        let _ = writeln!(out);
    }

    // 2. Diversified ranked results section (`rg`-inspired path + green line numbers + bold red hits!).
    if !outcome.top_results.is_empty() {
        let _ = writeln!(out, "{header}RESULTS{reset}");
        for (i, hit) in outcome.top_results.iter().enumerate() {
            let mut tbuf = OwnString::new_in(alloc);
            write_tags(hit.tags, &mut tbuf);
            let folded_note = if hit.folded_similar > 0 {
                let mut f = OwnString::new_in(alloc);
                let _ = write!(
                    f,
                    " {warn}(+{} more '{}*' folded){reset}",
                    hit.folded_similar,
                    hit.canonical_stem.as_str()
                );
                f
            } else {
                OwnString::new_in(alloc)
            };
            let _ = write!(out, "  {stone}{:>2}.{reset} ", i + 1);
            write_highlighted(&mut out, hit.rel_path.as_str(), path_col, meta, alloc);
            if hit.kind == EntryKind::Dir {
                let _ = write!(out, "{path_col}/{reset}");
            }
            let _ = writeln!(
                out,
                "  {stone}[{} · {:.1}]{reset}{}",
                tbuf.as_str(),
                hit.score,
                folded_note.as_str()
            );
            if meta.show_explain {
                write_explain_line(&mut out, hit, stone, reset);
            }
            for snip in hit.snippets.iter() {
                let _ = write!(out, "     {line_green}{:>3}:{reset} ", snip.line_no);
                write_highlighted(&mut out, snip.text.as_str(), "", meta, alloc);
                let _ = out.try_push('\n');
            }
        }
    }

    // 3. Collapsed spam / project clusters summary (shows what was diversified away!).
    if !outcome.folded_clusters.is_empty() {
        let _ = write!(out, "\n{stone}Folded:{reset} ");
        let show_clusters = outcome.folded_clusters.len().min(6);
        for (i, cl) in outcome.folded_clusters.iter().take(show_clusters).enumerate() {
            if i > 0 {
                let _ = write!(out, " · ");
            }
            match cl.kind {
                ClusterKind::Stem => {
                    let _ = write!(out, "+{} '{}*'", cl.omitted_count, cl.label.as_str());
                }
                ClusterKind::Project => {
                    let _ = write!(out, "+{} in {}/", cl.omitted_count, cl.label.as_str());
                }
            }
        }
        if outcome.folded_clusters.len() > show_clusters {
            let _ = write!(out, " · +{} more groups", outcome.folded_clusters.len() - show_clusters);
        }
        let _ = writeln!(out);
    }

    // 4. Unmistakable footer + spill-file banner (NEVER silently truncate!).
    let shown = outcome.top_dirs.len() + outcome.top_results.len();
    let total = outcome.all_ranked.len();
    let bg_note = if meta.index_freshness == IndexFreshness::ServingCachedBgRefreshing {
        " · refreshing index in background"
    } else {
        ""
    };
    let _ = writeln!(
        out,
        "\n{stone}── Showing {} of {} matches ({} projects) · {} ms · {} files, {} dirs ({} read, {} KiB){bg_note}{reset}",
        shown,
        total,
        outcome.total_projects,
        meta.elapsed_ms,
        stats.total_files_scanned,
        stats.total_dirs_scanned,
        stats.total_files_read,
        stats.total_bytes_read / 1024,
    );
    if let Some(lim) = stats.hit_limit {
        let _ = writeln!(out, "{warn}── NOTE: walk stopped at bound ({lim}); raise with --max-files / --max-dirs / --timeout-ms{reset}");
    }
    if let Some(spill) = meta.spill_path {
        let _ = writeln!(
            out,
            "{bold}{warn}── TRUNCATED ({} more matches): full ranked output saved to {spill}{reset}",
            total.saturating_sub(shown)
        );
    }

    out
}

/// Writes a transparent 5-signal breakdown line for `--explain` pretty output.
fn write_explain_line(
    out: &mut OwnString<SharedAlloc<'_>>,
    hit: &RankedHit<'_>,
    stone: &str,
    reset: &str,
) {
    let b = hit.breakdown;
    let _ = writeln!(
        out,
        "     {stone}signals: total={:.2} [lexical={:.2} frecency={:.2} navboost_vote={:.2} authority={:.2} rrf={:.2}] script={}{reset}",
        b.total,
        b.lexical,
        b.frecency,
        b.navboost_vote,
        b.authority,
        b.rrf,
        hit.script.as_str(),
    );
}

/// Collects sorted, merged, UTF-8-char-boundary-safe byte intervals `(start, end)` inside `text`
/// matching any query term (direct substring match OR identifier-token stem prefix match, e.g.
/// `insta` inside `insta-story` for query term `instagram`).
pub fn collect_highlight_spans<'a>(
    text: &str,
    terms: &[&str],
    case_sensitive: bool,
    alloc: SharedAlloc<'a>,
) -> OwnVec<(usize, usize), SharedAlloc<'a>> {
    const MAX_SPANS: usize = 256;
    let mut spans: OwnVec<(usize, usize), SharedAlloc<'a>> = OwnVec::new_in(alloc);
    if text.is_empty() || terms.is_empty() {
        return spans;
    }
    let hay = text.as_bytes();
    let hlen = hay.len();

    for &term in terms {
        let tb = term.as_bytes();
        let tlen = tb.len();
        if tlen == 0 {
            continue;
        }
        // 1. Direct substring matches (case-insensitive ASCII or case-sensitive).
        if tlen <= hlen {
            let mut i = 0usize;
            while i + tlen <= hlen && spans.len() < MAX_SPANS {
                let win = &hay[i..i + tlen];
                let hit = if case_sensitive { win == tb } else { eq_ignore_ascii_case(win, tb) };
                if hit && text.is_char_boundary(i) && text.is_char_boundary(i + tlen) {
                    let _ = spans.try_push((i, i + tlen));
                }
                i += 1;
            }
        }
        // 2. Cross-style identifier-sequence / phrase matches (e.g. `"this is cool"` or `ThisIsCool`
        //    highlighting `this_is_cool`, `THIS_IS_COOL`, `this-is-cool`, `ThisIsCool`).
        if !case_sensitive && spans.len() < MAX_SPANS {
            let mut pos = 0usize;
            while spans.len() < MAX_SPANS {
                let Some(sp) = find_token_sequence_span_from(hay, pos, tb) else {
                    break;
                };
                if text.is_char_boundary(sp.start) && text.is_char_boundary(sp.end) {
                    let _ = spans.try_push((sp.start, sp.end));
                }
                pos = sp.end.max(pos + 1);
            }
        }
        // 3. Identifier-token stem prefix matches (e.g. `insta` token in `insta-story` matching `instagram`).
        if tlen >= 5 && spans.len() < MAX_SPANS {
            for tok in TokenIter::new(hay) {
                if spans.len() >= MAX_SPANS {
                    break;
                }
                let tok_len = tok.len();
                if tok_len >= 4 && tok_len < tlen {
                    let tok_bytes = tok.slice(hay);
                    let hit = if case_sensitive {
                        tb.starts_with(tok_bytes)
                    } else {
                        starts_with_ignore_ascii_case(tb, tok_bytes)
                    };
                    if hit && text.is_char_boundary(tok.start) && text.is_char_boundary(tok.end) {
                        let _ = spans.try_push((tok.start, tok.end));
                    }
                }
            }
        }
    }

    if spans.len() <= 1 {
        return spans;
    }

    spans
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    let mut merged: OwnVec<(usize, usize), SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let _ = merged.try_reserve(spans.len());
    let mut cur = spans[0];
    for &(s, e) in spans.as_slice().iter().skip(1) {
        if s <= cur.1 {
            if e > cur.1 {
                cur.1 = e;
            }
        } else {
            let _ = merged.try_push(cur);
            cur = (s, e);
        }
    }
    let _ = merged.try_push(cur);
    merged
}

/// Writes `text` into `out`, wrapping every merged matched span in bold Gruvbox red (`ANSI_MATCH_RED`)
/// and styling unmatched segments with `base_color` (if non-empty). Emits zero ANSI codes when
/// `meta.use_color == false`.
fn write_highlighted<'a>(
    out: &mut OwnString<SharedAlloc<'a>>,
    text: &str,
    base_color: &str,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) {
    if !meta.use_color {
        let _ = out.try_push_str(text);
        return;
    }
    let spans = collect_highlight_spans(text, meta.highlight_terms, meta.case_sensitive, alloc);
    if spans.is_empty() {
        if !base_color.is_empty() {
            let _ = out.try_push_str(base_color);
            let _ = out.try_push_str(text);
            let _ = out.try_push_str(ANSI_RESET);
        } else {
            let _ = out.try_push_str(text);
        }
        return;
    }

    let mut cursor = 0usize;
    for &(s, e) in spans.iter() {
        if s > cursor {
            if !base_color.is_empty() {
                let _ = out.try_push_str(base_color);
            }
            let _ = out.try_push_str(&text[cursor..s]);
        }
        let _ = out.try_push_str(ANSI_MATCH_RED);
        let _ = out.try_push_str(&text[s..e]);
        let _ = out.try_push_str(ANSI_RESET);
        cursor = e;
    }
    if cursor < text.len() {
        if !base_color.is_empty() {
            let _ = out.try_push_str(base_color);
        }
        let _ = out.try_push_str(&text[cursor..]);
        if !base_color.is_empty() {
            let _ = out.try_push_str(ANSI_RESET);
        }
    }
}

fn render_paths<'a>(outcome: &SearchOutcome<'_>, alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    let mut out = OwnString::new_in(alloc);
    for d in outcome.top_dirs.iter() {
        let _ = writeln!(out, "{}/", d.rel_path.as_str());
    }
    for hit in outcome.top_results.iter() {
        if hit.kind == EntryKind::Dir {
            let _ = writeln!(out, "{}/", hit.rel_path.as_str());
        } else {
            let _ = writeln!(out, "{}", hit.rel_path.as_str());
        }
    }
    out
}

fn render_structured<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    use_tab: bool,
    alloc: SharedAlloc<'a>,
) -> OwnString<SharedAlloc<'a>> {
    let local = alloc.local();
    let val = outcome_to_value(outcome, stats, meta, alloc);
    let mut out = OwnString::new_in(alloc);
    if use_tab {
        if let Ok(s) = blaze_tab::write_pretty(&val, local) {
            let _ = out.try_push_str(s.as_str());
            if !s.as_str().ends_with('\n') {
                let _ = out.try_push('\n');
            }
        }
    } else if let Ok(s) = blaze_json::to_string_in(&val, blaze_json::WriteOptions::PRETTY, alloc) {
        let _ = out.try_push_str(s.as_str());
        if !s.as_str().ends_with('\n') {
            let _ = out.try_push('\n');
        }
    }
    out
}

fn outcome_to_value<'a>(
    outcome: &SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    alloc: SharedAlloc<'a>,
) -> Value<SharedAlloc<'a>> {
    let mut root = DataMap::new_in(alloc);
    insert_text(&mut root, "query", meta.query, alloc);
    insert_text(&mut root, "root", meta.root_display, alloc);
    insert_u64(&mut root, "elapsed_ms", meta.elapsed_ms, alloc);
    insert_text(&mut root, "index_freshness", meta.index_freshness.as_str(), alloc);
    insert_u64(&mut root, "total_matches", outcome.all_ranked.len() as u64, alloc);
    insert_u64(
        &mut root,
        "shown_matches",
        (outcome.top_dirs.len() + outcome.top_results.len()) as u64,
        alloc,
    );
    insert_u64(&mut root, "total_projects", outcome.total_projects as u64, alloc);
    insert_u64(&mut root, "files_scanned", stats.total_files_scanned, alloc);
    insert_u64(&mut root, "dirs_scanned", stats.total_dirs_scanned, alloc);
    insert_u64(&mut root, "files_read", stats.total_files_read, alloc);
    if let Some(spill) = meta.spill_path {
        insert_text(&mut root, "spill_file", spill, alloc);
    }

    let mut dirs_list = OwnVec::new_in(alloc);
    for d in outcome.top_dirs.iter() {
        let _ = dirs_list.try_push(hit_to_value(d, alloc));
    }
    insert_val(&mut root, "dirs", Value::List(dirs_list), alloc);

    let mut res_list = OwnVec::new_in(alloc);
    for r in outcome.top_results.iter() {
        let _ = res_list.try_push(hit_to_value(r, alloc));
    }
    insert_val(&mut root, "results", Value::List(res_list), alloc);

    // Compact LLM-first match distribution histograms (~80 tokens alongside top hits!).
    insert_val(&mut root, "facets", build_facets_value(outcome, alloc), alloc);

    Value::Map(root)
}

/// Maximum entries per facet histogram (`top_projects`, `top_exts`, `top_stems`).
const MAX_FACET_BUCKETS: usize = 5;

fn build_facets_value<'a>(
    outcome: &SearchOutcome<'_>,
    alloc: SharedAlloc<'a>,
) -> Value<SharedAlloc<'a>> {
    let mut projects: Map<OwnString<SharedAlloc<'a>>, u64, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(32) });
    let mut exts: Map<OwnString<SharedAlloc<'a>>, u64, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) });
    let mut stems: Map<OwnString<SharedAlloc<'a>>, u64, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(32) });
    let mut scripts: Map<OwnString<SharedAlloc<'a>>, u64, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) });

    for hit in outcome.all_ranked.iter() {
        if !hit.project_bucket.is_empty() {
            bump_facet(&mut projects, hit.project_bucket.as_str(), alloc);
        }
        if hit.kind == EntryKind::Dir {
            bump_facet(&mut exts, "dir", alloc);
        } else {
            let (_, base) = split_path(hit.rel_path.as_str());
            match file_extension(base) {
                Some(ext) if !ext.is_empty() => {
                    let lower = to_ascii_lowercase_in(ext, alloc);
                    bump_facet(&mut exts, lower.as_str(), alloc);
                }
                _ => bump_facet(&mut exts, "none", alloc),
            }
        }
        if !hit.canonical_stem.is_empty() {
            bump_facet(&mut stems, hit.canonical_stem.as_str(), alloc);
        }
        bump_facet(&mut scripts, hit.script.as_str(), alloc);
    }

    let mut facets = DataMap::new_in(alloc);
    insert_val(&mut facets, "top_projects", top_facet_list(&projects, MAX_FACET_BUCKETS, alloc), alloc);
    insert_val(&mut facets, "top_exts", top_facet_list(&exts, MAX_FACET_BUCKETS, alloc), alloc);
    insert_val(&mut facets, "top_stems", top_facet_list(&stems, MAX_FACET_BUCKETS, alloc), alloc);
    insert_val(&mut facets, "top_scripts", top_facet_list(&scripts, MAX_FACET_BUCKETS, alloc), alloc);
    Value::Map(facets)
}

fn bump_facet<'a>(
    map: &mut Map<OwnString<SharedAlloc<'a>>, u64, FixedState, SharedAlloc<'a>>,
    key: &str,
    alloc: SharedAlloc<'a>,
) {
    let mut probe = OwnString::new_in(alloc);
    let _ = probe.try_push_str(key);
    if let Some(cnt) = map.get_mut(&probe) {
        *cnt += 1;
    } else {
        let _ = map.insert(probe, 1);
    }
}

fn top_facet_list<'a>(
    map: &Map<OwnString<SharedAlloc<'a>>, u64, FixedState, SharedAlloc<'a>>,
    limit: usize,
    alloc: SharedAlloc<'a>,
) -> Value<SharedAlloc<'a>> {
    let mut pairs: OwnVec<(&str, u64), SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let _ = pairs.try_reserve(map.len());
    for (k, &cnt) in map.iter() {
        let _ = pairs.try_push((k.as_str(), cnt));
    }
    pairs
        .as_mut_slice()
        .sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.as_bytes().cmp(b.0.as_bytes())));

    let mut list = OwnVec::new_in(alloc);
    for &(name, count) in pairs.iter().take(limit) {
        let mut entry = DataMap::new_in(alloc);
        insert_text(&mut entry, "name", name, alloc);
        insert_u64(&mut entry, "count", count, alloc);
        let _ = list.try_push(Value::Map(entry));
    }
    Value::List(list)
}

fn hit_to_value<'a>(hit: &RankedHit<'_>, alloc: SharedAlloc<'a>) -> Value<SharedAlloc<'a>> {
    let mut m = DataMap::new_in(alloc);
    insert_text(&mut m, "kind", if hit.kind == EntryKind::Dir { "dir" } else { "file" }, alloc);
    insert_text(&mut m, "path", hit.rel_path.as_str(), alloc);
    insert_text(&mut m, "project", hit.project_bucket.as_str(), alloc);
    insert_text(&mut m, "script", hit.script.as_str(), alloc);
    insert_val(&mut m, "score", Value::Float(round2(hit.score)), alloc);
    let b = hit.breakdown;
    insert_val(&mut m, "lexical", Value::Float(round2(b.lexical)), alloc);
    insert_val(&mut m, "frecency", Value::Float(round2(b.frecency)), alloc);
    insert_val(&mut m, "navboost_vote", Value::Float(round2(b.navboost_vote)), alloc);
    insert_val(&mut m, "authority", Value::Float(round2(b.authority)), alloc);
    insert_val(&mut m, "rrf", Value::Float(round2(b.rrf)), alloc);
    insert_val(&mut m, "total", Value::Float(round2(b.total)), alloc);
    let mut tbuf = OwnString::new_in(alloc);
    write_tags(hit.tags, &mut tbuf);
    insert_text(&mut m, "match", tbuf.as_str(), alloc);
    if let Some(first) = hit.snippets.first() {
        insert_u64(&mut m, "line", first.line_no as u64, alloc);
        insert_text(&mut m, "snippet", first.text.as_str(), alloc);
    }
    if hit.folded_similar > 0 {
        insert_u64(&mut m, "folded_similar", hit.folded_similar as u64, alloc);
    }
    Value::Map(m)
}

#[inline]
fn round2(x: f32) -> f64 {
    if !x.is_finite() {
        return 0.0;
    }
    let scaled = if x >= 0.0 { (x * 100.0 + 0.5) as i64 } else { (x * 100.0 - 0.5) as i64 };
    scaled as f64 / 100.0
}

fn write_tags(tags: MatchTags, out: &mut OwnString<SharedAlloc<'_>>) {
    let mut first = true;
    let mut push = |label: &str| {
        if !first {
            let _ = out.try_push('+');
        }
        let _ = out.try_push_str(label);
        first = false;
    };
    if tags.matched_dir {
        push("dir");
    } else if tags.matched_name {
        push("name");
    } else if tags.matched_path {
        push("path");
    }
    if tags.matched_content {
        push("content");
    }
    if tags.matched_navboost {
        push("navboost");
    }
    if tags.has_phrase {
        push("phrase");
    } else if tags.has_exact_token {
        push("exact");
    } else if tags.prefix_only {
        push("prefix");
    }
}

fn insert_val<'a>(map: &mut DataMap<SharedAlloc<'a>>, key: &str, val: Value<SharedAlloc<'a>>, alloc: SharedAlloc<'a>) {
    let mut k = OwnString::new_in(alloc);
    let _ = k.try_push_str(key);
    let _ = map.insert(k, val);
}

fn insert_text<'a>(map: &mut DataMap<SharedAlloc<'a>>, key: &str, text: &str, alloc: SharedAlloc<'a>) {
    let mut v = OwnString::new_in(alloc);
    let _ = v.try_push_str(text);
    insert_val(map, key, Value::Text(v), alloc);
}

fn insert_u64<'a>(map: &mut DataMap<SharedAlloc<'a>>, key: &str, n: u64, alloc: SharedAlloc<'a>) {
    insert_val(map, key, Value::Int(Int::from_u64(n)), alloc);
}

/// Builds a clean, safe filename slug for the overflow spill file (e.g. `bfind-insta-story-a1b2c3.txt`).
pub fn spill_filename<'a>(query: &str, root: &str, alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(query.as_bytes());
    hasher.update(b"\0");
    hasher.update(root.as_bytes());
    let hex_bytes = hasher.finalize();

    let mut out = OwnString::new_in(alloc);
    let _ = out.try_push_str("bfind-");
    let mut slug_len = 0usize;
    let mut last_dash = true;
    for &b in query.as_bytes() {
        if slug_len >= 28 {
            break;
        }
        let f = crate::tokenize::fold_ascii(b);
        if f.is_ascii_alphanumeric() {
            let _ = out.try_push(f as char);
            slug_len += 1;
            last_dash = false;
        } else if !last_dash {
            let _ = out.try_push('-');
            slug_len += 1;
            last_dash = true;
        }
    }
    if !last_dash {
        let _ = out.try_push('-');
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &b in &hex_bytes[..4] {
        let _ = out.try_push(HEX[(b >> 4) as usize] as char);
        let _ = out.try_push(HEX[(b & 0x0f) as usize] as char);
    }
    let _ = out.try_push_str(".txt");
    out
}
