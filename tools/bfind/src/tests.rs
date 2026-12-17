//! Comprehensive unit & regression tests for `bfind` core.
//!
//! Includes direct reproductions of the exact failure modes that motivated `bfind`:
//! 1. `insta` flooded by 25 `install*` files hiding `andrewgazelka/insta-story/`
//! 2. `insta|story|stories` OR query ranking `insta-story/` and `story.mjs` at #1
//! 3. `post instagram story` flooded by 25 files in `os/` hiding `insta-story/story.mjs`
//! 4. Determinism under arbitrary input permutations (parallel worker merge order)
//! 5. NEON/SSE2 SIMD scanner correctness, binary NUL rejection, exact line numbers, phrases
//! 6. `.gitignore` rules, `blaze-tab` & `blaze-json` serialization, spill-file banner.

use bfind_expr::GuardedVec;
use blaze_own::cap::BrandedVec;
use blaze_own::{BrandedAlloc, Heap, LinearGuard, SharedAlloc, String as OwnString};

use crate::cli_spec::{CliOutcome, parse_args};
use crate::expr_bridge::{
    CompiledQuery, DocEvalContext, eval_query_on_doc, extract_source_line, find_matching_symbols,
};
use crate::format::{
    ANSI_MATCH_RED, ANSI_RESET, ColorSupport, IndexFreshness, OutputFormat, RenderMeta,
    collect_highlight_spans, match_highlight_rgb, try_render_output, try_render_spill_file, score_to_heat,
    try_spill_filename,
};
use crate::gpu_search::{
    extract_visual_descriptor, try_format_gpu_info, rank_similar_via_gpu,
    score_bm25_batch_via_gpu, screen_trigram_bloom_via_gpu,
};
use crate::ignore::{FileClass, IgnoreStack, classify_file, is_default_noise_dir};
use crate::index::{
    CHECKSUM_CHUNK_SIZE, ChangedFileInput, DirInput, ExtractOutcome, FileInput, INDEX_VERSION, IndexBuilder,
    IndexConfig, IndexError, IndexView, KeptFileInput, MAX_TRIGRAMS_PER_FILE,
    REFRESH_LOCK_EMPTY_GRACE_SECS, REFRESH_LOCK_MAX_AGE_SECS, RefreshLockPayload, TrigramExtractor,
    combine_chunk_hashes, compute_index_checksum, format_refresh_lock_payload, hash_root_path,
    try_index_filename_for_hash, is_refresh_lock_stale, parse_refresh_lock_payload, query_candidates,
    update_index_incremental,
};
use crate::query::Query;
use crate::rank::{
    Candidate, CorpusStats, EntryKind, PathMatchSummary, RankConfig, RankSignals, bm25_idf,
    fuse_branches_rrf, ln_f32, rank_and_diversify, rank_and_diversify_with_signals,
    score_path_against_query,
};
use crate::signals::{
    ActorKind, EventKind, LedgerError, SignalEvent, SignalLedger, collect_positive_navboost_docs,
    doc_id_for_path, doc_id_for_rel_path, query_signature,
};
use crate::simd_scan::{is_likely_binary, scan_content};
use crate::tokenize::{MatchKind, TokenIter, canonical_stem_into, match_name_term};

#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(value: Result<T, E>, context: &str) -> T {
    match value {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[track_caller]
fn must_some<T>(value: Option<T>, context: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{context}"),
    }
}

#[track_caller]
fn must_err<T: core::fmt::Debug, E>(value: Result<T, E>, context: &str) -> E {
    match value {
        Err(error) => error,
        Ok(value) => panic!("{context} unexpectedly succeeded: {value:?}"),
    }
}

#[track_caller]
fn len_u64(n: usize) -> u64 {
    must_ok(u64::try_from(n), "length fits u64")
}

fn test_alloc() -> SharedAlloc<'static> {
    Heap::process().shared()
}

#[test]
fn group_counts_handle_empty_and_unrepresentable_sizes() {
    use crate::ceil_div;
    assert_eq!(ceil_div(0, 0), 0);
    assert_eq!(ceil_div(1, 0), usize::MAX);
    assert_eq!(ceil_div(usize::MAX, 1), usize::MAX);
    assert_eq!(ceil_div(usize::MAX, 2), usize::MAX / 2 + 1);
    assert_eq!(ceil_div(64, 64), 1);
    assert_eq!(ceil_div(65, 64), 2);
}

fn s(text: &str, alloc: SharedAlloc<'static>) -> OwnString<SharedAlloc<'static>> {
    OwnString::from_str_in(text, alloc)
}

fn make_file_cand(
    rel_path: &str,
    project: &str,
    depth: u16,
    body: &[u8],
    query: &Query<'static>,
    stats: &mut CorpusStats,
    alloc: SharedAlloc<'static>,
) -> Option<Candidate<'static>> {
    stats.total_files_scanned += 1;
    let pm = score_path_against_query(rel_path, query, true);
    let content = if !body.is_empty() {
        stats.total_files_read += 1;
        stats.total_bytes_read += len_u64(body.len());
        stats.total_doc_len_sum += len_u64((body.len() / 5).max(1));
        must_ok(scan_content(body, query, 2, alloc), "test allocation")
    } else {
        None
    };
    if !pm.any_hit() && content.is_none() {
        return None;
    }
    for i in 0..query.terms.len() {
        let bit = 1u64 << i;
        let pe = (pm.exact_term_mask & bit) != 0;
        let pa = pe || (pm.non_exact_term_mask & bit) != 0;
        let (ce, ca) = match content.as_ref().and_then(|c| c.term_hits.get(i)) {
            Some(h) => (h.exact_word > 0, h.total() > 0),
            None => (false, false),
        };
        if pe || ce {
            stats.df_exact[i] += 1;
            stats.df_any[i] += 1;
        } else if pa || ca {
            stats.df_any[i] += 1;
        }
    }
    Some(Candidate {
        kind: EntryKind::File,
        rel_path: s(rel_path, alloc),
        project_bucket: s(project, alloc),
        depth,
        is_project_root: false,
        mtime_secs: 1_750_000_000,
        file_size: len_u64(body.len()),
        file_class: classify_file(rel_path.rsplit('/').next().unwrap_or(rel_path)),
        path_match: pm,
        content,
        extra_score: 0.0,
        extra_boost: 1.0,
        meta_snippets: GuardedVec::new_in(alloc),
    })
}

fn make_dir_cand(
    rel_path: &str,
    project: &str,
    depth: u16,
    is_project_root: bool,
    query: &Query<'static>,
    stats: &mut CorpusStats,
    alloc: SharedAlloc<'static>,
) -> Option<Candidate<'static>> {
    stats.total_dirs_scanned += 1;
    let pm = score_path_against_query(rel_path, query, true);
    if !pm.any_hit() {
        return None;
    }
    for i in 0..query.terms.len() {
        let bit = 1u64 << i;
        if (pm.exact_term_mask & bit) != 0 {
            stats.df_exact[i] += 1;
            stats.df_any[i] += 1;
        } else if (pm.non_exact_term_mask & bit) != 0 {
            stats.df_any[i] += 1;
        }
    }
    Some(Candidate {
        kind: EntryKind::Dir,
        rel_path: s(rel_path, alloc),
        project_bucket: s(project, alloc),
        depth,
        is_project_root,
        mtime_secs: 1_750_000_000,
        file_size: 0,
        file_class: FileClass::OtherText,
        path_match: pm,
        content: None,
        extra_score: 0.0,
        extra_boost: 1.0,
        meta_snippets: GuardedVec::new_in(alloc),
    })
}

#[test]
fn tokenizer_splits_identifiers_and_classifies_boundaries() {
    let folded = must_ok(crate::tokenize::to_ascii_lowercase_in("CAFÉ東京", test_alloc()), "test allocation");
    assert_eq!(folded.as_str(), "cafÉ東京");
    let toks: std::vec::Vec<&str> = TokenIter::new(b"instaStory_HTTPServer/install.sh")
        .map(|sp| must_ok(core::str::from_utf8(sp.slice(b"instaStory_HTTPServer/install.sh")), "valid UTF-8 token"))
        .collect();
    assert_eq!(toks, ["insta", "Story", "HTTP", "Server", "install", "sh"]);

    let exact_dir = match_name_term("insta-story", b"insta", true);
    let prefix_file = match_name_term("install.sh", b"insta", true);
    let sub_file = match_name_term("uninstall.sh", b"insta", true);
    let exact_name = match_name_term("story.mjs", b"story", true);

    assert_eq!(exact_name.kind, MatchKind::ExactName);
    assert_eq!(exact_dir.kind, MatchKind::ExactToken);
    assert_eq!(prefix_file.kind, MatchKind::PrefixToken);
    assert_eq!(sub_file.kind, MatchKind::Substring);
    assert!(exact_name.weight() > exact_dir.weight());
    assert!(exact_dir.weight() > prefix_file.weight() * 2.5);
    assert!(prefix_file.weight() > sub_file.weight());

    let alloc = test_alloc();
    let mut stem1 = OwnString::new_in(alloc);
    let mut stem2 = OwnString::new_in(alloc);
    must_ok(canonical_stem_into("install.sh", &mut stem1), "test allocation");
    must_ok(canonical_stem_into("install-mac.sh", &mut stem2), "test allocation");
    assert_eq!(stem1.as_str(), "install");
    assert_eq!(stem2.as_str(), "install");
}

#[test]
fn insta_query_beats_25_install_files_and_folds_them() {
    let alloc = test_alloc();
    let query = must_ok(Query::parse("insta", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);

    // 25 `install*` files across many repos (the exact `fd 'insta' | head -20` failure!).
    for i in 0..25 {
        let p = std::format!("repo{i}/scripts/install.sh");
        let proj = std::format!("repo{i}");
        if let Some(c) = make_file_cand(
            &p,
            &proj,
            3,
            b"#!/bin/sh\n# Install dependencies for project\necho installing...\n",
            &query,
            &mut stats,
            alloc,
        ) {
            must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
        }
    }

    // The actual target directory and file!
    if let Some(d) = make_dir_cand("andrewgazelka/insta-story", "andrewgazelka/insta-story", 2, true, &query, &mut stats, alloc) {
        must_ok(cands.try_push(d).map_err(|e| e.why), "test allocation");
    }
    if let Some(f) = make_file_cand(
        "andrewgazelka/insta-story/story.mjs",
        "andrewgazelka/insta-story",
        3,
        b"// Post an Instagram story from the Mac\nexport async function postStory() {}\n",
        &query,
        &mut stats,
        alloc,
    ) {
        must_ok(cands.try_push(f).map_err(|e| e.why), "test allocation");
    }

    let outcome = must_ok(
        rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc),
        "rank search results",
    );

    // 1. `andrewgazelka/insta-story` is #1 in top_dirs!
    assert_eq!(outcome.top_dirs.len(), 1);
    assert_eq!(outcome.top_dirs[0].rel_path.as_str(), "andrewgazelka/insta-story");

    // 2. `andrewgazelka/insta-story/story.mjs` beats every `install.sh`!
    assert_eq!(outcome.top_results[0].rel_path.as_str(), "andrewgazelka/insta-story/story.mjs");

    // 3. The 25 `install.sh` prefix-only hits are collapsed into ONE single representative (+24 folded)!
    let install_shown: usize = outcome
        .top_results
        .iter()
        .filter(|h| h.canonical_stem.as_str() == "install")
        .count();
    assert_eq!(install_shown, 1, "expected only 1 install* representative, got {install_shown}");
    let rep = must_some(
        outcome
            .top_results
            .iter()
            .find(|h| h.canonical_stem.as_str() == "install"),
        "install representative",
    );
    assert_eq!(rep.folded_similar, 24);
}

#[test]
fn or_query_insta_story_stories_ranks_insta_story_first() {
    let alloc = test_alloc();
    let query = must_ok(Query::parse("insta|story|stories", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);

    for i in 0..20 {
        let p = std::format!("proj{i}/install.md");
        let proj = std::format!("proj{i}");
        if let Some(c) = make_file_cand(&p, &proj, 2, b"# Installation guide\n", &query, &mut stats, alloc) {
            must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
        }
    }
    if let Some(d) = make_dir_cand("andrewgazelka/insta-story", "andrewgazelka/insta-story", 2, true, &query, &mut stats, alloc) {
        must_ok(cands.try_push(d).map_err(|e| e.why), "test allocation");
    }
    if let Some(f) = make_file_cand(
        "andrewgazelka/insta-story/story.mjs",
        "andrewgazelka/insta-story",
        3,
        b"// Post an Instagram story from the Mac\n",
        &query,
        &mut stats,
        alloc,
    ) {
        must_ok(cands.try_push(f).map_err(|e| e.why), "test allocation");
    }

    let outcome = must_ok(
        rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc),
        "rank search results",
    );
    assert_eq!(outcome.top_dirs[0].rel_path.as_str(), "andrewgazelka/insta-story");
    assert_eq!(outcome.top_results[0].rel_path.as_str(), "andrewgazelka/insta-story/story.mjs");
}

#[test]
fn post_instagram_story_not_buried_by_25_os_files() {
    let alloc = test_alloc();
    let query = must_ok(Query::parse("post instagram story", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);

    // 25 files inside `os/` matching `post` and `story` (reproducing the `rg | head -20` all-os/ bug!).
    for i in 0..25 {
        let p = std::format!("os/src/module_{i}.ts");
        let body = b"export function handlePost() { /* post social story note */ }\n";
        if let Some(c) = make_file_cand(&p, "os", 3, body, &query, &mut stats, alloc) {
            must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
        }
    }

    // The exact target file with line 1 matching all 3 terms + filename/path match!
    if let Some(f) = make_file_cand(
        "andrewgazelka/insta-story/story.mjs",
        "andrewgazelka/insta-story",
        3,
        b"// Post an Instagram story from the Mac\nconst api = 'instagram';\n",
        &query,
        &mut stats,
        alloc,
    ) {
        must_ok(cands.try_push(f).map_err(|e| e.why), "test allocation");
    }

    let outcome = must_ok(
        rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc),
        "rank search results",
    );
    assert_eq!(outcome.top_results[0].rel_path.as_str(), "andrewgazelka/insta-story/story.mjs");
    assert_eq!(outcome.top_results[0].snippets[0].line_no, 1);

    // `os/` is capped at `max_per_project = 3` in the diversified top view!
    let os_count = outcome
        .top_results
        .iter()
        .filter(|h| h.project_bucket.as_str() == "os")
        .count();
    assert_eq!(os_count, 3);
    // And the overflow spill banner reports all 26 matches cleanly!
    let meta = RenderMeta {
        query: "post instagram story",
        root_display: "/Volumes/Projects",
        elapsed_ms: 42,
        color: ColorSupport::None,
        spill_path: Some("/tmp/bfind-post-instagram-story-12345678.txt"),
        highlight_terms: &["post", "instagram", "story"],
        case_sensitive: false,
        index_freshness: IndexFreshness::Fresh,
        show_explain: false,
    };
    stats.hit_limit = Some("max-files");
    let pretty = must_ok(
        try_render_output(&outcome, &stats, OutputFormat::Pretty, meta, alloc),
        "test output",
    );
    assert!(pretty.as_str().contains("walk stopped at bound (max-files); raise"));
    assert!(pretty.as_str().contains("TRUNCATED"));
    assert!(pretty.as_str().contains("/tmp/bfind-post-instagram-story-12345678.txt"));

    let spill = must_ok(try_render_spill_file(&outcome, &stats, meta, alloc), "test output");
    assert!(spill.as_str().contains("total_matches: 26"));
}

#[test]
fn simd_scanner_handles_binary_exclusions_phrases_and_lines() {
    let alloc = test_alloc();
    assert!(is_likely_binary(b"PNG\x00\x01\x02hello"));
    assert!(!is_likely_binary(b"hello world\nsecond line\n"));

    let q = must_ok(Query::parse("\"instagram story\" -deprecated", false, alloc), "test allocation");
    let good = b"line 1\nline 2\n// Post an Instagram story from the Mac\nline 4\n";
    let scan = must_some(
        must_ok(scan_content(good, &q, 2, alloc), "test allocation"),
        "should match phrase",
    );
    assert_eq!(scan.phrase_hits, 1);
    assert_eq!(scan.snippets[0].line_no, 3);
    assert!(scan.snippets[0].has_phrase);

    let excluded = b"// Post an Instagram story (deprecated)\n";
    assert!(must_ok(scan_content(excluded, &q, 2, alloc), "test allocation").is_none());
}

#[test]
fn long_line_snippet_preserves_hit_within_utf8_budget() {
    let alloc = test_alloc();
    let query = must_ok(Query::parse("needle", true, alloc), "parse query");
    let padding = "界".repeat(24_000);
    let mut body = std::vec::Vec::from(padding.as_bytes());
    body.extend_from_slice(b"\xff needle \x1b");
    body.extend_from_slice(padding.as_bytes());
    let scan = must_some(must_ok(scan_content(&body, &query, 1, alloc), "scan"), "hit");
    let text = must_some(scan.snippets.first(), "snippet").text.as_str();
    assert!(text.len() <= 160);
    assert!(text.contains("needle"));
    assert!(!text.chars().any(char::is_control));
}

#[test]
fn ranking_is_100_percent_deterministic_under_reversed_input_order() {
    let alloc = test_alloc();
    let query = must_ok(Query::parse("alpha beta", false, alloc), "test allocation");
    let paths = [
        ("p1/alpha.rs", "p1", b"alpha beta\n".as_slice()),
        ("p2/beta.rs", "p2", b"alpha beta\n".as_slice()),
        ("p3/alpha_beta.rs", "p3", b"alpha\n".as_slice()),
        ("p4/gamma.rs", "p4", b"beta\n".as_slice()),
    ];

    let run = |rev: bool| -> std::vec::Vec<std::string::String> {
        let mut stats = CorpusStats::default();
        let mut cands = GuardedVec::new_in(alloc);
        let iter: std::vec::Vec<_> = if rev { paths.iter().rev().collect() } else { paths.iter().collect() };
        for (p, proj, body) in iter {
            if let Some(c) = make_file_cand(p, proj, 2, body, &query, &mut stats, alloc) {
                must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
            }
        }
        let out = must_ok(
            rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc),
            "rank search results",
        );
        out.all_ranked
            .iter()
            .map(|h| std::string::String::from(h.rel_path.as_str()))
            .collect()
    };

    assert_eq!(run(false), run(true));
}

#[test]
fn ignore_rules_and_file_classifier() {
    let alloc = test_alloc();
    assert!(is_default_noise_dir("target"));
    assert!(is_default_noise_dir("node_modules"));
    assert!(!is_default_noise_dir("src"));

    assert_eq!(classify_file("photo.png"), FileClass::Binary);
    assert_eq!(classify_file("Cargo.lock"), FileClass::LockOrGenerated);
    assert_eq!(classify_file("story.mjs"), FileClass::Code);
    assert_eq!(classify_file("README.md"), FileClass::Doc);

    let mut stack = IgnoreStack::new(alloc);
    assert!(stack.push_gitignore_bytes("", b"*.log\n!important.log\nbuild/\n", alloc));
    assert!(stack.is_ignored("app.log", "app.log", false, alloc));
    assert!(!stack.is_ignored("important.log", "important.log", false, alloc));
    assert!(stack.is_ignored("build", "build", true, alloc));
    assert!(!stack.is_ignored("build", "build", false, alloc));
    let mut child = must_ok(stack.try_clone_in(alloc), "copy inherited rules");
    assert!(child.push_gitignore_bytes("src", b"*.tmp\n", alloc));
    assert!(child.is_ignored("src/app.log", "app.log", false, alloc));
    assert!(child.is_ignored("src/app.tmp", "app.tmp", false, alloc));
    assert!(!stack.is_ignored("src/app.tmp", "app.tmp", false, alloc));

    let mut anchored = IgnoreStack::new(alloc);
    assert!(anchored.push_gitignore_bytes("", b"/*.log\n\xff\n**/a?c\n", alloc));
    assert!(anchored.is_ignored("app.log", "app.log", false, alloc));
    assert!(!anchored.is_ignored("sub/app.log", "app.log", false, alloc));
    assert!(anchored.is_ignored("sub/dir/abc", "abc", false, alloc));
    assert!(!anchored.is_ignored("sub/dir/abbc", "abbc", false, alloc));
}

#[test]
fn rejected_ignore_files_preserve_inherited_rules() {
    let alloc = test_alloc();
    let mut stack = IgnoreStack::new(alloc);
    assert!(stack.push_gitignore_bytes("", b"*.log\n", alloc));
    let long_line = std::format!("!app.log\n{}", "x".repeat(4097));
    let large_file = std::vec![b'\n'; crate::ignore::MAX_GITIGNORE_BYTES + 1];
    let excess_rules = "x\n".repeat(16_384);
    for bytes in [
        b"!app.log\nbad\0name".as_slice(),
        long_line.as_bytes(),
        large_file.as_slice(),
        excess_rules.as_bytes(),
    ] {
        assert!(!stack.push_gitignore_bytes("", bytes, alloc));
        assert_eq!(stack.rules.len(), 1);
        assert!(stack.is_ignored("app.log", "app.log", false, alloc));
    }
}

#[test]
fn cli_rejects_nul_and_out_of_bounds_inputs() {
    let alloc = test_alloc();
    assert!(parse_args(&["story", "/tmp/a\0b"], alloc).is_err());
    assert!(parse_args(&["--ext=rs\0txt", "story"], alloc).is_err());
    assert!(parse_args(&["--max-depth", "65535", "--max-file-size", "67108864", "story"], alloc).is_ok());
    assert!(parse_args(&["--max-depth", "65536", "story"], alloc).is_err());
    assert!(parse_args(&["--max-file-size", "67108865", "story"], alloc).is_err());
    assert!(parse_args(&std::vec!["x"; 4097], alloc).is_err());
    assert!(parse_args(&["--ext", &"rs,".repeat(1025), "story"], alloc).is_err());
    let half = "é".repeat(16_384);
    assert!(parse_args(&[half.as_str(), &"x".repeat(32_767), "."], alloc).is_ok());
    assert!(parse_args(&[half.as_str(), half.as_str(), "."], alloc).is_err());
    assert!(Query::parse(&"x".repeat(65_537), false, alloc).is_err());
    assert!(Query::parse("a\0b", false, alloc).is_err());
    assert!(CompiledQuery::from_json(r#"{"must":["a\u0000b"]}"#, false, &[], alloc).is_err());
}

#[test]
fn structured_tab_json_and_cli_parsing() {
    let alloc = test_alloc();
    assert!((ln_f32(core::f32::consts::E) - 1.0).abs() < 1e-3);
    assert!((ln_f32(f32::from_bits(1)) + 149.0 * core::f32::consts::LN_2).abs() < 1e-4);
    assert!(bm25_idf(10_000.0, 2.0) > bm25_idf(10_000.0, 500.0));

    let sf = must_ok(try_spill_filename("post instagram story", "/Volumes/Projects", alloc), "test output");
    assert!(sf.as_str().starts_with("bfind-post-instagram-story-"));
    assert!(sf.as_str().ends_with(".txt"));

    let args = ["post", "instagram", "story", "/Volumes/Projects", "-n", "15", "-f", "tab", "-e", ".JS, ,TS", "--ext=mjs"];
    match must_ok(parse_args(&args, alloc), "parse args") {
        CliOutcome::Run(a) => {
            assert_eq!(a.query.as_str(), "post instagram story");
            assert_eq!(must_some(a.root.as_ref(), "root").as_str(), "/Volumes/Projects");
            assert_eq!(a.limit, 15);
            assert_eq!(a.format, OutputFormat::Tab);
            assert!(a.extra_exts.iter().map(|ext| ext.as_str()).eq(["js", "ts", "mjs"]));
        }
        other @ (CliOutcome::Vote(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Run, got {other:?}")
        }
    }

    assert!(parse_args(&["--ext=rs", "--nonexistent-flag", "foo"], alloc).is_err());
    for (flag, value) in [("--limit", "x"), ("--max-depth", "4294967296"), ("--max-files", "")] {
        let error = must_err(parse_args(&[flag, value, "foo"], alloc), "parse args");
        let cause = must_err(value.parse::<u32>(), "parse invalid u32");
        assert_eq!(error.message.as_str(), std::format!("{flag}: expected non-negative integer: {cause}"));
    }

    // Verify both TAB and JSON rendering produce non-empty valid output.
    let q = must_ok(Query::parse("story", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);
    if let Some(c) = make_file_cand("insta-story/story.mjs", "insta-story", 2, b"story\n", &q, &mut stats, alloc) {
        must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
    }
    let out = must_ok(
        rank_and_diversify(cands, &stats, &q, RankConfig::default(), alloc),
        "rank search results",
    );
    let meta = RenderMeta {
        query: "story",
        root_display: ".",
        elapsed_ms: 1,
        color: ColorSupport::None,
        spill_path: None,
        highlight_terms: &["story"],
        case_sensitive: false,
        index_freshness: IndexFreshness::Fresh,
        show_explain: false,
    };
    let tab = must_ok(try_render_output(&out, &stats, OutputFormat::Tab, meta, alloc), "test output");
    let json = must_ok(try_render_output(&out, &stats, OutputFormat::Json, meta, alloc), "test output");
    assert!(tab.as_str().contains("insta-story/story.mjs"));
    assert!(json.as_str().contains("\"insta-story/story.mjs\""));
}

fn code_input<'a>(rel_path: &'a str, project_bucket: &'a str, size: u64, mtime_secs: u64) -> FileInput<'a> {
    FileInput { rel_path, project_bucket, depth: 2, size, mtime_secs, file_class: FileClass::Code }
}

fn default_test_index_cfg() -> IndexConfig {
    IndexConfig {
        include_hidden: false,
        no_ignore: false,
        max_depth: 64,
        max_file_size: 2 * 1024 * 1024,
    }
}

#[test]
fn index_rejects_nul_project_and_excess_postings() {
    let alloc = test_alloc();
    let build = || IndexBuilder::new(hash_root_path(b"/demo"), default_test_index_cfg(), 0, alloc);
    let mut dirs = build();
    dirs.add_dir("src", "demo\0bad", 1, false, 0);
    assert!(matches!(dirs.finish_to_bytes(), Err(IndexError::CorruptLayout(_))));

    let mut files = build();
    let trigrams: std::vec::Vec<u16> = (0..=u16::MAX).take(MAX_TRIGRAMS_PER_FILE + 1).collect();
    files.add_file_with_trigrams(code_input("src/a.rs", "src", 10_000, 0), 2000, false, true, &trigrams);
    assert!(matches!(files.finish_to_bytes(), Err(IndexError::CorruptLayout(_))));
}

#[test]
fn index_roundtrip_determinism_and_always_scan_overflow() {
    let alloc = test_alloc();
    let root_hash = hash_root_path(b"/Volumes/Projects/demo");
    let fname = must_ok(try_index_filename_for_hash(&root_hash, alloc), "test output");
    assert_eq!(fname.len(), 64 + 5);
    assert!(fname.as_str().ends_with(".bidx"));

    // Construct a synthetic file with > MAX_TRIGRAMS_PER_FILE (8,192) distinct trigrams!
    let mut big_blob = std::vec::Vec::new();
    let alpha = b"abcdefghijklmnopqrstuvwxyz0123456789";
    'outer: for &a in alpha {
        for &b in alpha {
            for &c in alpha {
                big_blob.extend_from_slice(&[a, b, c, b' ']);
                if big_blob.len() / 4 > MAX_TRIGRAMS_PER_FILE + 256 {
                    break 'outer;
                }
            }
        }
    }

    let build = |reverse: bool| -> GuardedVec<'static, u8> {
        let mut builder = IndexBuilder::new(root_hash, default_test_index_cfg(), 1_750_000_123, alloc);
        let mut extractor = TrigramExtractor::new();

        let dirs = [
            ("andrewgazelka/insta-story", "andrewgazelka/insta-story", 2u16, true, 1_750_000_010u64),
            ("crates/bfind", "crates/bfind", 2u16, true, 1_750_000_020u64),
        ];
        if reverse {
            for &(rp, pb, d, pr, mt) in dirs.iter().rev() {
                builder.add_dir(rp, pb, d, pr, mt);
            }
        } else {
            for &(rp, pb, d, pr, mt) in dirs.iter() {
                builder.add_dir(rp, pb, d, pr, mt);
            }
        }

        let mut files: [(&str, &str, u16, u64, FileClass, Option<&[u8]>); 4] = [
            (
                "andrewgazelka/insta-story/story.mjs",
                "andrewgazelka/insta-story",
                3,
                1_750_000_050,
                FileClass::Code,
                Some(b"// Post an Instagram story from the Mac\nexport function postStory() {}\n"),
            ),
            (
                "crates/bfind/src/lib.rs",
                "crates/bfind",
                4,
                1_750_000_060,
                FileClass::Code,
                Some(b"pub mod index;\npub fn search_trigrams() {}\n"),
            ),
            (
                "assets/logo.png",
                "assets",
                2,
                1_750_000_070,
                FileClass::Binary,
                None,
            ),
            (
                "dist/minified.bundle.js",
                "dist",
                2,
                1_750_000_080,
                FileClass::LockOrGenerated,
                Some(big_blob.as_slice()),
            ),
        ];

        if reverse {
            files.reverse();
        }
        for &(rel_path, project_bucket, depth, mtime_secs, file_class, body) in files.iter() {
            let size = body.map_or(4096, |b| len_u64(b.len()));
            builder.add_file_with_bytes(
                FileInput { rel_path, project_bucket, depth, size, mtime_secs, file_class },
                body,
                &mut extractor,
            );
        }

        let (bytes, _hdr) = must_ok(builder.finish_to_bytes(), "serialize index");
        bytes
    };

    let bytes_fwd = build(false);
    let bytes_rev = build(true);
    // 100% deterministic wire bytes independent of parallel worker merge order!
    assert_eq!(bytes_fwd.as_slice(), bytes_rev.as_slice());

    let view = must_ok(IndexView::open(bytes_fwd.as_slice(), Some(root_hash)), "open verified index");
    assert_eq!(view.header().version, INDEX_VERSION);
    assert_eq!(view.header().built_at_secs, 1_750_000_123);
    assert_eq!(view.dir_count(), 2);
    assert_eq!(view.file_count(), 4);
    assert_eq!(view.always_scan_count(), 1);

    let d0 = must_some(view.dir(0), "first directory");
    assert_eq!(d0.rel_path, "andrewgazelka/insta-story");
    assert_eq!(d0.project_bucket, "andrewgazelka/insta-story");
    assert_eq!(d0.depth, 2);
    assert!(d0.is_project_root);
    assert_eq!(d0.dir_mtime_secs, 1_750_000_010);

    let f_story = must_some(view.find_file_by_path("andrewgazelka/insta-story/story.mjs"), "indexed file");
    assert_eq!(f_story.file_class, FileClass::Code);
    assert_eq!(f_story.mtime_secs, 1_750_000_050);
    assert!(f_story.content_indexed);
    assert!(!f_story.always_scan);
    assert!(f_story.doc_len_approx > 0);

    let f_big = must_some(view.find_file_by_path("dist/minified.bundle.js"), "indexed file");
    assert!(f_big.always_scan, "overflow file with > 8192 trigrams must go to always_scan");
    let always_ids: std::vec::Vec<u32> = view.always_scan_ids().collect();
    assert_eq!(always_ids, [f_big.file_id]);

    let f_bin = must_some(view.find_file_by_path("assets/logo.png"), "indexed file");
    assert_eq!(f_bin.file_class, FileClass::Binary);
    assert!(!f_bin.content_indexed);
}

#[test]
fn postings_decode_adjacent_ids_and_reject_invalid_varints() {
    // The first ID is absolute. Subsequent values count skipped IDs.
    let ids = IndexView::decode_postings(&[0, 0, 127, 0x80, 1], 4);
    assert!(ids.eq([0u32, 1, 129, 258]));
    assert!(IndexView::decode_postings(&[1, 2], 1).eq([1u32]));

    let malformed: &[&[u8]] = &[
        &[0x80],                         // truncated
        &[0x80, 0, 1],                   // redundant high zero
        &[0xff, 0xff, 0xff, 0xff, 0x10, 1], // exceeds u32
        &[0x80, 0x80, 0x80, 0x80, 0x80, 1], // sixth byte
    ];
    for &bytes in malformed {
        let mut ids = IndexView::decode_postings(bytes, 2);
        assert_eq!(ids.next(), None);
        assert_eq!(ids.next(), None);
    }
    let mut ids = IndexView::decode_postings(&[0xff, 0xff, 0xff, 0xff, 0x0f, 0, 1], 3);
    assert_eq!(ids.next(), Some(u32::MAX));
    assert_eq!(ids.next(), None);
    assert_eq!(ids.next(), None);
}

#[test]
fn index_rejects_corrupt_truncated_bad_magic_version_and_root_loudly() {
    let alloc = test_alloc();
    let root_hash = hash_root_path(b"/Volumes/Projects/blaze");
    let mut builder = IndexBuilder::new(root_hash, default_test_index_cfg(), 1_750_000_000, alloc);
    let mut extractor = TrigramExtractor::new();
    builder.add_dir("src", "blaze", 1, true, 100);
    builder.add_file_with_bytes(
        code_input("src/main.rs", "blaze", 18, 200),
        Some(b"fn main() { ok() }"),
        &mut extractor,
    );
    let (bytes, _) = must_ok(builder.finish_to_bytes(), "serialize index");

    // 1. Truncated buffer
    assert_eq!(
        must_err(IndexView::open(&bytes.as_slice()[..16], Some(root_hash)), "open index"),
        IndexError::Truncated,
    );
    assert_eq!(
        must_err(IndexView::open(&bytes.as_slice()[..bytes.len() - 1], Some(root_hash)), "open index"),
        IndexError::ChecksumMismatch
    );

    // 2. Bad magic
    let mut bad_magic = bytes.as_slice().to_vec();
    bad_magic[0] = b'X';
    assert_eq!(
        must_err(IndexView::open(&bad_magic, Some(root_hash)), "open index"),
        IndexError::BadMagic(*b"XFX1")
    );

    // 3. Reject both the previous format and an unknown future version.
    let mut bad_ver = bytes.as_slice().to_vec();
    for found in [3u32, 99] {
        bad_ver[4..8].copy_from_slice(&found.to_le_bytes());
        assert_eq!(
            must_err(IndexView::open(&bad_ver, Some(root_hash)), "open index"),
            IndexError::UnsupportedVersion { found, expected: INDEX_VERSION }
        );
    }

    // 4. Single flipped payload byte -> BLAKE3 checksum mismatch!
    let mut flipped = bytes.as_slice().to_vec();
    let mid = flipped.len() / 2;
    flipped[mid] ^= 0x01;
    assert_eq!(
        must_err(IndexView::open(&flipped, Some(root_hash)), "open index"),
        IndexError::ChecksumMismatch
    );

    // 5. Flipped checksum byte -> BLAKE3 checksum mismatch!
    let mut bad_sum = bytes.as_slice().to_vec();
    let last = bad_sum.len() - 1;
    bad_sum[last] ^= 0x80;
    assert_eq!(
        must_err(IndexView::open(&bad_sum, Some(root_hash)), "open index"),
        IndexError::ChecksumMismatch
    );

    // 6. Wrong root hash -> RootHashMismatch!
    let other_root = hash_root_path(b"/Volumes/Projects/other");
    assert_eq!(
        must_err(IndexView::open(bytes.as_slice(), Some(other_root)), "open index"),
        IndexError::RootHashMismatch
    );
}

#[test]
fn v4_rejects_forged_layout_paths_and_postings_with_valid_checksums() {
    use crate::index::{HEADER_LEN, inspect_merkle_prefix, validate_index_header};

    let root = [7; 32];
    let mut builder = IndexBuilder::new(root, default_test_index_cfg(), 100, test_alloc());
    builder.add_dir("src", "demo", 1, false, 100);
    builder.add_file_with_trigrams(code_input("src/a", "demo", 3, 100), 1, false, true, &[0]);
    builder.add_file_with_trigrams(code_input("src/b", "demo", 3, 100), 0, false, false, &[]);
    builder.add_file_with_trigrams(code_input("src/c", "demo", 3, 100), 1, true, true, &[]);
    let (bytes, _) = must_ok(builder.finish_to_bytes(), "serialize index");
    let original = bytes.as_slice();
    assert_eq!(INDEX_VERSION, 4);
    must_ok(validate_index_header(&original[..HEADER_LEN], original.len()), "validate index header");
    must_ok(IndexView::open(original, Some(root)), "open index");
    let info = must_ok(inspect_merkle_prefix(original), "inspect merkle prefix");
    assert_eq!(info.chunk_count, 1);
    assert_eq!(&original[info.meta_end..info.payload_end], &[0]);
    for end in 0..original.len() {
        assert!(IndexView::open(&original[..end], Some(root)).is_err());
    }

    // In a single-chunk index the chunk digest and Merkle root are identical.
    let reject = |offset: usize, replacement: &[u8]| {
        let mut forged = original.to_vec();
        forged[offset..offset + replacement.len()].copy_from_slice(replacement);
        if (64..88).contains(&offset) || (104..136).contains(&offset) {
            assert!(validate_index_header(&forged[..HEADER_LEN], forged.len()).is_err());
        }
        let end = info.payload_end;
        let digest = blaze_blake3::hash(&forged[..end]);
        forged[end..end + 32].copy_from_slice(&digest);
        forged[end + 36..].copy_from_slice(&digest);
        for result in [IndexView::open(&forged, Some(root)), IndexView::open_lazy(&forged, Some(root))] {
            assert!(
                matches!(result, Err(IndexError::CorruptLayout(_) | IndexError::InvalidUtf8(_))),
                "unexpected result at offset {offset} for {replacement:?}: {result:?}"
            );
        }
    };

    // Table counts, chunk count, aggregate counters, and arena lengths.
    for offset in [64, 68, 72, 76, 80, 84] {
        reject(offset, &u32::MAX.to_le_bytes());
    }
    for offset in [88, 96, 104, 112, 120, 128] {
        reject(offset, &u64::MAX.to_le_bytes());
    }
    let dir = HEADER_LEN + 8 + "demo".len();
    let file = dir + 24 + "src".len();
    let path = file + 3 * 36;
    assert_eq!(&original[path..path + 5], b"src/a");
    reject(dir + 6, &0u16.to_le_bytes());
    reject(file + 6, &1u16.to_le_bytes());
    reject(dir + 24, b"../");
    reject(file + 8, &u32::MAX.to_le_bytes()); // bucket id
    reject(file + 4, &u16::MAX.to_le_bytes()); // path length
    for bad in [b"../aa", b"/root", b"a//bb", b"a/./b", b"a/\0bb", b"a/\xffbb"] {
        reject(path, bad);
    }
    let trigram = info.meta_end - 20;
    reject(trigram - 4, &u32::MAX.to_le_bytes()); // always-scan id
    reject(trigram + 4, &u32::MAX.to_le_bytes()); // posting count
    reject(trigram + 8, &u64::MAX.to_le_bytes()); // posting offset
    reject(trigram + 16, &u32::MAX.to_le_bytes()); // posting length
    // Non-indexed, always-scan, out-of-range, and truncated varint.
    for id in [1, 2, 3, 0x80] {
        reject(info.meta_end, &[id]);
    }
}

#[test]
fn trigram_candidate_set_is_100_percent_superset_of_brute_force() {
    let alloc = test_alloc();
    let root_hash = hash_root_path(b"/Volumes/Projects/recall-test");
    let mut builder = IndexBuilder::new(root_hash, default_test_index_cfg(), 1_750_000_000, alloc);
    let mut extractor = TrigramExtractor::new();

    // Build an overflow file that also contains "secret_needle" so we verify always_scan recall!
    let mut overflow_body = std::vec::Vec::from(b"const secret_needle = 'instagram story';\n".as_slice());
    let alpha = b"abcdefghijklmnopqrstuvwxyz0123456789";
    'outer: for &a in alpha {
        for &b in alpha {
            for &c in alpha {
                overflow_body.extend_from_slice(&[a, b, c, b' ']);
                if overflow_body.len() / 4 > MAX_TRIGRAMS_PER_FILE + 256 {
                    break 'outer;
                }
            }
        }
    }

    let corpus: [(&str, &[u8]); 8] = [
        ("a/story.mjs", b"// Post an Instagram story from the Mac\nexport async function postStory() {}\n"),
        ("b/install.sh", b"#!/bin/sh\necho installing packages\n"),
        ("c/stories.md", b"# User Stories\nSome stories about Rust and Go io.\n"),
        ("d/post.rs", b"pub fn send_post(_url: &str) {}\n"),
        ("e/short.rs", b"use std::io;\nfn go() -> io::Result<()> { Ok(()) }\n"),
        ("f/punct.rs", b"let x = a +++ b;\n"),
        ("g/mixed_case.ts", b"const INSTAGRAM_STORY = 'STORY.MJS';\n"),
        ("h/overflow.js", overflow_body.as_slice()),
    ];

    for &(path, body) in corpus.iter() {
        builder.add_file_with_bytes(
            code_input(path, "proj", len_u64(body.len()), 1_750_000_000),
            Some(body),
            &mut extractor,
        );
    }

    let (bytes, _) = must_ok(builder.finish_to_bytes(), "serialize index");
    let view = must_ok(IndexView::open(bytes.as_slice(), Some(root_hash)), "open index");

    // Test every query class: single-term, multi-term, stopword+multi-term, OR-group, quoted phrase,
    // short <3-char terms, punctuation-only, mixed-case, dotted/hyphenated!
    let queries = [
        "story",
        "instagram",
        "story.mjs",
        "post instagram story",
        "post an instagram story",
        "insta|story|stories",
        "\"instagram story\"",
        "io",
        "go story",
        "+++",
        "secret_needle",
        "nonexistent_xyzzy_token",
    ];

    for q_str in queries {
        let query = must_ok(Query::parse(q_str, false, alloc), "test allocation");
        let plan = must_ok(query_candidates(&view, &query, usize::MAX, &[], alloc), "query candidates");

        for &(path, body) in corpus.iter() {
            let brute_hit = must_ok(scan_content(body, &query, 0, alloc), "test allocation").is_some();
            if brute_hit {
                let rec = must_some(view.find_file_by_path(path), "indexed file");
                assert!(
                    plan.file_ids.as_slice().binary_search(&rec.file_id).is_ok(),
                    "RECALL BUG for query `{q_str}`: brute-force matched `{path}` (id {}) but trigram candidates missed it!",
                    rec.file_id
                );
            }
        }
    }

    // Also verify high selectivity on a specific term: "instagram" must NOT return `b/install.sh` or `d/post.rs`!
    let q_ig = must_ok(Query::parse("instagram", false, alloc), "test allocation");
    let plan_ig = must_ok(query_candidates(&view, &q_ig, usize::MAX, &[], alloc), "query candidates");
    let install_id = must_some(view.find_file_by_path("b/install.sh"), "indexed file").file_id;
    let post_id = must_some(view.find_file_by_path("d/post.rs"), "indexed file").file_id;
    assert!(plan_ig.file_ids.as_slice().binary_search(&install_id).is_err());
    assert!(plan_ig.file_ids.as_slice().binary_search(&post_id).is_err());
}

#[test]
fn index_incremental_update_handles_modify_add_delete_byte_identically() {
    let alloc = test_alloc();
    let root_hash = hash_root_path(b"/Volumes/Projects/incr-test");
    let cfg = default_test_index_cfg();
    let mut extractor = TrigramExtractor::new();

    // Initial state: 3 files (`keep.rs`, `modify.rs`, `delete.rs`)
    let mut b1 = IndexBuilder::new(root_hash, cfg, 1000, alloc);
    b1.add_dir("src", "demo", 1, true, 1000);
    b1.add_file_with_bytes(
        code_input("src/delete.rs", "demo", 20, 100),
        Some(b"fn vanished_token() {}"),
        &mut extractor,
    );
    b1.add_file_with_bytes(
        code_input("src/keep.rs", "demo", 21, 100),
        Some(b"fn unchanged_alpha() {}"),
        &mut extractor,
    );
    b1.add_file_with_bytes(
        code_input("src/modify.rs", "demo", 18, 100),
        Some(b"fn old_version() {}"),
        &mut extractor,
    );
    let (bytes1, _) = must_ok(b1.finish_to_bytes(), "serialize index");
    let view1 = must_ok(IndexView::open(bytes1.as_slice(), Some(root_hash)), "open index");

    // Incremental change at t = 2000:
    // - DELETE `src/delete.rs`
    // - KEEP `src/keep.rs` (ZERO disk read!)
    // - MODIFY `src/modify.rs` -> `fn brand_new_beta() {}`
    // - ADD `src/added.rs` -> `fn added_gamma() {}`
    let mut new_dirs = GuardedVec::new_in(alloc);
    must_ok(
        new_dirs.try_push(DirInput {
            rel_path: s("src", alloc),
            project_bucket: s("demo", alloc),
            depth: 1,
            is_project_root: true,
            dir_mtime_secs: 2000,
        }).map_err(|e| e.why),
        "test allocation",
    );

    let keep_old = must_some(view1.find_file_by_path("src/keep.rs"), "indexed file");
    let mut kept = GuardedVec::new_in(alloc);
    must_ok(
        kept.try_push(KeptFileInput {
            old_file_id: keep_old.file_id,
            rel_path: s(keep_old.rel_path, alloc),
            project_bucket: s(keep_old.project_bucket, alloc),
            depth: keep_old.depth,
            size: keep_old.size,
            mtime_secs: keep_old.mtime_secs,
            file_class: keep_old.file_class,
            doc_len_approx: keep_old.doc_len_approx,
            always_scan: keep_old.always_scan,
            content_indexed: keep_old.content_indexed,
        }).map_err(|e| e.why),
        "test allocation",
    );

    let mod_body = b"fn brand_new_beta() {}";
    let mut mod_tris = GuardedVec::new_in(alloc);
    assert!(matches!(extractor.extract_into(mod_body, &mut mod_tris), ExtractOutcome::Indexed(_)));

    let add_body = b"fn added_gamma() {}";
    let mut add_tris = GuardedVec::new_in(alloc);
    assert!(matches!(extractor.extract_into(add_body, &mut add_tris), ExtractOutcome::Indexed(_)));

    let mut changed = GuardedVec::new_in(alloc);
    must_ok(
        changed.try_push(ChangedFileInput {
            rel_path: s("src/modify.rs", alloc),
            project_bucket: s("demo", alloc),
            depth: 2,
            size: len_u64(mod_body.len()),
            mtime_secs: 2000,
            file_class: FileClass::Code,
            doc_len_approx: must_ok(u32::try_from((mod_body.len() / 5).max(1)), "doc length fits u32"),
            always_scan: false,
            content_indexed: true,
            trigrams: mod_tris,
        }).map_err(|e| e.why),
        "test allocation",
    );
    must_ok(
        changed.try_push(ChangedFileInput {
            rel_path: s("src/added.rs", alloc),
            project_bucket: s("demo", alloc),
            depth: 2,
            size: len_u64(add_body.len()),
            mtime_secs: 2000,
            file_class: FileClass::Code,
            doc_len_approx: must_ok(u32::try_from((add_body.len() / 5).max(1)), "doc length fits u32"),
            always_scan: false,
            content_indexed: true,
            trigrams: add_tris,
        }).map_err(|e| e.why),
        "test allocation",
    );

    let (incr_bytes, _) = must_ok(
        update_index_incremental(&view1, 2000, new_dirs, kept, changed, alloc),
        "update index incremental",
    );
    let view2 = must_ok(IndexView::open(incr_bytes.as_slice(), Some(root_hash)), "open index");

    // 1. Deleted file is gone and its unique token no longer matches!
    assert!(view2.find_file_by_path("src/delete.rs").is_none());
    let q_del = must_ok(Query::parse("vanished_token", false, alloc), "test allocation");
    assert!(must_ok(query_candidates(&view2, &q_del, usize::MAX, &[], alloc), "query candidates").file_ids.is_empty());

    // 2. Modified file's OLD token is gone and NEW token matches!
    let q_old = must_ok(Query::parse("old_version", false, alloc), "test allocation");
    assert!(must_ok(query_candidates(&view2, &q_old, usize::MAX, &[], alloc), "query candidates").file_ids.is_empty());
    let q_new = must_ok(Query::parse("brand_new_beta", false, alloc), "test allocation");
    let mod_id = must_some(view2.find_file_by_path("src/modify.rs"), "indexed file").file_id;
    assert_eq!(
        must_ok(query_candidates(&view2, &q_new, usize::MAX, &[], alloc), "query candidates").file_ids.as_slice(),
        [mod_id],
    );

    // 3. Added file matches!
    let q_add = must_ok(Query::parse("added_gamma", false, alloc), "test allocation");
    let add_id = must_some(view2.find_file_by_path("src/added.rs"), "indexed file").file_id;
    assert_eq!(
        must_ok(query_candidates(&view2, &q_add, usize::MAX, &[], alloc), "query candidates").file_ids.as_slice(),
        [add_id],
    );

    // 4. Unchanged kept file STILL matches without ever being re-read!
    let q_keep = must_ok(Query::parse("unchanged_alpha", false, alloc), "test allocation");
    let keep_id = must_some(view2.find_file_by_path("src/keep.rs"), "indexed file").file_id;
    assert_eq!(
        must_ok(query_candidates(&view2, &q_keep, usize::MAX, &[], alloc), "query candidates").file_ids.as_slice(),
        [keep_id],
    );

    // 5. Incremental output is BYTE-FOR-BYTE IDENTICAL to a full cold rebuild!
    let mut b_cold = IndexBuilder::new(root_hash, cfg, 2000, alloc);
    b_cold.add_dir("src", "demo", 1, true, 2000);
    b_cold.add_file_with_bytes(
        code_input("src/keep.rs", "demo", 21, 100),
        Some(b"fn unchanged_alpha() {}"),
        &mut extractor,
    );
    b_cold.add_file_with_bytes(
        code_input("src/modify.rs", "demo", len_u64(mod_body.len()), 2000),
        Some(mod_body),
        &mut extractor,
    );
    b_cold.add_file_with_bytes(
        code_input("src/added.rs", "demo", len_u64(add_body.len()), 2000),
        Some(add_body),
        &mut extractor,
    );
    let (cold_bytes, _) = must_ok(b_cold.finish_to_bytes(), "serialize index");
    assert_eq!(incr_bytes.as_slice(), cold_bytes.as_slice());
}

#[test]
fn cli_parses_index_flags() {
    let alloc = test_alloc();

    match must_ok(parse_args(&["--index-only", "/Volumes/Projects"], alloc), "parse args") {
        CliOutcome::Run(a) => {
            assert!(a.index_only);
            assert!(a.query.is_empty());
            assert_eq!(must_some(a.root.as_ref(), "root").as_str(), "/Volumes/Projects");
        }
        other @ (CliOutcome::Vote(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Run, got {other:?}")
        }
    }

    match must_ok(
        parse_args(&["--reindex", "--index-path", "/tmp/custom.bidx", "insta story", "/Volumes/Projects"], alloc),
        "parse args",
    ) {
        CliOutcome::Run(a) => {
            assert!(a.reindex);
            assert_eq!(must_some(a.index_path.as_ref(), "index path").as_str(), "/tmp/custom.bidx");
            assert_eq!(a.query.as_str(), "insta story");
            assert_eq!(must_some(a.root.as_ref(), "root").as_str(), "/Volumes/Projects");
        }
        other @ (CliOutcome::Vote(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Run, got {other:?}")
        }
    }

    match must_ok(parse_args(&["--no-index", "foo"], alloc), "parse args") {
        CliOutcome::Run(a) => {
            assert!(a.no_index);
            assert_eq!(a.query.as_str(), "foo");
        }
        other @ (CliOutcome::Vote(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Run, got {other:?}")
        }
    }

    assert!(parse_args(&["--index-only", "--no-index"], alloc).is_err());
    assert!(parse_args(&["--index-only", "a", "b"], alloc).is_err());

    // Verify 2-level chunked BLAKE3 Merkle checksum matches parallel chunk combination!
    let mut big = std::vec::Vec::with_capacity(CHECKSUM_CHUNK_SIZE * 2 + 123);
    for i in 0..(CHECKSUM_CHUNK_SIZE * 2 + 123) {
        big.push((i.wrapping_mul(31) ^ (i >> 8)).to_le_bytes()[0]);
    }
    let serial = compute_index_checksum(&big);
    let chunk_hashes: std::vec::Vec<[u8; 32]> = big
        .chunks(CHECKSUM_CHUNK_SIZE)
        .map(blaze_blake3::hash)
        .collect();
    assert_eq!(chunk_hashes.len(), 3);
    assert_eq!(serial, combine_chunk_hashes(&chunk_hashes));
}

#[test]
fn expressive_queries_tab_json_explain_and_boolean_eval() {
    let alloc = test_alloc();

    let cq = must_ok(
        CompiledQuery::from_cli_str("(insta OR instagram) AND story !install", false, &[], alloc),
        "parse boolean query",
    );
    assert!(cq.strict_boolean);
    let explain = must_ok(cq.try_format_explain(alloc), "test output");
    assert!(explain.as_str().contains("AST:"));
    assert!(explain.as_str().contains("Trigrams:"));

    let ctx_hit = DocEvalContext {
        is_dir: false,
        rel_path: "insta-story/story.mjs",
        basename: "story.mjs",
        parent: "insta-story",
        ext: Some("mjs"),
        depth: 2,
        file_size: 256,
        mtime_secs: 1_750_000_000,
        now_secs: 1_750_000_100,
        file_class: FileClass::Code,
        content_bytes: Some(b"Post an Instagram story from macOS"),
        code_symbols: None,
        pdf: None,
        video: None,
        image: None,
        subtitle_text: None,
        case_sensitive: false,
    };
    assert!(eval_query_on_doc(&cq, &ctx_hit));

    let ctx_excl = DocEvalContext {
        content_bytes: Some(b"Install Instagram story helper"),
        ..ctx_hit
    };
    assert!(!eval_query_on_doc(&cq, &ctx_excl), "!install must exclude matching doc");

    let content_only = DocEvalContext {
        rel_path: "docs/readme.md",
        basename: "readme.md",
        parent: "docs",
        ext: Some("md"),
        ..ctx_hit
    };
    assert!(eval_query_on_doc(&cq, &content_only));
    let excluded_body = DocEvalContext { content_bytes: ctx_excl.content_bytes, ..content_only };
    assert!(!eval_query_on_doc(&cq, &excluded_body));

    // Proximity phrase `"post story"~5` matches within 5 words, rejects beyond 5 words!
    let cq_prox = must_ok(
        CompiledQuery::from_cli_str("\"post story\"~3", false, &[], alloc),
        "compile query",
    );
    let ctx_near = DocEvalContext { content_bytes: Some(b"post an instagram story today"), ..ctx_hit };
    let ctx_far = DocEvalContext { content_bytes: Some(b"post one two three four five story"), ..ctx_hit };
    assert!(eval_query_on_doc(&cq_prox, &ctx_near));
    assert!(!eval_query_on_doc(&cq_prox, &ctx_far));

    // `--query-tab` & `--query-json` LLM structured queries!
    let tab_cq = must_ok(
        CompiledQuery::from_tab(
            "{must: [\"instagram\" \"story\"] must_not: [\"install\"]}",
            false,
            &[],
            alloc,
        ),
        "parse tab query",
    );
    assert!(tab_cq.strict_boolean);
    assert!(eval_query_on_doc(&tab_cq, &ctx_hit));
    assert!(!eval_query_on_doc(&tab_cq, &ctx_excl));

    let json_cq = must_ok(
        CompiledQuery::from_json(
            r#"{"must":["instagram","story"],"must_not":["install"]}"#,
            false,
            &[],
            alloc,
        ),
        "parse json query",
    );
    assert!(eval_query_on_doc(&json_cq, &ctx_hit));
    assert!(!eval_query_on_doc(&json_cq, &ctx_excl));

    // Boost multiplier `story^3` propagates into `legacy.terms`!
    let cq_boost = must_ok(
        CompiledQuery::from_cli_str("insta story^3", false, &[], alloc),
        "compile query",
    );
    let story_term = must_some(
        cq_boost.legacy.terms.iter().find(|t| t.lower.as_str() == "story"),
        "story term",
    );
    assert!((story_term.boost - 3.0).abs() < 1e-4);

    // CLI parsing for all new flags!
    match must_ok(
        parse_args(&["--explain", "(insta OR instagram) AND story !install"], alloc),
        "parse args",
    ) {
        CliOutcome::Run(a) => {
            assert!(a.explain);
            assert_eq!(a.query.as_str(), "(insta OR instagram) AND story !install");
        }
        other @ (CliOutcome::Vote(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Run, got {other:?}")
        }
    }
    match must_ok(parse_args(&["--query-tab", "{must: [\"story\"]}", "/tmp"], alloc), "parse args") {
        CliOutcome::Run(a) => {
            assert_eq!(must_some(a.query_tab.as_ref(), "query tab").as_str(), "{must: [\"story\"]}");
            assert_eq!(must_some(a.root.as_ref(), "root").as_str(), "/tmp");
        }
        other @ (CliOutcome::Vote(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Run, got {other:?}")
        }
    }
    assert!(parse_args(&["--query-tab", "{}", "--query-json", "{}"], alloc).is_err());
    assert!(matches!(
        must_ok(parse_args(&["--emit-msl"], alloc), "parse args"),
        CliOutcome::Run(a) if a.emit_msl
    ));
    assert!(matches!(
        must_ok(parse_args(&["--gpu-info"], alloc), "parse args"),
        CliOutcome::Run(a) if a.gpu_info
    ));
    assert!(matches!(
        must_ok(parse_args(&["--verify-full", "foo"], alloc), "parse args"),
        CliOutcome::Run(a) if a.verify_full
    ));
}

#[test]
fn multimodal_code_symbols_pdf_and_subtitles_evaluation() {
    let alloc = test_alloc();

    // 1. Code symbols (`fn:rank_and_diversify`) matches definition line ONLY, not call sites!
    let src = b"// header\nfn helper() { rank_and_diversify(); }\npub fn rank_and_diversify(x: u32) {}\n";
    let syms = bfind_extract::extract_code_symbols(src, bfind_extract::CodeLang::Rust, 256, alloc);
    let cq_fn = must_ok(
        CompiledQuery::from_cli_str("fn:rank_and_diversify", false, &[], alloc),
        "compile query",
    );
    assert!(cq_fn.needs_code_symbols);

    let ctx_def = DocEvalContext {
        is_dir: false,
        rel_path: "src/rank.rs",
        basename: "rank.rs",
        parent: "src",
        ext: Some("rs"),
        depth: 2,
        file_size: len_u64(src.len()),
        mtime_secs: 1_750_000_000,
        now_secs: 1_750_000_100,
        file_class: FileClass::Code,
        content_bytes: Some(src),
        code_symbols: Some(syms.as_slice()),
        pdf: None,
        video: None,
        image: None,
        subtitle_text: None,
        case_sensitive: false,
    };
    assert!(eval_query_on_doc(&cq_fn, &ctx_def));
    let matched = must_ok(find_matching_symbols(&cq_fn, syms.as_slice(), 2, alloc), "test allocation");
    assert_eq!(matched.len(), 1);
    assert_eq!(matched[0].line_no, 3);
    let line3 = must_ok(extract_source_line(src, matched[0].line_no, alloc), "test allocation");
    assert!(line3.as_str().contains("pub fn rank_and_diversify"));

    // Call-site-only file MUST NOT match `fn:rank_and_diversify`!
    let call_only = b"fn caller() { rank_and_diversify(); }\n";
    let call_syms = bfind_extract::extract_code_symbols(call_only, bfind_extract::CodeLang::Rust, 256, alloc);
    let ctx_call = DocEvalContext { content_bytes: Some(call_only), code_symbols: Some(call_syms.as_slice()), ..ctx_def };
    assert!(!eval_query_on_doc(&cq_fn, &ctx_call));

    // 2. Compressed PDF extraction (`blaze-deflate` /FlateDecode) + `kind:pdf pages:>=1`!
    let stream_body = b"BT /F1 12 Tf (Attention Is All You Need) Tj ET";
    let mut compressed = blaze_own::Vec::new_in(alloc);
    must_ok(
        blaze_deflate::zlib(stream_body, blaze_deflate::Level::Default, alloc, &mut compressed),
        "compress stream",
    );
    let mut pdf_bytes = std::vec::Vec::new();
    pdf_bytes.extend_from_slice(b"%PDF-1.4\n1 0 obj << /Type /Page >> endobj\n2 0 obj << /Title (Attention Paper) >> endobj\n3 0 obj << /Filter /FlateDecode /Length ");
    pdf_bytes.extend_from_slice(std::format!("{}", compressed.len()).as_bytes());
    pdf_bytes.extend_from_slice(b" >>\nstream\n");
    pdf_bytes.extend_from_slice(compressed.as_slice());
    pdf_bytes.extend_from_slice(b"\nendstream\nendobj\n%%EOF\n");

    let pdf_doc = bfind_extract::extract_pdf(&pdf_bytes, bfind_extract::PdfLimits::standard(), alloc);
    assert_eq!(pdf_doc.page_count, 1);
    assert!(pdf_doc.text.as_str().contains("Attention Is All You Need"));

    let cq_pdf = must_ok(
        CompiledQuery::from_cli_str("attention kind:pdf pages:>=1", false, &[], alloc),
        "compile query",
    );
    assert!(cq_pdf.needs_pdf);
    let ctx_pdf = DocEvalContext {
        is_dir: false,
        rel_path: "papers/attention.pdf",
        basename: "attention.pdf",
        parent: "papers",
        ext: Some("pdf"),
        depth: 2,
        file_size: len_u64(pdf_bytes.len()),
        mtime_secs: 1_750_000_000,
        now_secs: 1_750_000_100,
        file_class: FileClass::Binary,
        content_bytes: Some(pdf_doc.text.as_bytes()),
        code_symbols: None,
        pdf: Some(&pdf_doc),
        video: None,
        image: None,
        subtitle_text: None,
        case_sensitive: false,
    };
    assert!(eval_query_on_doc(&cq_pdf, &ctx_pdf));
}

fn make_test_png_rgb<'id>(
    width: u32,
    height: u32,
    r: u8,
    g: u8,
    b: u8,
    cx: &BrandedAlloc<'id, SharedAlloc<'static>>,
) -> BrandedVec<'id, u8> {
    let buffer = || LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
    let mut out = buffer();
    out.extend_from_slice(cx, &[0x89, b'P', b'N', b'G', 0x0D, 0x0A, 0x1A, 0x0A]);
    let push_chunk = |dst: &mut BrandedVec<'id, u8>, ctype: &[u8; 4], data: &[u8]| {
        let chunk_len = must_ok(u32::try_from(data.len()), "PNG chunk length fits u32");
        dst.extend_from_slice(cx, &chunk_len.to_be_bytes());
        dst.extend_from_slice(cx, ctype);
        dst.extend_from_slice(cx, data);
        dst.extend_from_slice(cx, &[0u8; 4]); // CRC placeholder (not checked by decoder)
    };
    let mut ihdr = [0u8; 13];
    ihdr[0..4].copy_from_slice(&width.to_be_bytes());
    ihdr[4..8].copy_from_slice(&height.to_be_bytes());
    ihdr[8] = 8; // bit depth
    ihdr[9] = 2; // RGB
    push_chunk(&mut out, b"IHDR", &ihdr);

    let mut raw = buffer();
    for y in 0..height {
        raw.push(cx, 0); // Filter: None
        for x in 0..width {
            raw.push(cx, r.wrapping_add((x * 17).to_le_bytes()[0]));
            raw.push(cx, g.wrapping_add((y * 29).to_le_bytes()[0]));
            raw.push(cx, b.wrapping_add(((x + y) * 11).to_le_bytes()[0]));
        }
    }
    let mut zlib = buffer();
    zlib.extend_from_slice(cx, &[0x78, 0x01, 0x01]);
    let len = must_ok(u16::try_from(raw.len()), "uncompressed block length fits u16");
    let nlen = !len;
    zlib.extend_from_slice(cx, &len.to_le_bytes());
    zlib.extend_from_slice(cx, &nlen.to_le_bytes());
    zlib.extend_from_slice(cx, raw.as_slice());
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    for &byte in raw.iter() {
        s1 = (s1 + u32::from(byte)) % 65521;
        s2 = (s2 + s1) % 65521;
    }
    let adler = (s2 << 16) | s1;
    zlib.extend_from_slice(cx, &adler.to_be_bytes());
    push_chunk(&mut out, b"IDAT", zlib.as_slice());
    push_chunk(&mut out, b"IEND", &[]);
    LinearGuard::dismiss(out)
}

#[test]
fn bfind_gpu_kernels_cosine_bloom_bm25_and_msl_end_to_end() {
    let alloc = test_alloc();

    // 1. Unsupported non-PNG bytes must return None (never fabricate synthetic pixel data!).
    assert!(extract_visual_descriptor(&[0xFF, 0xD8, 0xFF, 0xE0, 0, 16, b'J', b'F', b'I', b'F', 0, 1, 1, 0, 0, 1], alloc).is_none());

    // Real 8-bit RGB PNG perceptual visual descriptor + GPU `cosine_similarity_64` dispatch!
    let descriptor = |r, g, b| {
        BrandedAlloc::scope(alloc, |cx| {
            let png = LinearGuard::new(make_test_png_rgb(8, 8, r, g, b, cx), |v| v.free(cx));
            must_some(extract_visual_descriptor(png.as_slice(), alloc), "PNG descriptor")
        })
    };
    let desc_a = descriptor(220, 40, 20);
    let desc_b = descriptor(10, 40, 230);
    let scores = must_ok(rank_similar_via_gpu(&desc_a, &[desc_a, desc_b], alloc), "gpu cosine dispatch");
    assert_eq!(scores.len(), 2);
    assert!(scores[0] > 0.999, "self-similarity must be ~1.0, got {}", scores[0]);
    assert!(scores[0] > scores[1]);

    // 2. GPU `trigram_bloom_filter` 256-bit compute dispatch!
    let docs: [&[u8]; 2] = [b"instagram story uploader", b"unrelated kernel driver"];
    let clause0: [&[u8]; 2] = [b"instagram", b"story"];
    let clauses: [&[&[u8]]; 1] = [&clause0];
    let masks = must_ok(screen_trigram_bloom_via_gpu(&docs, &clauses, alloc), "gpu bloom dispatch");
    assert_eq!(masks[0] & 1, 1);
    assert_eq!(masks[1] & 1, 0);
    let no_clauses = must_ok(screen_trigram_bloom_via_gpu(&docs, &[], alloc), "empty clauses");
    assert_eq!(no_clauses.as_slice(), &[0, 0]);

    // 3. GPU `bm25_batch_score` compute dispatch!
    let bm25_scores = must_ok(
        score_bm25_batch_via_gpu(5.0, 2.0, 1.2, &[(4.0, 0.0, 1.0, 2.0), (0.0, 1.0, 1.0, 0.0)], alloc),
        "gpu bm25 dispatch",
    );
    assert!(bm25_scores[0] > bm25_scores[1]);

    // 4. MSL 2.4 shader emission & GPU info!
    let msl = must_ok(bfind_gpu::emit_all_msl_in(alloc), "emit MSL");
    assert!(msl.as_str().contains("cosine_similarity_64"));
    assert!(msl.as_str().contains("trigram_bloom_filter"));
    assert!(msl.as_str().contains("bm25_batch_score"));
    let info = must_ok(try_format_gpu_info(alloc), "test output");
    assert!(info.as_str().contains("bfind-gpu compute kernels"));
}

#[test]
fn llm_facets_emitted_in_tab_and_json_formats() {
    let alloc = test_alloc();
    let query = must_ok(Query::parse("story", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);
    for (p, proj) in [
        ("proj_a/story.mjs", "proj_a"),
        ("proj_a/story.rs", "proj_a"),
        ("proj_b/story.rs", "proj_b"),
    ] {
        if let Some(c) = make_file_cand(p, proj, 2, b"story\n", &query, &mut stats, alloc) {
            must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
        }
    }
    let outcome = must_ok(
        rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc),
        "rank search results",
    );
    let meta = RenderMeta {
        query: "story",
        root_display: ".",
        elapsed_ms: 2,
        color: ColorSupport::None,
        spill_path: None,
        highlight_terms: &["story"],
        case_sensitive: false,
        index_freshness: IndexFreshness::ServingCachedBgRefreshing,
        show_explain: false,
    };
    let tab = must_ok(try_render_output(&outcome, &stats, OutputFormat::Tab, meta, alloc), "test output");
    let json = must_ok(try_render_output(&outcome, &stats, OutputFormat::Json, meta, alloc), "test output");

    assert!(tab.as_str().contains("facets"));
    assert!(tab.as_str().contains("top_projects"));
    assert!(tab.as_str().contains("top_exts"));
    assert!(tab.as_str().contains("top_stems"));
    assert!(json.as_str().contains("\"facets\""));
    assert!(json.as_str().contains("\"top_projects\""));
    assert!(json.as_str().contains("\"proj_a\""));
}

#[test]
fn on_demand_per_chunk_merkle_verification_catches_corrupt_touched_chunk() {
    let alloc = test_alloc();
    let root_hash = hash_root_path(b"/Volumes/Projects/merkle-chunk-test");
    let mut builder = IndexBuilder::new(root_hash, default_test_index_cfg(), 1_750_000_000, alloc);
    let mut extractor = TrigramExtractor::new();

    // Create enough postings so `postings_bytes` spans MULTIPLE 1-MiB chunks (> 2.2 MiB)
    // while keeping JIT test runtime tiny: extract 5,000 trigrams ONCE and reuse across 480 files!
    let mut seed_text = std::vec::Vec::with_capacity(24_000);
    let alpha = b"abcdefghijklmnopqrstuvwxyz0123456789";
    'generate: for &a in alpha {
        for &b in alpha {
            for &c in alpha {
                seed_text.extend_from_slice(&[a, b, c, b' ']);
                if seed_text.len() / 4 >= 5_000 {
                    break 'generate;
                }
            }
        }
    }
    let mut shared_tris = GuardedVec::new_in(alloc);
    assert!(matches!(extractor.extract_into(&seed_text, &mut shared_tris), ExtractOutcome::Indexed(_)));
    let num_files = 480usize;
    builder.reserve_hint(1, num_files + 2, num_files * shared_tris.len() + 64);
    builder.add_dir("src", "demo", 1, true, 100);
    for i in 0..num_files {
        let p = std::format!("src/f{i:04}.rs");
        builder.add_file_with_trigrams(
            code_input(&p, "demo", len_u64(seed_text.len()), 100),
            400,
            false,
            true,
            shared_tris.as_slice(),
        );
    }
    // Add two rare unique tokens near opposite ends of the sorted trigram table (`000` vs `zzz`)!
    builder.add_file_with_bytes(
        code_input("src/rare_lo.rs", "demo", 16, 100),
        Some(b"000rare_lo_token"),
        &mut extractor,
    );
    builder.add_file_with_bytes(
        code_input("src/rare_hi.rs", "demo", 16, 100),
        Some(b"zzzrare_hi_token"),
        &mut extractor,
    );

    let (bytes, _) = must_ok(builder.finish_to_bytes(), "serialize index");
    assert!(
        bytes.len() > CHECKSUM_CHUNK_SIZE * 2,
        "test index must exceed 2 MiB to exercise multi-chunk Merkle verification (got {} bytes)",
        bytes.len()
    );

    // 1. Lazy open verifies ONLY metadata chunks (< total chunks)!
    let view = must_ok(IndexView::open_lazy(bytes.as_slice(), Some(root_hash)), "open_lazy");
    assert!(view.chunk_count() >= 3);
    assert!(view.meta_verified_chunks() < view.chunk_count());
    assert!(!view.is_fully_verified());

    // 2. Querying `zzzrare_hi_token` verifies ONLY the touched chunk(s) on demand!
    let q_hi = must_ok(Query::parse("zzzrare_hi_token", false, alloc), "test allocation");
    let plan = must_ok(query_candidates(&view, &q_hi, usize::MAX, &[], alloc), "query_candidates");
    assert_eq!(plan.file_ids.len(), 1);
    assert!(plan.chunks_verified_on_demand >= 1);
    assert!(plan.chunks_verified_on_demand < view.chunk_count());

    // 3. Flip 1 byte in the LAST posting chunk (where `zzz` lives!):
    //    - `open_lazy` STILL succeeds (didn't eagerly hash untouched posting chunks),
    //    - `query_candidates` for `zzzrare_hi_token` MUST FAIL LOUDLY with `ChecksumMismatch`!
    //    - `IndexView::open` (full verify) MUST ALSO FAIL LOUDLY with `ChecksumMismatch`!
    let mut corrupt = bytes.as_slice().to_vec();
    let payload_end = bytes.len() - 36 - view.chunk_count() * 32;
    let corrupt_pos = payload_end - 1; // inside the last posting chunk!
    corrupt[corrupt_pos] ^= 0x01;

    let corrupt_view = must_ok(
        IndexView::open_lazy(&corrupt, Some(root_hash)),
        "open_lazy skips untouched tail posting chunk",
    );
    assert!(corrupt_view.trigram_entry(corrupt_view.trigram_count() - 1).is_none());
    assert_eq!(
        must_err(query_candidates(&corrupt_view, &q_hi, usize::MAX, &[], alloc), "query candidates"),
        IndexError::ChecksumMismatch,
        "flipping a byte in a touched posting chunk must fail with ChecksumMismatch!"
    );
    assert_eq!(
        must_err(IndexView::open(&corrupt, Some(root_hash)), "open index"),
        IndexError::ChecksumMismatch,
        "full verification must catch corruption in any chunk!"
    );
}

#[test]
fn refresh_lock_payload_and_staleness_rules() {
    let raw = format_refresh_lock_payload(42_123, 1_750_000_999);
    assert_eq!(raw.len(), 64);
    let parsed = must_some(parse_refresh_lock_payload(&raw), "valid lock payload");
    assert_eq!(parsed, RefreshLockPayload { pid: 42_123, created_at_secs: 1_750_000_999 });

    // Live PID within TTL -> NOT stale.
    assert!(!is_refresh_lock_stale(
        Some(parsed),
        true,
        1_750_001_050,
        51,
        REFRESH_LOCK_MAX_AGE_SECS,
    ));
    // Dead PID -> IMMEDIATELY stale (even 0s old!).
    assert!(is_refresh_lock_stale(
        Some(parsed),
        false,
        1_750_000_999,
        0,
        REFRESH_LOCK_MAX_AGE_SECS,
    ));
    // Live PID beyond max age -> stale (guards against PID reuse / hung refresh).
    assert!(is_refresh_lock_stale(
        Some(parsed),
        true,
        1_750_000_999 + REFRESH_LOCK_MAX_AGE_SECS + 1,
        REFRESH_LOCK_MAX_AGE_SECS + 1,
        REFRESH_LOCK_MAX_AGE_SECS,
    ));
    // Empty/corrupt payload inside creation grace window -> NOT stale yet (avoid sibling race).
    assert!(!is_refresh_lock_stale(None, false, 100, 1, REFRESH_LOCK_MAX_AGE_SECS));
    // Empty/corrupt payload past creation grace window -> stale!
    assert!(is_refresh_lock_stale(
        None,
        false,
        100,
        REFRESH_LOCK_EMPTY_GRACE_SECS,
        REFRESH_LOCK_MAX_AGE_SECS,
    ));
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
#[test]
fn refresh_lock_atomic_excl_and_stale_pid_reaping() {
    use blaze_sys::posix::io::{CWD, OpenFlags, close, openat, pwrite};
    use blaze_sys::posix::signal::kill;
    use blaze_sys::{Errno, Path as SysPath};
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt as _;

    let my_pid = std::process::id();
    let dir = std::env::temp_dir().join(std::format!("bfind-lock-test-{my_pid}"));
    must_ok(std::fs::create_dir(&dir), "create exclusive temp dir");
    let lock_path = dir.join("test.bidx.refresh.lock");
    let cpath = must_ok(CString::new(lock_path.as_os_str().as_bytes()), "cstring");
    let sys_path = SysPath::new(cpath.as_c_str());
    let flags = OpenFlags::WRITE | OpenFlags::CREATE | OpenFlags::EXCLUSIVE | OpenFlags::CLOSE_ON_EXEC;

    // 1. Atomic O_CREAT | O_EXCL acquires lock and stores live PID.
    let fd1 = must_ok(openat(CWD, sys_path, flags, 0o600), "first exclusive open succeeds");
    let payload1 = format_refresh_lock_payload(my_pid, 1_750_000_000);
    must_ok(pwrite(fd1.fd(), &payload1, 0), "write lock payload");
    must_ok(close(fd1), "close lock file");

    // 2. Second concurrent open MUST fail with EEXIST, and live PID prevents reaping!
    let err = must_err(openat(CWD, sys_path, flags, 0o600), "openat");
    assert_eq!(err, Errno::Exist);
    let read_back = must_ok(std::fs::read(&lock_path), "read lock");
    let parsed = must_some(parse_refresh_lock_payload(&read_back), "parse lock");
    assert_eq!(parsed.pid, my_pid);
    let probe = |pid: u32| kill(must_ok(i32::try_from(pid), "PID fits i32"), 0);
    let alive = matches!(probe(parsed.pid), Ok(()) | Err(Errno::Perm));
    assert!(alive, "current test PID must report alive via kill(pid, 0)");
    assert!(!is_refresh_lock_stale(Some(parsed), alive, 1_750_000_010, 10, REFRESH_LOCK_MAX_AGE_SECS));

    // 3. Overwrite lockfile with a dead PID (probe downward from 999_999 to guarantee ESRCH).
    let dead_pid = must_some(
        (900_000u32..=999_999u32)
            .rev()
            .find(|&p| probe(p) == Err(Errno::Srch)),
        "find unused PID",
    );
    must_ok(
        std::fs::write(&lock_path, format_refresh_lock_payload(dead_pid, 1_750_000_000)),
        "write stale lock",
    );

    let err2 = must_err(openat(CWD, sys_path, flags, 0o600), "openat");
    assert_eq!(err2, Errno::Exist);
    let stale_bytes = must_ok(std::fs::read(&lock_path), "read stale lock");
    let stale_parsed = must_some(parse_refresh_lock_payload(&stale_bytes), "parse stale lock");
    let stale_alive = matches!(probe(stale_parsed.pid), Ok(()) | Err(Errno::Perm));
    assert!(!stale_alive);
    assert!(is_refresh_lock_stale(
        Some(stale_parsed),
        stale_alive,
        1_750_000_001,
        1,
        REFRESH_LOCK_MAX_AGE_SECS,
    ));

    // Reap stale lockfile and re-acquire atomically!
    must_ok(std::fs::remove_file(&lock_path), "reap stale lock");
    let fd2 = must_ok(openat(CWD, sys_path, flags, 0o600), "re-acquire after reaping stale lock");
    let payload2 = format_refresh_lock_payload(my_pid, 1_750_000_002);
    must_ok(pwrite(fd2.fd(), &payload2, 0), "write refreshed lock");
    must_ok(close(fd2), "close lock file");
    assert_eq!(
        must_some(
            parse_refresh_lock_payload(&must_ok(std::fs::read(&lock_path), "read lock")),
            "parse refresh lock payload",
        ).pid,
        my_pid
    );

    must_ok(std::fs::remove_file(&lock_path), "remove test lock");
    must_ok(std::fs::remove_dir(&dir), "remove empty test dir");
}

#[test]
fn multi_term_candidate_cap_prioritizes_full_quorum() {
    let alloc = test_alloc();
    let root_hash = hash_root_path(b"/Volumes/Projects/quorum-cap-test");
    let mut builder = IndexBuilder::new(root_hash, default_test_index_cfg(), 1_750_000_000, alloc);
    let mut extractor = TrigramExtractor::new();
    builder.add_dir("src", "demo", 1, true, 100);

    // 20 files match ALL 3 query terms (`post`, `instagram`, `story`).
    for i in 0..20 {
        let p = std::format!("src/quorum_{i:02}.rs");
        builder.add_file_with_bytes(
            code_input(&p, "demo", 40, 100),
            Some(b"post instagram story full match\n"),
            &mut extractor,
        );
    }
    // 400 noisy files match ONLY single term `post`.
    for i in 0..400 {
        let p = std::format!("src/noise_post_{i:03}.rs");
        builder.add_file_with_bytes(
            code_input(&p, "demo", 24, 100),
            Some(b"http post handler body\n"),
            &mut extractor,
        );
    }

    let (bytes, _) = must_ok(builder.finish_to_bytes(), "serialize index");
    let view = must_ok(IndexView::open(bytes.as_slice(), Some(root_hash)), "open index");
    let query = must_ok(Query::parse("post instagram story", false, alloc), "test allocation");
    let plan = must_ok(query_candidates(&view, &query, 450, &[], alloc), "query candidates");

    // Smart multi-term cap keeps ALL 20 full-quorum hits + small margin, NOT all 420 files!
    assert!(
        plan.file_ids.len() >= 20 && plan.file_ids.len() < 100,
        "expected tight smart cap around quorum hits, got {}",
        plan.file_ids.len()
    );
    let quorum_found = plan
        .file_ids
        .iter()
        .filter(|&&fid| {
            view.file(fid)
                .is_some_and(|rec| rec.rel_path.starts_with("src/quorum_"))
        })
        .count();
    assert_eq!(quorum_found, 20, "all 20 full-quorum files must be preserved");
}

#[test]
fn pretty_color_highlights_paths_snippets_stems_and_merges_overlaps() {
    let alloc = test_alloc();

    // 1. Overlapping + case-insensitive terms merge cleanly into ONE non-nested span!
    let merged = must_ok(
        collect_highlight_spans(
            "Instagram story — 孫 志邈 🚀",
            &["insta", "instagram", "gram", "story"],
            false,
            alloc,
        ),
        "test allocation",
    );
    assert_eq!(merged.as_slice(), [(0, 9), (10, 15)]);

    let overlapping = must_ok(collect_highlight_spans("🚀ééé!", &["éé"], true, alloc), "test allocation");
    assert_eq!(overlapping.as_slice(), [(4, 10)]);

    // 2. Non-ASCII UTF-8 text highlights cleanly without panics!
    let utf8_spans = must_ok(
        collect_highlight_spans("孫志邈 Instagram ストーリー story", &["instagram", "story"], false, alloc),
        "test allocation",
    );
    assert_eq!(utf8_spans.len(), 2);
    assert_eq!(&"孫志邈 Instagram ストーリー story"[utf8_spans[0].0..utf8_spans[0].1], "Instagram");
    assert_eq!(&"孫志邈 Instagram ストーリー story"[utf8_spans[1].0..utf8_spans[1].1], "story");

    // 3. Render Pretty with `ColorSupport::TrueColor`: DIRS paths, RESULTS paths, stem prefix
    //    (`insta` for `instagram`), and snippet lines wrap peak-heat matches in bold crimson (`ANSI_MATCH_RED`)!
    let query = must_ok(Query::parse("post instagram story", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);
    if let Some(d) = make_dir_cand("andrewgazelka/insta-story", "andrewgazelka/insta-story", 2, true, &query, &mut stats, alloc) {
        must_ok(cands.try_push(d).map_err(|e| e.why), "test allocation");
    }
    if let Some(f) = make_file_cand(
        "andrewgazelka/insta-story/story.mjs",
        "andrewgazelka/insta-story",
        3,
        b"// Post an Instagram story from the Mac\n",
        &query,
        &mut stats,
        alloc,
    ) {
        must_ok(cands.try_push(f).map_err(|e| e.why), "test allocation");
    }
    let outcome = must_ok(
        rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc),
        "rank search results",
    );
    let meta = RenderMeta {
        query: "post instagram story",
        root_display: "/Volumes/Projects",
        elapsed_ms: 12,
        color: ColorSupport::TrueColor,
        spill_path: None,
        highlight_terms: &["post", "instagram", "story"],
        case_sensitive: false,
        index_freshness: IndexFreshness::ServingCachedBgRefreshing,
        show_explain: false,
    };
    let colored = must_ok(
        try_render_output(&outcome, &stats, OutputFormat::Pretty, meta, alloc),
        "test output",
    );
    let s = colored.as_str();

    // Top hit burns at peak crimson (`ANSI_MATCH_RED`) for stem `insta`, `story`, `Post`, and `Instagram`!
    let red_insta = std::format!("{ANSI_MATCH_RED}insta{ANSI_RESET}");
    let red_story = std::format!("{ANSI_MATCH_RED}story{ANSI_RESET}");
    let red_post = std::format!("{ANSI_MATCH_RED}Post{ANSI_RESET}");
    let red_ig = std::format!("{ANSI_MATCH_RED}Instagram{ANSI_RESET}");
    assert!(s.contains(&red_insta), "expected bold-crimson `insta` stem highlight in:\n{s}");
    assert!(s.contains(&red_story), "expected bold-crimson `story` highlight in:\n{s}");
    assert!(s.contains(&red_post), "expected bold-crimson `Post` highlight in snippet:\n{s}");
    assert!(s.contains(&red_ig), "expected bold-crimson `Instagram` highlight in snippet:\n{s}");
    // Heat-graded peak green line number `1:` + left heat rail present!
    assert!(s.contains("\x1b[38;2;168;206;108m   1:\x1b[0m"), "expected peak heat-graded line number in:\n{s}");
    assert!(s.contains("┃"), "expected heavy heat rail on hot top hit in:\n{s}");
    // Background refresh hint present in footer!
    assert!(s.contains("refreshing index in background"), "expected bg refresh note in:\n{s}");
}

#[test]
fn pretty_logarithmic_heat_grading_truecolor_ansi16_and_fading() {
    let alloc = test_alloc();

    // 1. Scale-invariant octave-ratio heat curve: identical relative ratios produce identical heat
    //    whether scores are in [1..50] or [160..3800], cleanly separating dominant #1 from 5x/10x/23x tails.
    let h_top = score_to_heat(3808.1, 3808.1, false);
    let h_half = score_to_heat(1904.0, 3808.1, false);
    let h_fifth = score_to_heat(809.9, 3808.1, false);
    let h_tenth = score_to_heat(383.7, 3808.1, false);
    let h_tail = score_to_heat(167.6, 3808.1, false);
    let h_prefix = score_to_heat(3808.1, 3808.1, true);
    assert!((h_top - 1.0).abs() < 1e-4, "top hit should reach heat 1.0, got {h_top}");
    assert!(h_top > h_half && h_half > h_fifth && h_fifth > h_tenth && h_tenth > h_tail && h_tail > 0.0);
    assert!(h_half > 0.68, "half-score sibling (1 octave below) should stay hot, got {h_half}");
    assert!(h_fifth < 0.48 && h_fifth > 0.30, "5x-weaker hit (809 vs 3808) should be secondary, got {h_fifth}");
    assert!(h_tenth < 0.25, "10x-weaker hit (383 vs 3808) should visibly fade, got {h_tenth}");
    assert!(h_tail < 0.06, "23x-weaker tail (167 vs 3808) should fade deeply, got {h_tail}");
    assert!(h_prefix < h_top, "prefix-only match should be dampened below exact top hit");

    // Strict scale-invariance check: scaling all scores by 100x must not compress heat.
    let h_small = score_to_heat(8.099, 38.081, false);
    assert!((h_fifth - h_small).abs() < 1e-3, "heat must be scale-invariant: {h_fifth} vs {h_small}");

    // Peak highlight is vivid bold red; tail highlight is non-bold deeply muted dusty rose.
    let (rgb_top, bold_top) = match_highlight_rgb(h_top);
    let (rgb_tail, bold_tail) = match_highlight_rgb(h_tail);
    assert!(bold_top, "top match highlight must be bold");
    assert!(!bold_tail, "weak tail match highlight must not be bold");
    assert!(rgb_top.r > rgb_tail.r + 120, "top red channel ({}) must vastly exceed tail ({})", rgb_top.r, rgb_tail.r);
    assert!(
        (rgb_top.r - rgb_top.g) > (rgb_tail.r - rgb_tail.g) + 140,
        "top red saturation must vastly exceed faded tail"
    );

    // 2. Real ranked outcome spanning high-score exact phrase+name hit vs low-score single content tail hit.
    let query = must_ok(Query::parse("alpha beta", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);
    if let Some(hot) = make_file_cand(
        "core/alpha_beta.rs",
        "core",
        2,
        b"pub fn alpha_beta() { let alpha = beta; alpha_beta(); }\n",
        &query,
        &mut stats,
        alloc,
    ) {
        must_ok(cands.try_push(hot).map_err(|e| e.why), "test allocation");
    }
    if let Some(cold) = make_file_cand(
        "archive/deep/legacy/notes/misc_99.txt",
        "archive",
        5,
        b"unrelated legacy line mentioning only alpha once in passing\n",
        &query,
        &mut stats,
        alloc,
    ) {
        must_ok(cands.try_push(cold).map_err(|e| e.why), "test allocation");
    }
    let outcome = must_ok(
        rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc),
        "rank search results",
    );
    assert_eq!(outcome.top_results.len(), 2);
    let hot_score = outcome.top_results[0].score;
    let cold_score = outcome.top_results[1].score;
    assert!(hot_score > cold_score * 3.0, "expected large score gap: {hot_score} vs {cold_score}");

    // 3. TrueColor output: hot hit gets blazing bold crimson (`ANSI_MATCH_RED`) + heavy rail `┃`,
    //    cold hit gets visibly lower non-bold red RGB and faded rail/snippet/basename.
    let meta_tc = RenderMeta {
        query: "alpha beta",
        root_display: "/demo",
        elapsed_ms: 5,
        color: ColorSupport::TrueColor,
        spill_path: None,
        highlight_terms: &["alpha", "beta"],
        case_sensitive: false,
        index_freshness: IndexFreshness::Fresh,
        show_explain: false,
    };
    let tc = must_ok(
        try_render_output(&outcome, &stats, OutputFormat::Pretty, meta_tc, alloc),
        "test output",
    );
    let tc_str = tc.as_str();
    let results_lines: std::vec::Vec<&str> = tc_str.lines().collect();
    let hot_line = must_some(
        results_lines.iter().find(|l| l.contains("alpha") && l.contains(".rs")),
        "hot row",
    );
    let cold_line = must_some(results_lines.iter().find(|l| l.contains("misc_99.txt")), "cold row");
    assert!(hot_line.contains(ANSI_MATCH_RED), "hot row should use peak bold crimson:\n{hot_line}");
    assert!(hot_line.contains("┃"), "hot row should use heavy rail:\n{hot_line}");
    assert!(!cold_line.contains(ANSI_MATCH_RED), "cold tail row must NOT use peak bold crimson:\n{cold_line}");
    assert!(!cold_line.contains("┃"), "cold tail row must NOT use heavy rail:\n{cold_line}");

    // 4. Ansi16 fallback: zero 24-bit `38;2;` sequences, bold bright red on hot row, dim `\x1b[2m` on cold row.
    let meta_16 = RenderMeta { color: ColorSupport::Ansi16, ..meta_tc };
    let a16 = must_ok(
        try_render_output(&outcome, &stats, OutputFormat::Pretty, meta_16, alloc),
        "test output",
    );
    let a16_str = a16.as_str();
    assert!(!a16_str.contains("38;2;"), "Ansi16 must never emit 24-bit TrueColor escapes:\n{a16_str}");
    assert!(a16_str.contains("\x1b[1;91m"), "Ansi16 hot hit must use bold bright red:\n{a16_str}");
    assert!(a16_str.contains("\x1b[2m"), "Ansi16 cold tail hit must emit dim fade:\n{a16_str}");
}

#[test]
fn color_support_detects_truecolor_ansi16_and_none() {
    assert_eq!(ColorSupport::detect(false, false, Some("truecolor"), Some("ghostty"), Some("xterm-256color"), true), ColorSupport::None);
    assert_eq!(ColorSupport::detect(true, true, Some("truecolor"), Some("ghostty"), Some("xterm-256color"), true), ColorSupport::None);
    assert_eq!(ColorSupport::detect(true, false, None, None, Some("dumb"), false), ColorSupport::None);
    assert_eq!(ColorSupport::detect(true, false, Some("truecolor"), None, Some("xterm-256color"), false), ColorSupport::TrueColor);
    assert_eq!(ColorSupport::detect(true, false, Some("24bit"), None, Some("xterm-256color"), false), ColorSupport::TrueColor);
    assert_eq!(ColorSupport::detect(true, false, None, Some("ghostty"), Some("xterm-256color"), false), ColorSupport::TrueColor);
    assert_eq!(ColorSupport::detect(true, false, None, Some("iTerm.app"), Some("xterm-256color"), false), ColorSupport::TrueColor);
    assert_eq!(ColorSupport::detect(true, false, None, None, Some("tmux-direct"), false), ColorSupport::TrueColor);
    assert_eq!(ColorSupport::detect(true, false, None, Some("Apple_Terminal"), Some("xterm-256color"), false), ColorSupport::Ansi16);
    assert_eq!(ColorSupport::detect(true, false, None, None, Some("xterm-256color"), false), ColorSupport::Ansi16);
}

#[test]
fn color_strictly_off_when_disabled_or_structured_and_freshness_emitted() {
    let alloc = test_alloc();
    let query = must_ok(Query::parse("post instagram story", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);
    if let Some(f) = make_file_cand(
        "andrewgazelka/insta-story/story.mjs",
        "andrewgazelka/insta-story",
        3,
        b"// Post an Instagram story\n",
        &query,
        &mut stats,
        alloc,
    ) {
        must_ok(cands.try_push(f).map_err(|e| e.why), "test allocation");
    }
    let outcome = must_ok(
        rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc),
        "rank search results",
    );

    // 1. Pretty with `ColorSupport::None` -> strictly ZERO `\x1b` bytes!
    let meta_plain = RenderMeta {
        query: "post instagram story",
        root_display: "/Volumes/Projects",
        elapsed_ms: 8,
        color: ColorSupport::None,
        spill_path: None,
        highlight_terms: &["post", "instagram", "story"],
        case_sensitive: false,
        index_freshness: IndexFreshness::Fresh,
        show_explain: false,
    };
    let plain = must_ok(
        try_render_output(&outcome, &stats, OutputFormat::Pretty, meta_plain, alloc),
        "test output",
    );
    assert!(!plain.as_str().contains('\x1b'), "plain pretty output must contain 0 ESC bytes");

    // 2. Even if `ColorSupport::TrueColor`, Tab / Json / Paths / Spill MUST emit ZERO `\x1b` bytes!
    let meta_colored = RenderMeta {
        color: ColorSupport::TrueColor,
        index_freshness: IndexFreshness::ServingCachedBgRefreshing,
        ..meta_plain
    };
    let tab = must_ok(
        try_render_output(&outcome, &stats, OutputFormat::Tab, meta_colored, alloc),
        "test output",
    );
    let json = must_ok(
        try_render_output(&outcome, &stats, OutputFormat::Json, meta_colored, alloc),
        "test output",
    );
    let paths = must_ok(
        try_render_output(&outcome, &stats, OutputFormat::Paths, meta_colored, alloc),
        "test output",
    );
    let spill = must_ok(try_render_spill_file(&outcome, &stats, meta_colored, alloc), "test output");

    assert!(!tab.as_str().contains('\x1b'), "tab output must contain 0 ESC bytes");
    assert!(!json.as_str().contains('\x1b'), "json output must contain 0 ESC bytes");
    assert!(!paths.as_str().contains('\x1b'), "paths output must contain 0 ESC bytes");
    assert!(!spill.as_str().contains('\x1b'), "spill output must contain 0 ESC bytes");

    // 3. `index_freshness` metadata emitted in Tab and Json!
    assert!(tab.as_str().contains("index_freshness"));
    assert!(tab.as_str().contains("serving-cached-bg-refreshing"));
    assert!(json.as_str().contains("\"index_freshness\": \"serving-cached-bg-refreshing\""));
}

#[test]
fn control_characters_in_paths_cannot_create_output_records() {
    let alloc = test_alloc();
    let query = must_ok(Query::parse("story", false, alloc), "parse query");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);
    let file = must_some(
        make_file_cand("界\n\x1bstory.rs", "demo", 1, b"story", &query, &mut stats, alloc),
        "matching file",
    );
    must_ok(cands.try_push(file).map_err(|e| e.why), "test allocation");
    let outcome = must_ok(rank_and_diversify(cands, &stats, &query, RankConfig::default(), alloc), "rank");
    let meta = RenderMeta {
        query: "story",
        root_display: ".",
        elapsed_ms: 0,
        color: ColorSupport::None,
        spill_path: None,
        highlight_terms: &["story"],
        case_sensitive: false,
        index_freshness: IndexFreshness::Fresh,
        show_explain: false,
    };
    assert!(matches!(
        try_render_output(&outcome, &stats, OutputFormat::Paths, meta, alloc),
        Err(crate::format::RenderError::ControlInPath)
    ));
    let pretty = must_ok(try_render_output(&outcome, &stats, OutputFormat::Pretty, meta, alloc), "pretty");
    assert!(pretty.as_str().contains("界\\n"));
    assert!(!pretty.as_str().contains('\x1b'));
}

#[test]
fn cross_script_folding_diacritics_kana_and_cjk_bigrams() {
    let alloc = test_alloc();

    // 1. Diacritic folding BOTH directions: `café` matches `cafe` AND `cafe` matches `café`!
    let q_accent = must_ok(Query::parse("café", false, alloc), "test allocation");
    assert_eq!(q_accent.terms[0].lower.as_str(), "cafe");
    let scan1 = must_some(
        must_ok(
            scan_content(b"Best cafe espresso in town\n", &q_accent, 1, alloc),
            "test allocation",
        ),
        "query `café` must match ASCII `cafe`",
    );
    assert_eq!(scan1.term_hits[0].exact_word, 1);

    let q_plain = must_ok(Query::parse("cafe", false, alloc), "test allocation");
    let scan2 = must_some(
        must_ok(
            scan_content("Best café espresso in town\n".as_bytes(), &q_plain, 1, alloc),
            "test allocation",
        ),
        "query `cafe` must match accented `café`",
    );
    assert_eq!(scan2.term_hits[0].exact_word, 1);

    let pm_accent = score_path_against_query("notes/café_menu.md", &q_plain, false);
    assert!(pm_accent.any_hit(), "path `notes/café_menu.md` must match query `cafe`");

    // 2. Katakana <-> Hiragana folding: `インスタ` matches `いんすた`!
    let q_kata = must_ok(Query::parse("インスタ", false, alloc), "test allocation");
    let scan_kana = must_some(
        must_ok(
            scan_content("いんすた ストーリー 投稿ガイド\n".as_bytes(), &q_kata, 1, alloc),
            "test allocation",
        ),
        "Katakana `インスタ` must match Hiragana `いんすた`",
    );
    assert!(scan_kana.term_hits[0].exact_word >= 1);
    assert_eq!(scan_kana.script, blaze_search::normalize::ScriptKind::Kana);

    // 3. Traditional -> Simplified Hanzi + CJK bigram matching inside contiguous Han run!
    let q_han = must_ok(Query::parse("數據", false, alloc), "test allocation");
    assert_eq!(q_han.terms[0].lower.as_str(), "数据");
    let scan_han = must_some(
        must_ok(scan_content("快速数据检索系统\n".as_bytes(), &q_han, 1, alloc), "test allocation"),
        "Traditional `數據` must match Simplified bigram `数据` in contiguous Han text",
    );
    assert!(scan_han.term_hits[0].exact_word >= 1);
    assert_eq!(scan_han.script, blaze_search::normalize::ScriptKind::Han);

    // 4. `TrigramExtractor` indexes folded ASCII trigrams for accented Latin words (`café` -> `caf`, `afe`)!
    let mut ext = TrigramExtractor::new();
    let mut tris = GuardedVec::new_in(alloc);
    let out = ext.extract_into("café".as_bytes(), &mut tris);
    assert!(matches!(out, ExtractOutcome::Indexed(n) if n >= 2));
}

#[test]
fn signal_id_from_filesystem_root_matches_canonical_path() {
    assert_eq!(doc_id_for_rel_path("/", "tmp/file"), doc_id_for_path("/tmp/file"));
}

#[test]
fn persistent_bsg1_navboost_voting_lifts_oov_codename_and_rejects_corruption() {
    let alloc = test_alloc();
    let now_ms = 1_760_000_000_000u64;

    // Persist a `BSG1` signal ledger recording `bfind vote +1 "xyzzynova" projects/secret_launch.md`
    // AND an edit frecency event, then round-trip through BLAKE3-verified `encode_bsg1`/`decode_bsg1`!
    let mut ledger = SignalLedger::new_in(alloc);
    let oov_doc_id = doc_id_for_rel_path("/tmp/ws", "projects/secret_launch.md");
    ledger.record_vote(now_ms, ActorKind::Human, "xyzzynova", oov_doc_id, true);
    ledger.record_event(SignalEvent {
        ts_ms: now_ms,
        actor: ActorKind::Llm,
        kind: EventKind::Cite,
        doc_id: oov_doc_id,
        query_sig: Some(query_signature("xyzzynova")),
    });

    let mut encoded = ledger.encode_bsg1();
    let restored = must_ok(
        SignalLedger::decode_bsg1(encoded.as_slice(), alloc),
        "valid BSG1 bytes must decode cleanly across restarts",
    );
    assert_eq!(restored.len(), 2);

    // Corruption control: flipping 1 byte MUST fail loudly with ChecksumMismatch!
    encoded.as_mut_slice()[16] ^= 0xff;
    assert_eq!(
        SignalLedger::decode_bsg1(encoded.as_slice(), alloc).err(),
        Some(LedgerError::ChecksumMismatch)
    );

    // Now search for `"xyzzynova"`: `other/xyzzynova_mention.txt` matches lexically, while
    // `projects/secret_launch.md` is a ZERO-lexical-overlap OOV codename doc lifted by Navboost!
    let query = must_ok(Query::parse("xyzzynova", false, alloc), "test allocation");
    let q_sigs = [query_signature("xyzzynova")];
    let nav_docs = must_ok(
        collect_positive_navboost_docs(&restored, &q_sigs, now_ms, alloc),
        "test allocation",
    );
    assert_eq!(nav_docs.as_slice(), &[oov_doc_id]);

    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);
    if let Some(c) = make_file_cand(
        "other/xyzzynova_mention.txt",
        "other",
        2,
        b"Mentioned xyzzynova once in passing.\n",
        &query,
        &mut stats,
        alloc,
    ) {
        must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
    }
    // OOV codename doc has empty `path_match` and `content: None` (zero lexical hits!).
    stats.total_files_scanned += 1;
    must_ok(
        cands.try_push(Candidate {
            kind: EntryKind::File,
            rel_path: s("projects/secret_launch.md", alloc),
            project_bucket: s("projects", alloc),
            depth: 2,
            is_project_root: false,
            mtime_secs: 1_750_000_000,
            file_size: 128,
            file_class: FileClass::Doc,
            path_match: PathMatchSummary::empty(),
            content: None,
            extra_score: 0.0,
            extra_boost: 1.0,
            meta_snippets: GuardedVec::new_in(alloc),
        }).map_err(|e| e.why),
        "test allocation",
    );

    let signals = RankSignals {
        ledger: Some(&restored),
        query_sigs: &q_sigs,
        root_prefix: "/tmp/ws",
        now_ms,
        cochange_groups: &[],
    };
    let outcome =
        must_ok(
            rank_and_diversify_with_signals(cands, &stats, &query, &signals, RankConfig::default(), alloc),
            "rank search results",
        );
    assert_eq!(outcome.top_results.len(), 2);
    assert_eq!(
        outcome.top_results[0].rel_path.as_str(),
        "projects/secret_launch.md",
        "BSG1 Navboost +1 vote must lift OOV codename doc to #1!"
    );
    assert!(outcome.top_results[0].breakdown.navboost_vote > 40.0);
    assert!(outcome.top_results[0].breakdown.frecency > 0.0);
}

#[test]
fn multi_branch_cross_language_rrf_tab_and_top_scripts_facet() {
    let alloc = test_alloc();
    let tab_query = r#"{branches: [{terms: "instagram story", lang: "en", weight: 1.0}, {terms: "インスタ ストーリー", lang: "ja", weight: 0.9}]}"#;
    let cq = must_ok(
        CompiledQuery::from_tab(tab_query, false, &[], alloc),
        "multi-branch --query-tab must parse cleanly",
    );
    assert_eq!(cq.branches.len(), 2);
    assert!((cq.rrf_k - 60.0).abs() < 1e-4);

    let explain = must_ok(cq.try_format_explain(alloc), "test output");
    assert!(explain.as_str().contains("multi-branch-rrf"));
    assert!(explain.as_str().contains("Branch #1"));
    assert!(explain.as_str().contains("Branch #2"));

    // Evaluate both branches against a bilingual corpus (English doc, Japanese doc, and bilingual doc!).
    let corpus: [(&str, &str, &[u8]); 3] = [
        ("en/insta_guide.md", "en", b"How to post an Instagram story from CLI.\n"),
        ("ja/insta_memo.md", "ja", "いんすた ストーリー の投稿手順メモ\n".as_bytes()),
        (
            "bilingual/story_handbook.md",
            "bilingual",
            "Instagram story automation / インスタ ストーリー 自動投稿\n".as_bytes(),
        ),
    ];

    let mut branch_outcomes = std::vec::Vec::new();
    let mut total_stats = CorpusStats::default();
    for branch in cq.branches.iter() {
        let mut st = CorpusStats::default();
        let mut cands = GuardedVec::new_in(alloc);
        for &(path, proj, body) in &corpus {
            if let Some(c) =
                make_file_cand(path, proj, 2, body, &branch.compiled.legacy, &mut st, alloc)
            {
                must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
            }
        }
        total_stats.total_files_scanned = total_stats.total_files_scanned.max(st.total_files_scanned);
        total_stats.total_files_read += st.total_files_read;
        let out = must_ok(
            rank_and_diversify(cands, &st, &branch.compiled.legacy, RankConfig::default(), alloc),
            "rank search results",
        );
        branch_outcomes.push((branch.weight, out));
    }

    let fused = must_ok(
        fuse_branches_rrf(
            branch_outcomes.as_slice(),
            cq.rrf_k,
            &RankSignals::default(),
            RankConfig::default(),
            alloc,
        ),
        "rank search results",
    );

    assert_eq!(fused.top_results.len(), 3, "all 3 docs (bilingual, EN, JA) must be retrieved");
    assert_eq!(
        fused.top_results[0].rel_path.as_str(),
        "bilingual/story_handbook.md",
        "doc matched by BOTH English and Japanese branches must rank #1 via RRF!"
    );
    assert!(fused.top_results[0].breakdown.rrf > fused.top_results[1].breakdown.rrf);

    let meta = RenderMeta {
        query: cq.display_query.as_str(),
        root_display: "/demo",
        elapsed_ms: 4,
        color: ColorSupport::None,
        spill_path: None,
        highlight_terms: &["instagram", "story"],
        case_sensitive: false,
        index_freshness: IndexFreshness::Unindexed,
        show_explain: true,
    };
    let tab_out = must_ok(
        try_render_output(&fused, &total_stats, OutputFormat::Tab, meta, alloc),
        "test output",
    );
    let json_out = must_ok(
        try_render_output(&fused, &total_stats, OutputFormat::Json, meta, alloc),
        "test output",
    );
    let pretty_out = must_ok(
        try_render_output(&fused, &total_stats, OutputFormat::Pretty, meta, alloc),
        "test output",
    );

    // Verify `top_scripts` facet + transparent 5-signal breakdown fields across Tab, JSON, and Pretty!
    assert!(tab_out.as_str().contains("top_scripts"));
    assert!(tab_out.as_str().contains("kana"));
    assert!(tab_out.as_str().contains("latin"));
    assert!(json_out.as_str().contains("\"top_scripts\""));
    assert!(json_out.as_str().contains("\"navboost_vote\""));
    assert!(json_out.as_str().contains("\"authority\""));
    assert!(json_out.as_str().contains("\"rrf\""));
    assert!(pretty_out.as_str().contains("signals: total="));
    assert!(pretty_out.as_str().contains("navboost_vote="));
    assert!(pretty_out.as_str().contains("rrf="));
}

#[test]
fn graph_authority_cochange_and_cli_vote_touch_signal_parsing() {
    let alloc = test_alloc();

    // 1. `EntityGraph` co-change authority lifts a central hub doc over an unlinked twin!
    let query = must_ok(Query::parse("scheduler", false, alloc), "test allocation");
    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);
    for (p, body) in [
        ("core/scheduler.rs", b"fn scheduler() {}\n".as_slice()),
        ("core/queue.rs", b"fn scheduler_queue() {}\n".as_slice()),
        ("core/worker.rs", b"fn scheduler_worker() {}\n".as_slice()),
        ("misc/scheduler.rs", b"fn scheduler() {}\n".as_slice()),
    ] {
        let project = must_some(p.split('/').next(), "project");
        if let Some(c) = make_file_cand(p, project, 2, body, &query, &mut stats, alloc) {
            must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
        }
    }
    let g1 = [
        doc_id_for_rel_path("", "core/scheduler.rs"),
        doc_id_for_rel_path("", "core/queue.rs"),
        doc_id_for_rel_path("", "core/worker.rs"),
    ];
    let groups: [&[blaze_search::model::DocId]; 1] = [&g1];
    let signals = RankSignals {
        ledger: None,
        query_sigs: &[],
        root_prefix: "",
        now_ms: 0,
        cochange_groups: &groups,
    };
    let outcome =
        must_ok(
            rank_and_diversify_with_signals(cands, &stats, &query, &signals, RankConfig::default(), alloc),
            "rank search results",
        );
    let core_hit = must_some(
        outcome.all_ranked.iter().find(|h| h.rel_path.as_str() == "core/scheduler.rs"),
        "scheduler hit",
    );
    let misc_hit = must_some(
        outcome.all_ranked.iter().find(|h| h.rel_path.as_str() == "misc/scheduler.rs"),
        "scheduler hit",
    );
    assert!(
        core_hit.breakdown.authority > misc_hit.breakdown.authority,
        "co-changed hub `core/scheduler.rs` ({:.3}) must exceed isolated `misc/scheduler.rs` ({:.3})",
        core_hit.breakdown.authority,
        misc_hit.breakdown.authority
    );

    // 2. CLI subcommands `vote`, `touch`, `signal` + normal search preservation!
    match must_ok(
        parse_args(&["vote", "+1", "xyzzynova", "doc.md", "--actor", "llm", "-f", "tab"], alloc),
        "parse args",
    ) {
        CliOutcome::Vote(v) => {
            assert!(v.up);
            assert_eq!(v.query.as_str(), "xyzzynova");
            assert_eq!(v.path.as_str(), "doc.md");
            assert_eq!(v.actor, ActorKind::Llm);
            assert_eq!(v.format, OutputFormat::Tab);
        }
        other @ (CliOutcome::Run(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Vote, got {other:?}")
        }
    }
    match must_ok(parse_args(&["vote", "-1", "old query", "bad.md"], alloc), "parse args") {
        CliOutcome::Vote(v) => {
            assert!(!v.up);
            assert_eq!(v.actor, ActorKind::Human);
        }
        other @ (CliOutcome::Run(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Vote, got {other:?}")
        }
    }
    match must_ok(parse_args(&["touch", "src/main.rs", "--dwell-ms", "12000"], alloc), "parse args") {
        CliOutcome::Signal(sig) => {
            assert_eq!(sig.kind, EventKind::DwellMs(12_000));
            assert_eq!(sig.path.as_str(), "src/main.rs");
        }
        other @ (CliOutcome::Run(_) | CliOutcome::Vote(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Signal, got {other:?}")
        }
    }
    match must_ok(
        parse_args(&["signal", "cite", "README.md", "--query", "architecture", "--actor", "llm"], alloc),
        "parse args",
    ) {
        CliOutcome::Signal(sig) => {
            assert_eq!(sig.kind, EventKind::Cite);
            assert_eq!(sig.actor, ActorKind::Llm);
            assert_eq!(must_some(sig.query.as_ref(), "query").as_str(), "architecture");
        }
        other @ (CliOutcome::Run(_) | CliOutcome::Vote(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected Signal, got {other:?}")
        }
    }
    // Normal `bfind "vote" /tmp` must still parse as a normal search!
    match must_ok(parse_args(&["vote", "/tmp"], alloc), "parse args") {
        CliOutcome::Run(r) => {
            assert_eq!(r.query.as_str(), "vote");
            assert_eq!(must_some(r.root.as_ref(), "root").as_str(), "/tmp");
        }
        other @ (CliOutcome::Vote(_) | CliOutcome::Signal(_) | CliOutcome::Help(_) | CliOutcome::Version(_)) => {
            panic!("expected normal Run for `bfind vote /tmp`, got {other:?}")
        }
    }
}

#[test]
fn codex_review_regressions_fuzzy_case_filter_author_termless() {
    let alloc = test_alloc();

    // 1. Case-sensitive path scoring: `--case-sensitive Foo` must NOT match `foo.txt`, MUST match `Foo.txt`.
    let q_cs = must_ok(Query::parse("Foo", true, alloc), "test allocation");
    assert!(!score_path_against_query("dir/foo.txt", &q_cs, false).any_hit());
    assert!(score_path_against_query("dir/Foo.txt", &q_cs, false).any_hit());

    // 2. Filter-only queries (`ext:rs`, `path:src`) mark strict & termless match eligibility.
    let cq_ext = must_ok(CompiledQuery::from_cli_str("ext:rs", false, &[], alloc), "ext:rs");
    assert!(cq_ext.allows_termless_match);
    assert!(cq_ext.strict_boolean);
    let cq_path = must_ok(CompiledQuery::from_cli_str("path:src", false, &[], alloc), "path:src");
    assert!(cq_path.allows_termless_match);
    assert!(cq_path.strict_boolean);

    // 3. Negative-only OR branch (`foo OR NOT bar`) marks `has_termless_branch = true`;
    //    `foo AND NOT bar` keeps `has_termless_branch = false`.
    let cq_or_not = must_ok(
        CompiledQuery::from_cli_str("foo OR NOT bar", false, &[], alloc),
        "foo OR NOT bar",
    );
    assert!(cq_or_not.has_termless_branch);
    let cq_and_not = must_ok(
        CompiledQuery::from_cli_str("foo AND NOT bar", false, &[], alloc),
        "foo AND NOT bar",
    );
    assert!(!cq_and_not.has_termless_branch);

    // 4. Quoted `author:"Jane Doe"` evaluates against PDF author metadata, NOT document body text!
    let cq_auth = must_ok(
        CompiledQuery::from_cli_str(r#"author:"Jane Doe""#, false, &[], alloc),
        "author phrase",
    );
    let author_jane = s("Jane Doe", alloc);
    let author_other = s("John Smith", alloc);
    let empty_txt = s("unrelated body text", alloc);
    let mention_txt = s("body mentions Jane Doe", alloc);
    let pdf_match = bfind_extract::PdfDoc {
        title: None,
        author: Some(author_jane),
        subject: None,
        keywords: None,
        page_count: 1,
        text: empty_txt,
        warnings: blaze_own::FixedVec::new(),
    };
    let pdf_nonmatch = bfind_extract::PdfDoc {
        title: None,
        author: Some(author_other),
        subject: None,
        keywords: None,
        page_count: 1,
        text: mention_txt,
        warnings: blaze_own::FixedVec::new(),
    };
    let ctx_yes = DocEvalContext {
        is_dir: false,
        rel_path: "paper.pdf",
        basename: "paper.pdf",
        parent: "",
        ext: Some("pdf"),
        depth: 1,
        file_size: 100,
        mtime_secs: 1000,
        now_secs: 2000,
        file_class: FileClass::OtherText,
        content_bytes: None,
        code_symbols: None,
        pdf: Some(&pdf_match),
        video: None,
        image: None,
        subtitle_text: None,
        case_sensitive: false,
    };
    let ctx_no = DocEvalContext {
        pdf: Some(&pdf_nonmatch),
        content_bytes: Some(b"body mentions Jane Doe"),
        ..ctx_yes
    };
    assert!(eval_query_on_doc(&cq_auth, &ctx_yes));
    assert!(!eval_query_on_doc(&cq_auth, &ctx_no));

    // 5. Fuzzy indexed candidate selection (`message~1` must recall a file containing `mesage`!).
    let mut builder = IndexBuilder::new([7u8; 32], default_test_index_cfg(), 1000, alloc);
    let mut ext = TrigramExtractor::new();
    let mut tris = GuardedVec::new_in(alloc);
    assert!(matches!(
        ext.extract_into(b"this file contains mesage typo", &mut tris),
        ExtractOutcome::Indexed(_)
    ));
    builder.add_file_with_trigrams(
        FileInput {
            rel_path: "notes.txt",
            project_bucket: ".",
            depth: 1,
            size: 30,
            mtime_secs: 900,
            file_class: FileClass::OtherText,
        },
        5,
        false,
        true,
        tris.as_slice(),
    );
    let (idx_bytes, _) = must_ok(builder.finish_to_bytes(), "finish index");
    let view = must_ok(IndexView::open(idx_bytes.as_slice(), Some([7u8; 32])), "open index");
    let cq_fuzzy = must_ok(CompiledQuery::from_cli_str("message~1", false, &[], alloc), "message~1");
    assert_eq!(cq_fuzzy.legacy.terms[0].fuzzy_max_dist, 1);
    let plan = must_ok(query_candidates(&view, &cq_fuzzy.legacy, 100, &[], alloc), "fuzzy candidates");
    assert!(
        plan.file_ids.as_slice().contains(&0),
        "expected fuzzy query `message~1` to recall `notes.txt` containing `mesage`, got {:?}",
        plan.file_ids.as_slice()
    );
}

#[test]
fn quoted_phrases_preserve_case_in_content_and_paths() {
    let alloc = test_alloc();
    let input = r#""Foo bar""#;
    let parsed = must_ok(Query::parse(input, true, alloc), "parse phrase");
    let compiled = must_ok(CompiledQuery::from_cli_str(input, true, &[], alloc), "compile phrase");
    for query in [&parsed, &compiled.legacy] {
        // Both inputs match the second word. Only the first matches the entire phrase.
        for (text, expected) in [("Foo bar", 1), ("foo bar", 0)] {
            let scan = must_some(
                must_ok(scan_content(text.as_bytes(), query, 0, alloc), "scan allocation"),
                "bar matches",
            );
            assert_eq!(scan.phrase_hits, expected, "content {text}");
            let path = score_path_against_query(text, query, false);
            assert_eq!(path.phrase_hits, expected, "path {text}");
        }
    }
}

#[test]
fn identifier_styles_match_this_is_cool_phrase_content_path_and_rank() {
    let alloc = test_alloc();
    let cq_phrase = must_ok(
        CompiledQuery::from_cli_str("\"this is cool\"", false, &[], alloc),
        "compile query",
    );
    let q_phrase = &cq_phrase.legacy;

    // 1. Content scanning: every identifier style (including CamelCase/PascalCase!) gets exact
    //    word hits AND phrase_hits == 1!
    let styles: [(&str, &[u8]); 6] = [
        ("src/a.rs", b"pub struct ThisIsCool { val: u32 }\n"),
        ("src/b.rs", b"pub fn thisIsCool() -> bool { true }\n"),
        ("src/c.rs", b"pub fn this_is_cool() -> bool { true }\n"),
        ("src/d.rs", b"pub const THIS_IS_COOL: u32 = 1;\n"),
        ("src/e.md", b"feature flag: this-is-cool\n"),
        ("src/f.md", b"// Yes, this is cool!\n"),
    ];

    let mut stats = CorpusStats::default();
    let mut cands = GuardedVec::new_in(alloc);

    for (path, body) in styles {
        let scan = must_ok(scan_content(body, q_phrase, 2, alloc), "test allocation")
            .unwrap_or_else(|| panic!("expected content hit for {path}"));
        assert_eq!(scan.phrase_hits, 1, "expected phrase hit for {path}");
        for (ti, h) in scan.term_hits.iter().enumerate() {
            assert!(
                h.exact_word >= 1,
                "expected exact_word >= 1 for term `{}` in {path}, got {h:?}",
                q_phrase.terms[ti].raw.as_str()
            );
        }
        if let Some(c) = make_file_cand(path, "demo", 2, body, q_phrase, &mut stats, alloc) {
            must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
        }
    }

    // Negative controls: scattered words & cross-statement newlines must NOT trigger phrase_hits!
    let scattered = b"let this = 1;\nlet is = 2;\nlet cool = 3;\n";
    let scan_scattered = must_some(
        must_ok(scan_content(scattered, q_phrase, 2, alloc), "test allocation"),
        "content match",
    );
    assert_eq!(scan_scattered.phrase_hits, 0, "scattered lines must not match phrase");
    let semi_nl = b"this;\nis;\ncool;\n";
    let scan_semi = must_some(
        must_ok(scan_content(semi_nl, q_phrase, 2, alloc), "test allocation"),
        "content match",
    );
    assert_eq!(scan_semi.phrase_hits, 0, "newline/semicolon separation must not match phrase");

    if let Some(c) = make_file_cand("src/noise_cool.rs", "demo", 2, b"let cool = 42;\n", q_phrase, &mut stats, alloc) {
        must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
    }
    if let Some(c) = make_file_cand("src/noise_scattered.rs", "demo", 2, scattered, q_phrase, &mut stats, alloc) {
        must_ok(cands.try_push(c).map_err(|e| e.why), "test allocation");
    }

    let outcome = must_ok(
        rank_and_diversify(
            cands,
            &stats,
            q_phrase,
            RankConfig { max_per_project: 20, ..RankConfig::default() },
            alloc,
        ),
        "rank search results",
    );
    // All 6 identifier-style files must have `has_phrase == true`, `has_exact_token == true`,
    // `!prefix_only`, and rank strictly above both distractors!
    assert!(outcome.top_results.len() >= 8);
    for hit in outcome.top_results.iter().take(6) {
        assert!(hit.tags.has_phrase, "expected has_phrase on {}", hit.rel_path.as_str());
        assert!(hit.tags.has_exact_token, "expected has_exact_token on {}", hit.rel_path.as_str());
        assert!(!hit.tags.prefix_only, "must not mark {} as prefix_only", hit.rel_path.as_str());
    }
    let min_style_score = outcome.top_results.iter().take(6).map(|h| h.score).fold(f32::INFINITY, f32::min);
    let max_noise_score = outcome.top_results.iter().skip(6).map(|h| h.score).fold(0.0f32, f32::max);
    assert!(
        min_style_score > max_noise_score,
        "all 6 styles (min={min_style_score}) must beat distractors (max={max_noise_score})"
    );

    // 2. Path / basename matching for `"this is cool"` across all filename styles!
    for p in ["pkg/ThisIsCool.rs", "pkg/this_is_cool.rs", "pkg/THIS_IS_COOL.rs", "pkg/this-is-cool.rs"] {
        let pm = score_path_against_query(p, q_phrase, false);
        assert_eq!(pm.phrase_hits, 1, "expected path phrase hit for {p}");
        assert_eq!(pm.best_basename_kind, MatchKind::ExactToken, "expected ExactToken for {p}");
    }

    // 3. Acronym & digit-upper CamelCase boundaries (`HTTPServer`, `v2Api`)!
    let q_http = must_ok(Query::parse("\"http server\"", false, alloc), "test allocation");
    let scan_http = must_some(
        must_ok(scan_content(b"struct HTTPServer {}\n", &q_http, 1, alloc), "test allocation"),
        "content match",
    );
    assert_eq!(scan_http.phrase_hits, 1);
    assert_eq!(scan_http.term_hits[0].exact_word, 1);
    assert_eq!(scan_http.term_hits[1].exact_word, 1);

    let q_v2 = must_ok(Query::parse("\"v2 api\"", false, alloc), "test allocation");
    let scan_v2 = must_some(
        must_ok(scan_content(b"fn call_v2Api() {}\n", &q_v2, 1, alloc), "test allocation"),
        "content match",
    );
    assert_eq!(scan_v2.phrase_hits, 1);
    assert_eq!(scan_v2.term_hits[0].exact_word, 1);
    assert_eq!(scan_v2.term_hits[1].exact_word, 1);
}

#[test]
fn cross_style_compound_identifier_queries_trigrams_symbols_and_highlights() {
    let alloc = test_alloc();
    let root_hash = hash_root_path(b"/Volumes/Projects/compound-test");
    let mut builder = IndexBuilder::new(root_hash, default_test_index_cfg(), 1_750_000_000, alloc);
    let mut extractor = TrigramExtractor::new();

    let corpus: [(&str, &[u8]); 9] = [
        ("a/ThisIsCool.rs", b"pub struct ThisIsCool {}\n"),
        ("b/this_is_cool.rs", b"pub fn this_is_cool() {}\n"),
        ("c/THIS_IS_COOL.rs", b"pub const THIS_IS_COOL: u32 = 1;\n"),
        ("d/this-is-cool.md", b"# this-is-cool\n"),
        ("e/prose.md", b"Yes, this is cool.\n"),
        ("f/utf8_emoji.rs", "/// 🚀 cool helper\npub fn this_is_cool() {}\n".as_bytes()),
        ("g/flat.txt", b"slug=thisiscool\n"),
        ("h/scattered.rs", b"let this = 1;\nlet cool = 2;\n"),
        ("i/http.rs", b"pub struct HTTPServer {}\n"),
    ];

    for &(path, body) in corpus.iter() {
        builder.add_file_with_bytes(
            code_input(path, "proj", len_u64(body.len()), 1_750_000_000),
            Some(body),
            &mut extractor,
        );
    }
    let (bytes, _) = must_ok(builder.finish_to_bytes(), "serialize index");
    let view = must_ok(IndexView::open(bytes.as_slice(), Some(root_hash)), "open index");

    // 1. 100% trigram superset recall across every identifier query convention!
    for q_str in [
        "\"this is cool\"",
        "this is cool",
        "ThisIsCool",
        "this_is_cool",
        "THIS_IS_COOL",
        "this-is-cool",
        "HTTPServer",
        "http_server",
    ] {
        let cq = must_ok(
            CompiledQuery::from_cli_str(q_str, false, &[], alloc),
            "compile query",
        );
        let plan = must_ok(query_candidates(&view, &cq.legacy, usize::MAX, &[], alloc), "query candidates");
        for &(path, body) in corpus.iter() {
            if must_ok(scan_content(body, &cq.legacy, 0, alloc), "test allocation").is_some() {
                let rec = must_some(view.find_file_by_path(path), "indexed file");
                assert!(
                    plan.file_ids.as_slice().binary_search(&rec.file_id).is_ok(),
                    "RECALL BUG for `{q_str}`: brute-force matched `{path}` but trigram index missed it!"
                );
            }
        }
    }

    // 2. Compound queries cross-match all identifier styles + UTF-8 emoji file, prefer exact
    //    literal spelling over cross-style hits, and reject scattered lines!
    for (q_str, exact_idx) in [
        ("ThisIsCool", 0usize),
        ("this_is_cool", 1usize),
        ("THIS_IS_COOL", 2usize),
        ("this-is-cool", 3usize),
    ] {
        let q = must_ok(Query::parse(q_str, false, alloc), "test allocation");
        let mut exact_tf = 0u32;
        let mut cross_tf = u32::MAX;
        for (idx, &(path, body)) in corpus[..6].iter().enumerate() {
            let scan = must_ok(scan_content(body, &q, 1, alloc), "test allocation")
                .unwrap_or_else(|| panic!("query `{q_str}` must match `{path}`"));
            assert!(scan.term_hits[0].exact_word >= 1, "query `{q_str}` exact_word on `{path}`");
            if idx == exact_idx {
                exact_tf = scan.term_hits[0].exact_word;
            } else if idx < 5 {
                cross_tf = cross_tf.min(scan.term_hits[0].exact_word);
            }
        }
        assert!(
            exact_tf > cross_tf,
            "query `{q_str}` exact literal spelling (tf={exact_tf}) should outrank cross-style (tf={cross_tf})"
        );
        assert!(
            must_ok(scan_content(corpus[7].1, &q, 1, alloc), "test allocation").is_none(),
            "compound query `{q_str}` must NOT match scattered `this` / `cool` lines"
        );
        // Path matching across styles achieves ExactName on stem!
        for p in ["a/ThisIsCool.rs", "b/this_is_cool.rs", "c/THIS_IS_COOL.rs", "d/this-is-cool.md"] {
            let pm = score_path_against_query(p, &q, false);
            assert_eq!(
                pm.best_basename_kind,
                MatchKind::ExactName,
                "compound query `{q_str}` should achieve ExactName on `{p}`"
            );
        }
    }

    // 3. `--case-sensitive` stays strictly literal!
    let q_cs = must_ok(Query::parse("ThisIsCool", true, alloc), "test allocation");
    assert!(must_ok(scan_content(corpus[0].1, &q_cs, 1, alloc), "test allocation").is_some());
    assert!(must_ok(scan_content(corpus[1].1, &q_cs, 1, alloc), "test allocation").is_none());
    assert!(must_ok(scan_content(corpus[2].1, &q_cs, 1, alloc), "test allocation").is_none());
    assert!(must_ok(scan_content(corpus[3].1, &q_cs, 1, alloc), "test allocation").is_none());
    assert!(score_path_against_query("a/ThisIsCool.rs", &q_cs, false).any_hit());
    assert!(!score_path_against_query("b/this_is_cool.rs", &q_cs, false).any_hit());

    // 4. Strict boolean & code-symbol queries cross-match (`fn:ThisIsCool` -> `fn this_is_cool`)!
    let cq_fn = must_ok(
        CompiledQuery::from_cli_str("fn:ThisIsCool", false, &[], alloc),
        "compile query",
    );
    let syms_snake = bfind_extract::extract_code_symbols(
        b"pub fn this_is_cool() {}\n",
        bfind_extract::CodeLang::Rust,
        bfind_extract::DEFAULT_MAX_SYMBOLS,
        alloc,
    );
    let ctx_fn = DocEvalContext {
        is_dir: false,
        rel_path: "b/this_is_cool.rs",
        basename: "this_is_cool.rs",
        parent: "b",
        ext: Some("rs"),
        depth: 2,
        file_size: 25,
        mtime_secs: 1000,
        now_secs: 2000,
        file_class: FileClass::Code,
        content_bytes: Some(b"pub fn this_is_cool() {}\n"),
        code_symbols: Some(syms_snake.as_slice()),
        pdf: None,
        video: None,
        image: None,
        subtitle_text: None,
        case_sensitive: false,
    };
    assert!(eval_query_on_doc(&cq_fn, &ctx_fn));
    assert_eq!(
        must_ok(find_matching_symbols(&cq_fn, syms_snake.as_slice(), 4, alloc), "test allocation").len(),
        1,
    );

    // 5. Highlighting spans cover the full cross-style identifier!
    for sample in ["struct ThisIsCool {}", "fn this_is_cool() {}", "const THIS_IS_COOL = 1;"] {
        let spans_phrase = must_ok(
            collect_highlight_spans(sample, &["this is cool"], false, alloc),
            "test allocation",
        );
        assert_eq!(spans_phrase.len(), 1, "expected 1 merged highlight span for phrase on `{sample}`");
        let (s, e) = spans_phrase[0];
        let highlighted = &sample[s..e];
        assert!(
            matches!(highlighted, "ThisIsCool" | "this_is_cool" | "THIS_IS_COOL"),
            "unexpected highlighted slice `{highlighted}` in `{sample}`"
        );

        let spans_camel = must_ok(
            collect_highlight_spans(sample, &["ThisIsCool"], false, alloc),
            "test allocation",
        );
        assert_eq!(spans_camel.len(), 1, "expected 1 highlight span for `ThisIsCool` on `{sample}`");
    }

    // 6. Budgeted trigram cap with stopword-heavy quoted phrase (`"this is cool"`):
    //    500 `cool`-only distractors + 3 `ThisIsCool`/`this_is_cool`/`THIS_IS_COOL` files
    //    under a tight cap of 50 MUST retain all 3 target files!
    let mut b_cap = IndexBuilder::new([9u8; 32], default_test_index_cfg(), 1_750_000_000, alloc);
    for i in 0..500u32 {
        let p = std::format!("z/noise_{i:04}.rs");
        b_cap.add_file_with_bytes(
            code_input(&p, "proj", 16, 1_750_000_000),
            Some(b"let cool = 1;\n"),
            &mut extractor,
        );
    }
    b_cap.add_file_with_bytes(
        code_input("z/target_camel.rs", "proj", 24, 1_750_000_000),
        Some(b"struct ThisIsCool {}\n"),
        &mut extractor,
    );
    b_cap.add_file_with_bytes(
        code_input("z/target_snake.rs", "proj", 24, 1_750_000_000),
        Some(b"fn this_is_cool() {}\n"),
        &mut extractor,
    );
    b_cap.add_file_with_bytes(
        code_input("z/target_upper.rs", "proj", 24, 1_750_000_000),
        Some(b"const THIS_IS_COOL: u8 = 1;\n"),
        &mut extractor,
    );
    let (cap_bytes, _) = must_ok(b_cap.finish_to_bytes(), "serialize index");
    let cap_view = must_ok(IndexView::open(cap_bytes.as_slice(), Some([9u8; 32])), "open index");
    let cq_p = must_ok(
        CompiledQuery::from_cli_str("\"this is cool\"", false, &[], alloc),
        "compile query",
    );
    let cap_plan = must_ok(query_candidates(&cap_view, &cq_p.legacy, 50, &[], alloc), "query candidates");
    for target in ["z/target_camel.rs", "z/target_snake.rs", "z/target_upper.rs"] {
        let fid = must_some(cap_view.find_file_by_path(target), "indexed file").file_id;
        assert!(
            cap_plan.file_ids.as_slice().binary_search(&fid).is_ok(),
            "budgeted trigram cap dropped `{target}` for quoted phrase `\"this is cool\"`!"
        );
    }
}
