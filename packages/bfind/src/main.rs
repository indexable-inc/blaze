//! Thin CLI entry point for `bfind`.
//!
//! All query parsing (`bfind-expr`), multimodal extraction (`bfind-extract`), GPU compute kernels
//! (`bfind-gpu`), tokenization, NEON/SSE2 SIMD scanning, persistent per-chunk Merkle-verified
//! trigram + directory indexing (`BFX1` v4), BM25F + MMR ranking, and output formatting live in
//! the `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]` `bfind` library core.
//! `driver.rs` handles parallel `getattrlistbulk`/`getdents64` + `pread` over `blaze-sys`, and
//! this file handles only argv, index lifecycle routing, stdout/stderr, and overflow spill writing.

#![cfg_attr(not(target_os = "macos"), forbid(unsafe_code))]

mod driver;

use std::env;
use std::fs;
use std::io::{self, IsTerminal as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use bfind::cli_spec::{CliArgs, CliOutcome, ColorMode, MAX_ARGS, MAX_ARG_BYTES, SignalArgs, VoteArgs, parse_args};
use bfind::expr_bridge::CompiledQuery;
use bfind::format::{
    ColorSupport, IndexFreshness, OutputFormat, RenderError, RenderMeta, try_render_output, try_render_spill_file,
    try_spill_filename,
};
use bfind::gpu_search::try_format_gpu_info;
use bfind::index::{IndexError, IndexView, hash_root_path, try_index_filename_for_hash};
use bfind::rank::{
    CorpusStats, RankConfig, RankSignals, fuse_branches_rrf, rank_and_diversify,
    rank_and_diversify_with_signals,
};
use bfind::signals::{
    DocId, EventKind, SignalAckMeta, SignalEvent, collect_positive_navboost_docs,
    doc_id_for_path, query_signature, try_format_signal_ack,
};
use driver::{
    BgRefreshOutcome, ENV_DETACHED_REFRESH, ENV_LOCK_HANDOFF_PID, IndexBuildStats,
    SearchPhaseTimings, WalkConfig, elapsed_us, extract_git_cochange_groups,
    incremental_refresh_index, inject_navboost_candidates, load_signal_ledger, map_index_storage,
    now_unix_ms, now_unix_secs, open_index_parallel, parallel_walk, parallel_walk_and_build_index,
    populate_winner_snippets, process_alloc, refresh_lock_path, release_refresh_lock_if_owned,
    search_similar_images, search_with_index, spawn_detached_refresh, update_signal_ledger,
};

/// Default candidate cap for warm indexed content scans on huge corpora (all multi-clause,
/// path+content, and rarest-clause hits are prioritized ahead of single common terms).
const DEFAULT_MAX_CONTENT_CANDIDATES: usize = 450;

fn stderr_line(message: std::fmt::Arguments<'_>) {
    // There is no secondary diagnostic channel. Keep the original exit status
    // if stderr is closed, including when logging optional timing information.
    match writeln!(io::stderr(), "{message}") {
        Ok(()) | Err(_) => {}
    }
}

fn report(message: std::fmt::Arguments<'_>) {
    stderr_line(format_args!("bfind: {message}"));
}

fn output_failure(error: impl std::fmt::Display) -> ExitCode {
    report(format_args!("cannot format output: {error}"));
    ExitCode::FAILURE
}

fn stdout_status(result: io::Result<()>) -> ExitCode {
    match result.and_then(|()| io::stdout().flush()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) if e.kind() == io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
        Err(e) => {
            report(format_args!("stdout write failed: {e}"));
            ExitCode::FAILURE
        }
    }
}

fn main() -> ExitCode {
    let alloc = process_alloc();
    let mut owned_args = Vec::new();
    let mut remaining = MAX_ARG_BYTES;
    for arg in env::args_os().skip(1) {
        if owned_args.len() >= MAX_ARGS || arg.len() > remaining {
            report(format_args!("arguments exceed {MAX_ARGS} entries or {MAX_ARG_BYTES} bytes"));
            return ExitCode::from(2);
        }
        remaining -= arg.len();
        match arg.into_string() {
            Ok(text) => owned_args.push(text),
            Err(_) => {
                report(format_args!("expected UTF-8 arguments"));
                return ExitCode::from(2);
            }
        }
    }
    let arg_refs: Vec<&str> = owned_args.iter().map(String::as_str).collect();

    let cli = match parse_args(&arg_refs, alloc) {
        Ok(CliOutcome::Help(text)) => {
            return stdout_status(io::stdout().write_all(text.as_bytes()));
        }
        Ok(CliOutcome::Version(ver)) => {
            return stdout_status(writeln!(io::stdout(), "{ver}"));
        }
        Ok(CliOutcome::Vote(vote)) => {
            return run_vote_command(&vote, alloc);
        }
        Ok(CliOutcome::Signal(sig)) => {
            return run_signal_command(&sig, alloc);
        }
        Ok(CliOutcome::Run(args)) => args,
        Err(err) => {
            report(format_args!("{err}"));
            return ExitCode::from(2);
        }
    };

    if cli.emit_msl {
        return match bfind_gpu::emit_all_msl_in(alloc) {
            Ok(msl) => stdout_status(io::stdout().write_all(msl.as_bytes())),
            Err(e) => {
                report(format_args!("MSL emission failed: {e}"));
                ExitCode::FAILURE
            }
        };
    }

    if cli.gpu_info {
        return match try_format_gpu_info(alloc) {
            Ok(info) => stdout_status(io::stdout().write_all(info.as_bytes())),
            Err(e) => {
                report(format_args!("cannot format GPU information: {e}"));
                ExitCode::FAILURE
            }
        };
    }

    let t0 = Instant::now();

    // Compile expressive query FIRST so `--explain` works cleanly without needing a directory scan!
    let compiled_opt = if cli.index_only {
        None
    } else {
        let res = if let Some(ref tab) = cli.query_tab {
            CompiledQuery::from_tab(tab.as_str(), cli.case_sensitive, cli.extra_exts.as_slice(), alloc)
        } else if let Some(ref json) = cli.query_json {
            CompiledQuery::from_json(json.as_str(), cli.case_sensitive, cli.extra_exts.as_slice(), alloc)
        } else {
            CompiledQuery::from_cli_str(cli.query.as_str(), cli.case_sensitive, cli.extra_exts.as_slice(), alloc)
        };
        match res {
            Ok(cq) => Some(cq),
            Err(err) => {
                report(format_args!("{err}"));
                return ExitCode::from(2);
            }
        }
    };

    // When `--explain` is passed WITHOUT an explicit [ROOT], print the compiled AST/plan immediately
    // with zero filesystem I/O. When passed ALONGSIDE a search root, run the full search and show
    // the transparent 5-signal score breakdown (`lexical`, `frecency`, `navboost_vote`, `authority`,
    // `rrf`, `total`) for top hits!
    if cli.explain && cli.root.is_none() {
        if let Some(ref cq) = compiled_opt {
            let text = match cq.try_format_explain(alloc) {
                Ok(text) => text,
                Err(e) => return output_failure(e),
            };
            return stdout_status(io::stdout().write_all(text.as_bytes()));
        }
    }

    let root_path: PathBuf = match cli.root {
        Some(ref r) => expand_tilde(r.as_str()),
        None => match env::current_dir() {
            Ok(p) => p,
            Err(e) => {
                report(format_args!("cannot read current directory: {e}"));
                return ExitCode::FAILURE;
            }
        },
    };

    let canonical_root = match fs::canonicalize(&root_path) {
        Ok(path) => path,
        Err(e) => {
            report(format_args!("cannot resolve {}: {e}", root_path.display()));
            return ExitCode::FAILURE;
        }
    };
    if !canonical_root.is_dir() {
        report(format_args!("{}: not a directory", root_path.display()));
        return ExitCode::FAILURE;
    }

    // Path strings are part of document identities. Replacement characters can
    // merge unrelated files in ranking signals.
    let Some(root_prefix) = canonical_root.to_str() else {
        report(format_args!("canonical search root is not UTF-8"));
        return ExitCode::from(2);
    };
    let root_hash = hash_root_path(root_prefix.as_bytes());
    let index_path = match resolve_index_path(&cli, &root_hash, alloc) {
        Ok(path) => path,
        Err(e) => {
            report(format_args!("cannot construct index path: {e}"));
            return ExitCode::FAILURE;
        }
    };

    let Some(compiled) = compiled_opt else {
        return run_index_only(&cli, &canonical_root, root_hash, &index_path, t0, alloc);
    };
    if compiled.is_empty() {
        report(format_args!("empty query (run `bfind --help`)"));
        return ExitCode::from(2);
    }

    // Load and BLAKE3-verify persistent `BSG1` behavioral signal ledger (frecency + Navboost votes).
    // Never silently swallow corruption (rule 3: fail loudly naming path and error).
    let signals_path = resolve_signals_path(cli.signals_path.as_ref().map(|s| s.as_str()));
    let ledger_opt = match load_signal_ledger(&signals_path, alloc) {
        Ok(opt) => opt,
        Err(msg) => {
            report(format_args!("{msg}"));
            return ExitCode::FAILURE;
        }
    };
    let now_secs = now_unix_secs();
    let now_ms = now_unix_ms();
    let query_sigs = match compiled.try_query_signatures(alloc) {
        Ok(sigs) => sigs,
        Err(e) => {
            report(format_args!("cannot collect query signatures: {e}"));
            return ExitCode::FAILURE;
        }
    };
    let voted = match ledger_opt.as_ref().map(|ledger| {
        collect_positive_navboost_docs(ledger, query_sigs.as_slice(), now_ms, alloc)
    }).transpose() {
        Ok(docs) => docs,
        Err(error) => {
            report(format_args!("cannot collect voted documents: {error}"));
            return ExitCode::FAILURE;
        }
    };
    let navboost_doc_ids = voted.as_ref().map(|docs| docs.as_slice()).unwrap_or_default();

    let query = &compiled.legacy;
    let query_max_depth = query.inline_max_depth.unwrap_or(cli.max_depth).min(cli.max_depth);

    let walk_cfg = WalkConfig {
        max_depth: query_max_depth,
        max_files: cli.max_files,
        max_dirs: cli.max_dirs,
        max_file_size: cli.max_file_size,
        timeout_ms: cli.timeout_ms,
        threads: cli.threads,
        names_only: cli.names_only,
        content_only: cli.content_only,
        include_hidden: cli.include_hidden,
        no_ignore: cli.no_ignore,
        gpu_filter: cli.gpu_filter,
    };

    let build_cfg = WalkConfig { max_depth: cli.max_depth, ..walk_cfg };
    let max_content_candidates = if cli.show_all {
        usize::MAX
    } else {
        DEFAULT_MAX_CONTENT_CANDIDATES
    };

    let display_limit = if cli.show_all { usize::MAX } else { cli.limit };
    let rank_cfg = RankConfig {
        display_limit,
        max_top_dirs: if cli.show_all { 50 } else { cli.max_top_dirs },
        max_per_prefix_stem: if cli.show_all { u32::MAX } else { cli.max_per_prefix_stem },
        max_per_project: if cli.show_all { u32::MAX } else { cli.max_per_project },
        max_per_exact_stem: if cli.show_all { u32::MAX } else { 3 },
        now_secs,
    };

    let cochange_owned = extract_git_cochange_groups(&canonical_root, root_prefix);
    let cochange_slices: Vec<&[DocId]> = cochange_owned.iter().map(Vec::as_slice).collect();
    let rank_signals = RankSignals {
        ledger: ledger_opt.as_ref(),
        query_sigs: query_sigs.as_slice(),
        root_prefix,
        now_ms,
        cochange_groups: cochange_slices.as_slice(),
    };

    // Multi-branch cross-language RRF execution path (`--query-tab '{branches: [...]}'`):
    if !compiled.branches.is_empty() {
        return run_multi_branch_search(
            &cli,
            &compiled,
            &root_path,
            &canonical_root,
            root_hash,
            &index_path,
            walk_cfg,
            max_content_candidates,
            rank_cfg,
            &rank_signals,
            navboost_doc_ids,
            t0,
            alloc,
        );
    }

    let mut read_index_us = 0u64;
    let mut open_verify_us = 0u64;
    let mut refresh_us = 0u64;
    let mut phase_timings: Option<SearchPhaseTimings> = None;
    let mut bg_refresh_spawned = false;
    let mut index_freshness = IndexFreshness::Unindexed;

    let direct_walk = || parallel_walk(&canonical_root, &compiled, walk_cfg, alloc);
    let cold_build = || {
        parallel_walk_and_build_index(
            &canonical_root,
            root_hash,
            Some(&compiled),
            query_max_depth,
            build_cfg,
            &index_path,
            alloc,
        )
        .map(|(cands, stats, _)| (cands, stats))
    };

    // Dedicated `similar:<path>` perceptual visual similarity path over `bfind-gpu`!
    let result = if let Some(ref target_img) = compiled.similar_target {
        if !cli.no_index && index_path.exists() {
            let storage = match map_index_storage(&index_path) {
                Ok(st) => st,
                Err(e) => {
                    report(format_args!("{e} (re-run with --reindex)"));
                    return ExitCode::FAILURE;
                }
            };
            let view = match open_index_parallel(&storage, Some(root_hash), cli.threads, cli.verify_full) {
                Ok(v) => v,
                Err(e) => {
                    report(format_args!(
                        "{}: index verification failed: {e} (re-run with --reindex)",
                        index_path.display()
                    ));
                    return ExitCode::FAILURE;
                }
            };
            let usable = compatible_index(&view, walk_cfg);
            if usable {
                index_freshness = IndexFreshness::Fresh;
            }
            search_similar_images(
                &canonical_root,
                target_img.as_str(),
                &compiled,
                usable.then_some(&view),
                walk_cfg,
                alloc,
            )
        } else {
            search_similar_images(&canonical_root, target_img.as_str(), &compiled, None, walk_cfg, alloc)
        }
    } else if cli.no_index {
        direct_walk()
    } else if cli.reindex {
        index_freshness = IndexFreshness::ColdBuilt;
        cold_build()
    } else if index_path.exists() {
        let t_read_idx = Instant::now();
        let raw_storage = match map_index_storage(&index_path) {
            Ok(res) => res,
            Err(e) => {
                report(format_args!("{e} (re-run with --reindex)"));
                return ExitCode::FAILURE;
            }
        };
        read_index_us = elapsed_us(t_read_idx);
        let t_open = Instant::now();
        let opened = open_index_parallel(&raw_storage, Some(root_hash), cli.threads, cli.verify_full);
        open_verify_us = elapsed_us(t_open);
        match opened {
            Ok(view) => {
                let hdr = view.header();
                // A wider index can answer narrower searches, but its untrusted header
                // must never raise the walk limits for a foreground or detached refresh.
                let wider = hdr.config.max_file_size > cli.max_file_size
                    || hdr.config.max_depth > cli.max_depth;
                if cli.refresh_index && (wider || !compatible_index(&view, build_cfg)) {
                    index_freshness = IndexFreshness::ColdBuilt;
                    cold_build()
                } else if !compatible_index(&view, walk_cfg) {
                    report(format_args!(
                        "note: cached index flags differ from request; running direct walk"
                    ));
                    direct_walk()
                } else {
                    // Use the newer of `hdr.built_at_secs` and the index file's on-disk mtime so a
                    // large index that took >30s to serialize & atomically rename does not appear
                    // immediately stale the instant it lands on disk!
                    let index_mtime_secs = fs::metadata(&index_path)
                        .ok()
                        .and_then(|m| m.modified().ok())
                        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                        .map(|d| d.as_secs())
                        .unwrap_or(0);
                    let effective_built_at = hdr.built_at_secs.max(index_mtime_secs);
                    let age_secs = now_unix_secs().saturating_sub(effective_built_at);
                    let auto_ttl = if view.dir_count() <= 4_000 { 10 } else { 30 };

                    if cli.refresh_index {
                        // Explicit `--refresh`: synchronous refresh before answering!
                        let t_ref = Instant::now();
                        if let Err(err) = view.verify_all_chunks() {
                            report(format_args!(
                                "{}: {err} (re-run with --reindex to rebuild)",
                                index_path.display()
                            ));
                            return ExitCode::FAILURE;
                        }
                        match incremental_refresh_index(
                            &canonical_root,
                            &view,
                            build_cfg,
                            &index_path,
                            alloc,
                        ) {
                            Ok((fresh_bytes, _)) => {
                                refresh_us = elapsed_us(t_ref);
                                index_freshness = IndexFreshness::Fresh;
                                match IndexView::open_lazy(fresh_bytes.as_slice(), Some(root_hash)) {
                                    Ok(fresh_view) => search_with_index(
                                        &canonical_root,
                                        &fresh_view,
                                        &compiled,
                                        walk_cfg,
                                        max_content_candidates,
                                        alloc,
                                    )
                                    .map(|(cands, st, pt)| {
                                        phase_timings = Some(pt);
                                        (cands, st)
                                    }),
                                    Err(err) => {
                                        report(format_args!(
                                            "{}: freshly written index failed verification: {err}",
                                            index_path.display()
                                        ));
                                        return ExitCode::FAILURE;
                                    }
                                }
                            }
                            Err(msg) => Err(msg),
                        }
                    } else {
                        // Default path: ALWAYS answer immediately from the on-demand Merkle-verified
                        // cached index, then spawn a detached background refresh if stale!
                        let res = match search_with_index(
                            &canonical_root,
                            &view,
                            &compiled,
                            walk_cfg,
                            max_content_candidates,
                            alloc,
                        ) {
                            Ok((cands, st, pt)) => {
                                phase_timings = Some(pt);
                                (cands, st)
                            }
                            Err(msg) => {
                                report(format_args!("{msg}"));
                                return ExitCode::FAILURE;
                            }
                        };

                        if age_secs >= auto_ttl {
                            if cli.no_refresh || wider {
                                index_freshness = IndexFreshness::Cached;
                            } else {
                                let bg = spawn_detached_refresh(
                                    &index_path,
                                    &canonical_root,
                                    cli.index_path.as_ref().map(|s| s.as_str()),
                                    hdr.config,
                                    build_cfg,
                                );
                                bg_refresh_spawned = bg == BgRefreshOutcome::Spawned;
                                index_freshness = match bg {
                                    BgRefreshOutcome::Spawned | BgRefreshOutcome::AlreadyRunning => {
                                        IndexFreshness::ServingCachedBgRefreshing
                                    }
                                    BgRefreshOutcome::Failed => IndexFreshness::Cached,
                                };
                            }
                        } else {
                            index_freshness = IndexFreshness::Fresh;
                        }
                        Ok(res)
                    }
                }
            }
            Err(IndexError::UnsupportedVersion { found, expected }) => {
                index_freshness = IndexFreshness::ColdBuilt;
                report(format_args!(
                    "{}: index version {found} != {expected}; rebuilding index",
                    index_path.display()
                ));
                cold_build()
            }
            Err(err) => {
                report(format_args!(
                    "{}: {err} (re-run with --reindex to rebuild)",
                    index_path.display()
                ));
                return ExitCode::FAILURE;
            }
        }
    } else if cli.names_only {
        direct_walk()
    } else {
        index_freshness = IndexFreshness::ColdBuilt;
        cold_build()
    };
    let (mut candidates, stats) = match result {
        Ok(res) => res,
        Err(msg) => {
            report(format_args!("{msg}"));
            return ExitCode::FAILURE;
        }
    };

    // Inject any OOV Navboost-voted document not already returned by lexical search (0 cost if empty!).
    if !navboost_doc_ids.is_empty() {
        let injected = if !cli.no_index && index_path.exists() {
            let storage = match map_index_storage(&index_path) {
                Ok(st) => st,
                Err(e) => {
                    report(format_args!("{e} (re-run with --reindex)"));
                    return ExitCode::FAILURE;
                }
            };
            let view = match open_index_parallel(&storage, Some(root_hash), cli.threads, false) {
                Ok(v) => v,
                Err(e) => {
                    report(format_args!(
                        "{}: index verification failed: {e} (re-run with --reindex)",
                        index_path.display()
                    ));
                    return ExitCode::FAILURE;
                }
            };
            inject_navboost_candidates(
                &canonical_root,
                root_prefix,
                navboost_doc_ids,
                &compiled,
                compatible_index(&view, walk_cfg).then_some(&view),
                walk_cfg,
                &mut candidates,
                alloc,
            )
        } else {
            inject_navboost_candidates(
                &canonical_root,
                root_prefix,
                navboost_doc_ids,
                &compiled,
                None,
                walk_cfg,
                &mut candidates,
                alloc,
            )
        };
        if let Err(msg) = injected {
            report(format_args!("{msg}"));
            return ExitCode::FAILURE;
        }
    }

    let t_rank = Instant::now();
    let mut outcome = match rank_and_diversify_with_signals(
        candidates, &stats, query, &rank_signals, rank_cfg, alloc,
    ) {
        Ok(outcome) => outcome,
        Err(e) => {
            report(format_args!("cannot rank search results: {e}"));
            return ExitCode::FAILURE;
        }
    };
    let rank_us = elapsed_us(t_rank);
    // Lazily extract crisp line snippets ONLY for winning files lacking snippets (< 2 ms total!).
    let t_snip = Instant::now();
    if !cli.names_only && compiled.similar_target.is_none() {
        populate_winner_snippets(&canonical_root, query, &mut outcome, 30, cli.max_file_size, alloc);
    }
    let snippets_us = elapsed_us(t_snip);
    let elapsed_ms = u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);

    if env::var_os("BFIND_TIMING").is_some() {
        if let Some(pt) = phase_timings {
            stderr_line(format_args!(
                "[bfind timing] total={}ms | map_idx={}us verify_open={}us refresh={}us path_scan={}us trigram={}us cand_read={}us merge={}us rank={}us snippets={}us (cands_sel={}, cands_filt={}, chunks_verified={}+{}/{}, bg_refresh_spawned={}, freshness={})",
                elapsed_ms,
                read_index_us,
                open_verify_us,
                refresh_us,
                pt.path_scan_us,
                pt.trigram_query_us,
                pt.candidate_read_us,
                pt.merge_us,
                rank_us,
                snippets_us,
                pt.candidates_selected,
                pt.candidates_filtered,
                pt.meta_chunks_verified,
                pt.posting_chunks_verified,
                pt.total_chunks,
                bg_refresh_spawned,
                index_freshness.as_str(),
            ));
        } else {
            stderr_line(format_args!(
                "[bfind timing] total={}ms ({}) | rank={}us snippets={}us (bg_refresh_spawned={})",
                elapsed_ms,
                index_freshness.as_str(),
                rank_us,
                snippets_us,
                bg_refresh_spawned,
            ));
        }
    }

    let root_display = root_path.display().to_string();
    let query_label = compiled.display_query.as_str();

    let color = resolve_color_support(cli.color);

    // Collect positive query terms, phrases & literals for heat-graded crimson highlighting in `Pretty` mode.
    let mut highlight_terms: Vec<&str> = Vec::new();
    for p in query.phrases.iter() {
        let s = p.as_str();
        if !s.is_empty() && !highlight_terms.contains(&s) {
            highlight_terms.push(s);
        }
    }
    let has_non_stop = query.terms.iter().any(|t| !t.is_stopword);
    for t in query.terms.iter() {
        if has_non_stop && t.is_stopword {
            continue;
        }
        let s = if query.case_sensitive || t.is_compound_ident {
            t.raw.as_str()
        } else {
            t.lower.as_str()
        };
        if !s.is_empty() && !highlight_terms.contains(&s) {
            highlight_terms.push(s);
        }
    }
    for lit in compiled.positive.literals.iter() {
        let s = lit.lower.as_str();
        if !s.is_empty() && !highlight_terms.contains(&s) {
            highlight_terms.push(s);
        }
    }

    let meta = RenderMeta {
        query: query_label,
        root_display: &root_display,
        elapsed_ms,
        color,
        spill_path: None,
        highlight_terms: highlight_terms.as_slice(),
        case_sensitive: query.case_sensitive,
        index_freshness,
        show_explain: cli.explain,
    };

    write_search_output(&cli, &compiled, &outcome, &stats, meta, alloc).unwrap_or_else(output_failure)
}

fn compatible_index(view: &IndexView<'_>, cfg: WalkConfig) -> bool {
    let indexed = view.header().config;
    indexed.include_hidden == cfg.include_hidden
        && indexed.no_ignore == cfg.no_ignore
        && cfg.max_file_size <= indexed.max_file_size
        && cfg.max_depth <= indexed.max_depth
}

fn write_search_output(
    cli: &CliArgs<'_>,
    compiled: &CompiledQuery<'static>,
    outcome: &bfind::rank::SearchOutcome<'_>,
    stats: &CorpusStats,
    meta: RenderMeta<'_>,
    alloc: blaze_own::SharedAlloc<'static>,
) -> Result<ExitCode, RenderError<'static>> {
    let shown = outcome.top_dirs.len() + outcome.top_results.len();
    let total = outcome.all_ranked.len();
    let is_truncated = total > shown;

    let mut spill_path_str: Option<String> = None;
    let should_spill = (!cli.no_spill && is_truncated) || cli.spill_path_override.is_some();
    if should_spill {
        let spill_target = match cli.spill_path_override {
            Some(ref custom) => PathBuf::from(custom.as_str()),
            None => {
                let fname = try_spill_filename(meta.query, meta.root_display, alloc)?;
                env::temp_dir().join(fname.as_str())
            }
        };
        let spill_meta = RenderMeta {
            color: ColorSupport::None,
            highlight_terms: &[],
            show_explain: false,
            ..meta
        };
        let spill_body = try_render_spill_file(outcome, stats, spill_meta, alloc)?;
        if let Err(e) = driver::write_index_atomic(&spill_target, spill_body.as_bytes()) {
            if cli.spill_path_override.is_some() {
                report(format_args!("failed to write spill file: {e}"));
                return Ok(ExitCode::FAILURE);
            }
            report(format_args!("warning: failed to write spill file: {e}"));
        } else {
            spill_path_str = Some(spill_target.display().to_string());
        }
    }
    let meta = RenderMeta { spill_path: spill_path_str.as_deref(), ..meta };
    let mut out = io::stdout().lock();
    if cli.explain && cli.format == OutputFormat::Pretty {
        let plan = compiled.try_format_explain(alloc)?;
        if let Err(e) = writeln!(out, "{}", plan.as_str()) {
            return Ok(stdout_status(Err(e)));
        }
    }
    let rendered = try_render_output(outcome, stats, cli.format, meta, alloc)?;
    Ok(stdout_status(out.write_all(rendered.as_bytes())))
}

struct BgLockGuard {
    lock_path: PathBuf,
    my_pid: u32,
    handoff_pid: Option<u32>,
}

impl Drop for BgLockGuard {
    fn drop(&mut self) {
        release_refresh_lock_if_owned(&self.lock_path, self.my_pid, self.handoff_pid);
    }
}

fn run_index_only(
    cli: &CliArgs<'_>,
    canonical_root: &Path,
    root_hash: [u8; 32],
    index_path: &Path,
    t0: Instant,
    alloc: blaze_own::SharedAlloc<'static>,
) -> ExitCode {
    let _bg_lock_guard = env::var_os(ENV_DETACHED_REFRESH).map(|_| BgLockGuard {
        lock_path: refresh_lock_path(index_path),
        my_pid: std::process::id(),
        handoff_pid: env::var(ENV_LOCK_HANDOFF_PID).ok().and_then(|v| v.parse::<u32>().ok()),
    });
    let walk_cfg = WalkConfig {
        max_depth: cli.max_depth,
        max_files: cli.max_files,
        max_dirs: cli.max_dirs,
        max_file_size: cli.max_file_size,
        timeout_ms: if cli.timeout_ms == 30_000 { 120_000 } else { cli.timeout_ms },
        threads: cli.threads,
        names_only: false,
        content_only: false,
        include_hidden: cli.include_hidden,
        no_ignore: cli.no_ignore,
        gpu_filter: false,
    };

    let build = |action| {
        parallel_walk_and_build_index(
            canonical_root,
            root_hash,
            None,
            cli.max_depth,
            walk_cfg,
            index_path,
            alloc,
        )
        .map(|(_, _, stats)| (action, stats))
    };
    let result = if !cli.reindex && index_path.exists() {
        let raw_storage = match map_index_storage(index_path) {
            Ok(res) => res,
            Err(e) => {
                report(format_args!("{e} (re-run with --reindex)"));
                return ExitCode::FAILURE;
            }
        };
        // Incremental refresh reads ALL postings, so verify ALL chunks in parallel up front.
        match open_index_parallel(&raw_storage, Some(root_hash), cli.threads, true) {
            Ok(view) => {
                let hdr = view.header();
                let same_cfg = hdr.config.include_hidden == cli.include_hidden
                    && hdr.config.no_ignore == cli.no_ignore
                    && hdr.config.max_depth == cli.max_depth
                    && hdr.config.max_file_size == cli.max_file_size;
                if same_cfg {
                    incremental_refresh_index(canonical_root, &view, walk_cfg, index_path, alloc)
                        .map(|(_, stats)| ("refreshed", stats))
                } else {
                    build("rebuilt")
                }
            }
            Err(IndexError::UnsupportedVersion { found, expected }) => {
                report(format_args!(
                    "{}: index version {found} != {expected}; rebuilding index",
                    index_path.display()
                ));
                build("rebuilt")
            }
            Err(err) => {
                report(format_args!(
                    "{}: {err} (re-run with --reindex to rebuild)",
                    index_path.display()
                ));
                return ExitCode::FAILURE;
            }
        }
    } else {
        build(if cli.reindex { "rebuilt" } else { "built" })
    };
    let (action, stats): (&str, IndexBuildStats) = match result {
        Ok(res) => res,
        Err(msg) => {
            report(format_args!("{msg}"));
            return ExitCode::FAILURE;
        }
    };

    if let Some(reason) = stats.hit_limit {
        report(format_args!("{}: incomplete walk, index not published: {reason}", index_path.display()));
        return ExitCode::FAILURE;
    }
    let elapsed_ms = u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);
    fn mib(bytes: u64) -> f64 {
        let [a, b, c, d, e, f, g, h] = bytes.to_le_bytes();
        let lo = u32::from_le_bytes([a, b, c, d]);
        let hi = u32::from_le_bytes([e, f, g, h]);
        f64::from(hi) * 4096.0 + f64::from(lo) / 1_048_576.0
    }
    let size_mib = mib(u64::try_from(stats.index_bytes).unwrap_or(u64::MAX));
    let read_mib = mib(stats.bytes_read);
    let mut out = io::stdout().lock();
    let summary = writeln!(
        out,
        "bfind index {action}: {}\n  root:      {}\n  dirs:      {}\n  files:     {} ({} content-indexed, {} always-scan)\n  trigrams:  {}\n  size:      {:.2} MiB ({} bytes)\n  delta:     {} unchanged, {} reindexed, {} removed ({} read, {:.2} MiB)\n  elapsed:   {} ms",
        index_path.display(),
        canonical_root.display(),
        stats.dirs_indexed,
        stats.files_indexed,
        stats.content_files_indexed,
        stats.always_scan_files,
        stats.trigrams_count,
        size_mib,
        stats.index_bytes,
        stats.unchanged_reused,
        stats.changed_reindexed,
        stats.deleted_removed,
        stats.files_read,
        read_mib,
        elapsed_ms,
    );
    stdout_status(summary)
}

fn resolve_index_path(
    cli: &CliArgs<'_>,
    root_hash: &[u8; 32],
    alloc: blaze_own::SharedAlloc<'static>,
) -> Result<PathBuf, IndexError> {
    if let Some(ref custom) = cli.index_path {
        return Ok(expand_tilde(custom.as_str()));
    }
    let fname = try_index_filename_for_hash(root_hash, alloc)?;
    Ok(cache_dir().join(fname.as_str()))
}

fn cache_dir() -> PathBuf {
    match env::var_os("HOME") {
        Some(home) if !home.is_empty() => Path::new(&home).join(".cache").join("bfind"),
        Some(_) | None => env::temp_dir().join("bfind-cache"),
    }
}

fn expand_tilde(raw: &str) -> PathBuf {
    if raw == "~" {
        if let Some(home) = env::var_os("HOME").filter(|home| !home.is_empty()) {
            return PathBuf::from(home);
        }
    } else if let Some(rest) = raw.strip_prefix("~/") {
        if let Some(home) = env::var_os("HOME").filter(|home| !home.is_empty()) {
            return Path::new(&home).join(rest.trim_start_matches('/'));
        }
    }
    PathBuf::from(raw)
}

fn resolve_signals_path(custom: Option<&str>) -> PathBuf {
    if let Some(p) = custom {
        return expand_tilde(p);
    }
    if let Some(env_p) = env::var_os("BFIND_SIGNALS_PATH") {
        if !env_p.is_empty() {
            return match env_p.to_str() {
                Some(path) => expand_tilde(path),
                None => PathBuf::from(env_p),
            };
        }
    }
    cache_dir().join("signals.bsg1")
}

fn canonicalize_target_path(raw: &str) -> io::Result<String> {
    let p = expand_tilde(raw);
    let abs = match fs::canonicalize(&p) {
        Ok(canon) => canon,
        // A signal may refer to a file that has since been removed.
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            if p.is_absolute() { p } else { env::current_dir()?.join(p) }
        }
        Err(err) => return Err(err),
    };
    let text = abs.to_str().ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, "canonical target is not UTF-8")
    })?;
    Ok(if text == "/" { text } else { text.trim_end_matches('/') }.to_owned())
}

fn write_signal_ack(
    meta: SignalAckMeta<'_>,
    format: OutputFormat,
    alloc: blaze_own::SharedAlloc<'static>,
) -> ExitCode {
    match try_format_signal_ack(meta, format, alloc) {
        Ok(ack) => stdout_status(io::stdout().write_all(ack.as_bytes())),
        Err(error) => {
            report(format_args!("signal recorded but confirmation failed: {error}"));
            ExitCode::FAILURE
        }
    }
}

fn run_vote_command(vote: &VoteArgs<'_>, alloc: blaze_own::SharedAlloc<'static>) -> ExitCode {
    let signals_path = resolve_signals_path(vote.signals_path.as_ref().map(|s| s.as_str()));
    let canon_target = match canonicalize_target_path(vote.path.as_str()) {
        Ok(path) => path,
        Err(err) => {
            report(format_args!("cannot resolve vote target: {err}"));
            return ExitCode::FAILURE;
        }
    };
    let doc_id = doc_id_for_path(&canon_target);
    let ts_ms = now_unix_ms();
    let q_sig = query_signature(vote.query.as_str());
    let total_events = match update_signal_ledger(&signals_path, alloc, |ledger| {
        ledger.record_vote(ts_ms, vote.actor, vote.query.as_str(), doc_id, vote.up);
    }) {
        Ok(n) => n,
        Err(msg) => {
            report(format_args!("{msg}"));
            return ExitCode::FAILURE;
        }
    };
    let ledger_display = signals_path.display().to_string();
    write_signal_ack(
        SignalAckMeta {
            action: "vote",
            actor: vote.actor,
            kind: if vote.up { EventKind::VoteUp } else { EventKind::VoteDown },
            path: &canon_target,
            doc_id,
            query: Some(vote.query.as_str()),
            query_sig: Some(q_sig),
            ledger_path: &ledger_display,
            total_events,
        },
        vote.format,
        alloc,
    )
}

fn run_signal_command(sig: &SignalArgs<'_>, alloc: blaze_own::SharedAlloc<'static>) -> ExitCode {
    let signals_path = resolve_signals_path(sig.signals_path.as_ref().map(|s| s.as_str()));
    let canon_target = match canonicalize_target_path(sig.path.as_str()) {
        Ok(path) => path,
        Err(err) => {
            report(format_args!("cannot resolve signal target: {err}"));
            return ExitCode::FAILURE;
        }
    };
    let doc_id = doc_id_for_path(&canon_target);
    let ts_ms = now_unix_ms();
    let q_sig = sig
        .query
        .as_ref()
        .map(|q| query_signature(q.as_str()))
        .filter(|&s| s != 0);
    let total_events = match update_signal_ledger(&signals_path, alloc, |ledger| {
        ledger.record_event(SignalEvent {
            ts_ms,
            actor: sig.actor,
            kind: sig.kind,
            doc_id,
            query_sig: q_sig,
        });
    }) {
        Ok(n) => n,
        Err(msg) => {
            report(format_args!("{msg}"));
            return ExitCode::FAILURE;
        }
    };
    let ledger_display = signals_path.display().to_string();
    write_signal_ack(
        SignalAckMeta {
            action: sig.action,
            actor: sig.actor,
            kind: sig.kind,
            path: &canon_target,
            doc_id,
            query: sig.query.as_ref().map(|q| q.as_str()),
            query_sig: q_sig,
            ledger_path: &ledger_display,
            total_events,
        },
        sig.format,
        alloc,
    )
}

fn run_multi_branch_search(
    cli: &CliArgs<'_>,
    compiled: &CompiledQuery<'static>,
    root_path: &Path,
    canonical_root: &Path,
    root_hash: [u8; 32],
    index_path: &Path,
    walk_cfg: WalkConfig,
    max_content_candidates: usize,
    rank_cfg: RankConfig,
    rank_signals: &RankSignals<'_>,
    navboost_doc_ids: &[DocId],
    t0: Instant,
    alloc: blaze_own::SharedAlloc<'static>,
) -> ExitCode {
    let mut index_freshness = IndexFreshness::Unindexed;
    let mut total_stats = CorpusStats::default();
    let branch_rank_cfg = RankConfig {
        display_limit: usize::MAX,
        max_top_dirs: 20,
        max_per_prefix_stem: u32::MAX,
        max_per_exact_stem: u32::MAX,
        max_per_project: u32::MAX,
        now_secs: rank_cfg.now_secs,
    };

    let mut branch_outcomes: Vec<(f32, bfind::rank::SearchOutcome<'static>)> =
        Vec::with_capacity(compiled.branches.len().min(4096));

    // Open & verify the index ONCE across all branches when available; never swallow verification
    // or mapping failures by silently falling back to an unindexed walk (`no-fallback`).
    let mapped_storage = if !cli.no_index && !cli.reindex && index_path.exists() {
        match map_index_storage(index_path) {
            Ok(st) => Some(st),
            Err(e) => {
                report(format_args!("{e} (re-run with --reindex)"));
                return ExitCode::FAILURE;
            }
        }
    } else {
        None
    };
    let index_view = match mapped_storage.as_ref() {
        Some(st) => match open_index_parallel(st, Some(root_hash), cli.threads, cli.verify_full) {
            Ok(v) => Some(v),
            Err(e) => {
                report(format_args!(
                    "{}: index verification failed: {e} (re-run with --reindex)",
                    index_path.display()
                ));
                return ExitCode::FAILURE;
            }
        },
        None => None,
    };

    let use_view = index_view.as_ref().filter(|view| compatible_index(view, walk_cfg));
    if use_view.is_some() {
        index_freshness = IndexFreshness::Fresh;
    }

    for branch in compiled.branches.iter() {
        let mut walk_cfg = walk_cfg;
        if let Some(depth) = branch.compiled.legacy.inline_max_depth {
            walk_cfg.max_depth = walk_cfg.max_depth.min(depth);
        }
        let (mut cands, st) = if let Some(view) = use_view {
            match search_with_index(
                canonical_root,
                view,
                &branch.compiled,
                walk_cfg,
                max_content_candidates,
                alloc,
            ) {
                Ok((c, s, _)) => (c, s),
                Err(msg) => {
                    report(format_args!("{msg}"));
                    return ExitCode::FAILURE;
                }
            }
        } else {
            match parallel_walk(canonical_root, &branch.compiled, walk_cfg, alloc) {
                Ok(res) => res,
                Err(msg) => {
                    report(format_args!("{msg}"));
                    return ExitCode::FAILURE;
                }
            }
        };

        if let Err(msg) = inject_navboost_candidates(
            canonical_root,
            rank_signals.root_prefix,
            navboost_doc_ids,
            &branch.compiled,
            use_view,
            walk_cfg,
            &mut cands,
            alloc,
        ) {
            report(format_args!("{msg}"));
            return ExitCode::FAILURE;
        }

        // Preserve accurate corpus scan counts (max across branches rather than N-times sum!).
        total_stats.total_dirs_scanned = total_stats.total_dirs_scanned.max(st.total_dirs_scanned);
        total_stats.total_files_scanned = total_stats.total_files_scanned.max(st.total_files_scanned);
        total_stats.total_files_read = total_stats.total_files_read.saturating_add(st.total_files_read);
        total_stats.total_bytes_read = total_stats.total_bytes_read.saturating_add(st.total_bytes_read);
        if total_stats.hit_limit.is_none() {
            total_stats.hit_limit = st.hit_limit;
        }

        let b_out = match rank_and_diversify(cands, &st, &branch.compiled.legacy, branch_rank_cfg, alloc) {
            Ok(outcome) => outcome,
            Err(e) => {
                report(format_args!("cannot rank query branch: {e}"));
                return ExitCode::FAILURE;
            }
        };
        branch_outcomes.push((branch.weight, b_out));
    }

    let mut outcome = match fuse_branches_rrf(
        branch_outcomes.as_slice(),
        compiled.rrf_k,
        rank_signals,
        rank_cfg,
        alloc,
    ) {
        Ok(outcome) => outcome,
        Err(e) => {
            report(format_args!("cannot fuse query branches: {e}"));
            return ExitCode::FAILURE;
        }
    };

    if !cli.names_only {
        for branch in compiled.branches.iter() {
            populate_winner_snippets(
                canonical_root,
                &branch.compiled.legacy,
                &mut outcome,
                20,
                cli.max_file_size,
                alloc,
            );
        }
    }

    let elapsed_ms = u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);
    let root_display = root_path.display().to_string();
    let query_label = compiled.display_query.as_str();
    let color = resolve_color_support(cli.color);

    let mut highlight_terms: Vec<&str> = Vec::new();
    for b in compiled.branches.iter() {
        for t in b.compiled.legacy.terms.iter() {
            let s = if b.compiled.legacy.case_sensitive {
                t.raw.as_str()
            } else {
                t.lower.as_str()
            };
            if !s.is_empty() && !highlight_terms.contains(&s) {
                highlight_terms.push(s);
            }
        }
    }

    let meta = RenderMeta {
        query: query_label,
        root_display: &root_display,
        elapsed_ms,
        color,
        spill_path: None,
        highlight_terms: highlight_terms.as_slice(),
        case_sensitive: compiled.legacy.case_sensitive,
        index_freshness,
        show_explain: cli.explain,
    };

    write_search_output(cli, compiled, &outcome, &total_stats, meta, alloc).unwrap_or_else(output_failure)
}

/// Resolves terminal color capability (`TrueColor` vs `Ansi16` vs `None`) from CLI mode + env.
fn resolve_color_support(mode: ColorMode) -> ColorSupport {
    let colorterm = env::var("COLORTERM").ok();
    let term_program = env::var("TERM_PROGRAM").ok();
    let term = env::var("TERM").ok();
    let has_truecolor_hint = env::var_os("GHOSTTY_RESOURCES_DIR").is_some()
        || env::var_os("KITTY_WINDOW_ID").is_some()
        || env::var_os("WT_SESSION").is_some()
        || env::var_os("ITERM_SESSION_ID").is_some()
        || env::var_os("WEZTERM_EXECUTABLE").is_some();
    match mode {
        ColorMode::Never => ColorSupport::None,
        ColorMode::Always => {
            if colorterm.as_deref().is_some_and(|v| v.eq_ignore_ascii_case("ansi16"))
                || term_program.as_deref().is_some_and(|v| v.eq_ignore_ascii_case("apple_terminal"))
            {
                ColorSupport::Ansi16
            } else {
                ColorSupport::TrueColor
            }
        }
        ColorMode::Auto => ColorSupport::detect(
            io::stdout().is_terminal(),
            env::var_os("NO_COLOR").is_some(),
            colorterm.as_deref(),
            term_program.as_deref(),
            term.as_deref(),
            has_truecolor_hint,
        ),
    }
}
