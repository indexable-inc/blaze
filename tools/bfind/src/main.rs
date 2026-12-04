//! Thin CLI entry point for `bfind`.
//!
//! All query parsing (`bfind-expr`), multimodal extraction (`bfind-extract`), GPU compute kernels
//! (`bfind-gpu`), tokenization, NEON/SSE2 SIMD scanning, persistent per-chunk Merkle-verified
//! trigram + directory indexing (`BFX1` v3), BM25F + MMR ranking, and output formatting live in
//! the `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]` `bfind` library core.
//! `driver.rs` handles parallel `getattrlistbulk`/`getdents64` + `pread` over `blaze-sys`, and
//! this file handles only argv, index lifecycle routing, stdout/stderr, and overflow spill writing.

mod driver;

use std::env;
use std::fs;
use std::io::{self, IsTerminal as _, Write as _};
use std::os::unix::ffi::OsStrExt as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use bfind::cli_spec::{CliArgs, CliOutcome, ColorMode, SignalArgs, VoteArgs, parse_args};
use bfind::expr_bridge::CompiledQuery;
use bfind::format::{
    ColorSupport, IndexFreshness, OutputFormat, RenderMeta, render_output, render_spill_file,
    spill_filename,
};
use bfind::gpu_search::{emit_all_msl_text, format_gpu_info};
use bfind::index::{IndexError, IndexView, hash_root_path, index_filename_for_hash};
use bfind::rank::{
    CorpusStats, RankConfig, RankSignals, fuse_branches_rrf, rank_and_diversify,
    rank_and_diversify_with_signals,
};
use bfind::signals::{
    DocId, EventKind, SignalAckMeta, SignalEvent, SignalLedger, collect_positive_navboost_docs,
    doc_id_for_path, format_signal_ack, query_signature,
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

fn main() -> ExitCode {
    let alloc = process_alloc();
    let owned_args: Vec<String> = env::args().skip(1).collect();
    let arg_refs: Vec<&str> = owned_args.iter().map(String::as_str).collect();

    let cli = match parse_args(&arg_refs, alloc) {
        Ok(CliOutcome::Help(text)) => {
            let _ = io::stdout().write_all(text.as_bytes());
            return ExitCode::SUCCESS;
        }
        Ok(CliOutcome::Version(ver)) => {
            let _ = writeln!(io::stdout(), "{ver}");
            return ExitCode::SUCCESS;
        }
        Ok(CliOutcome::Vote(vote)) => {
            return run_vote_command(&vote, alloc);
        }
        Ok(CliOutcome::Signal(sig)) => {
            return run_signal_command(&sig, alloc);
        }
        Ok(CliOutcome::Run(args)) => args,
        Err(err) => {
            let _ = writeln!(io::stderr(), "bfind: {}", err.message.as_str());
            return ExitCode::from(2);
        }
    };

    if cli.emit_msl {
        let msl = emit_all_msl_text(alloc);
        let _ = io::stdout().write_all(msl.as_bytes());
        return ExitCode::SUCCESS;
    }

    if cli.gpu_info {
        let info = format_gpu_info(alloc);
        let _ = io::stdout().write_all(info.as_bytes());
        return ExitCode::SUCCESS;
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
                let _ = writeln!(io::stderr(), "bfind: {}", err.message.as_str());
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
            let text = cq.format_explain(alloc);
            let _ = io::stdout().write_all(text.as_bytes());
            return ExitCode::SUCCESS;
        }
    }

    let root_path: PathBuf = match cli.root {
        Some(ref r) => expand_tilde(r.as_str()),
        None => match env::current_dir() {
            Ok(p) => p,
            Err(e) => {
                let _ = writeln!(io::stderr(), "bfind: cannot read current directory: {e}");
                return ExitCode::FAILURE;
            }
        },
    };

    if !root_path.is_dir() {
        let _ = writeln!(io::stderr(), "bfind: {}: not a directory", root_path.display());
        return ExitCode::FAILURE;
    }

    let canonical_root = fs::canonicalize(&root_path).unwrap_or_else(|_| root_path.clone());
    let root_hash = hash_root_path(canonical_root.as_os_str().as_bytes());
    let index_path = resolve_index_path(&cli, &root_hash, alloc);

    if cli.index_only {
        return run_index_only(&cli, &canonical_root, root_hash, &index_path, t0, alloc);
    }

    let compiled = compiled_opt.expect("compiled query present when not --index-only");
    if compiled.is_empty() {
        let _ = writeln!(io::stderr(), "bfind: empty query (run `bfind --help`)");
        return ExitCode::from(2);
    }

    // Load and BLAKE3-verify persistent `BSG1` behavioral signal ledger (frecency + Navboost votes).
    // Never silently swallow corruption (rule 3: fail loudly naming path and error).
    let signals_path = resolve_signals_path(cli.signals_path.as_ref().map(|s| s.as_str()));
    let ledger_opt = match load_signal_ledger(&signals_path, alloc) {
        Ok(opt) => opt,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "bfind: {msg}");
            return ExitCode::FAILURE;
        }
    };
    let now_secs = now_unix_secs();
    let now_ms = now_unix_ms();
    let root_prefix = canonical_root.to_string_lossy().into_owned();
    let query_sigs = compiled.query_signatures(alloc);
    let navboost_doc_ids = match ledger_opt.as_ref() {
        Some(ledger) => collect_positive_navboost_docs(ledger, query_sigs.as_slice(), now_ms, alloc),
        None => blaze_own::Vec::new_in(alloc),
    };

    let query = &compiled.legacy;
    let query_max_depth = query.inline_max_depth.unwrap_or(cli.max_depth);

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

    let cochange_owned = extract_git_cochange_groups(&canonical_root, &root_prefix);
    let cochange_slices: Vec<&[DocId]> = cochange_owned.iter().map(Vec::as_slice).collect();
    let rank_signals = RankSignals {
        ledger: ledger_opt.as_ref(),
        query_sigs: query_sigs.as_slice(),
        root_prefix: &root_prefix,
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
            navboost_doc_ids.as_slice(),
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

    // Dedicated `similar:<path>` perceptual visual similarity path over `bfind-gpu`!
    let (mut candidates, stats) = if let Some(ref target_img) = compiled.similar_target {
        if !cli.no_index && index_path.exists() {
            let storage = match map_index_storage(&index_path) {
                Ok(st) => st,
                Err(e) => {
                    let _ = writeln!(io::stderr(), "bfind: {e} (re-run with --reindex)");
                    return ExitCode::FAILURE;
                }
            };
            let view = match open_index_parallel(&storage, Some(root_hash), cli.threads, cli.verify_full) {
                Ok(v) => v,
                Err(e) => {
                    let _ = writeln!(
                        io::stderr(),
                        "bfind: {}: index verification failed: {e} (re-run with --reindex)",
                        index_path.display()
                    );
                    return ExitCode::FAILURE;
                }
            };
            index_freshness = IndexFreshness::Fresh;
            match search_similar_images(
                &canonical_root,
                target_img.as_str(),
                &compiled,
                Some(&view),
                walk_cfg,
                alloc,
            ) {
                Ok(res) => res,
                Err(msg) => {
                    let _ = writeln!(io::stderr(), "bfind: {msg}");
                    return ExitCode::FAILURE;
                }
            }
        } else {
            match search_similar_images(&canonical_root, target_img.as_str(), &compiled, None, walk_cfg, alloc) {
                Ok(res) => res,
                Err(msg) => {
                    let _ = writeln!(io::stderr(), "bfind: {msg}");
                    return ExitCode::FAILURE;
                }
            }
        }
    } else if cli.no_index {
        match parallel_walk(&root_path, &compiled, walk_cfg, alloc) {
            Ok(res) => res,
            Err(msg) => {
                let _ = writeln!(io::stderr(), "bfind: {msg}");
                return ExitCode::FAILURE;
            }
        }
    } else if cli.reindex {
        index_freshness = IndexFreshness::ColdBuilt;
        match parallel_walk_and_build_index(
            &canonical_root,
            root_hash,
            Some(&compiled),
            query_max_depth,
            build_cfg,
            &index_path,
            alloc,
        ) {
            Ok((cands, st, _)) => (cands, st),
            Err(msg) => {
                let _ = writeln!(io::stderr(), "bfind: {msg}");
                return ExitCode::FAILURE;
            }
        }
    } else if index_path.exists() {
        let t_read_idx = Instant::now();
        let raw_storage = match map_index_storage(&index_path) {
            Ok(res) => res,
            Err(e) => {
                let _ = writeln!(io::stderr(), "bfind: {e} (re-run with --reindex)");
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
                let compatible = hdr.config.include_hidden == cli.include_hidden
                    && hdr.config.no_ignore == cli.no_ignore
                    && cli.max_file_size <= hdr.config.max_file_size
                    && query_max_depth <= hdr.config.max_depth;
                if !compatible {
                    let _ = writeln!(
                        io::stderr(),
                        "bfind: note: cached index flags differ from request; running direct walk"
                    );
                    match parallel_walk(&root_path, &compiled, walk_cfg, alloc) {
                        Ok(res) => res,
                        Err(msg) => {
                            let _ = writeln!(io::stderr(), "bfind: {msg}");
                            return ExitCode::FAILURE;
                        }
                    }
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
                            let _ = writeln!(
                                io::stderr(),
                                "bfind: {}: {err} (re-run with --reindex to rebuild)",
                                index_path.display()
                            );
                            return ExitCode::FAILURE;
                        }
                        let refresh_cfg = WalkConfig {
                            max_depth: hdr.config.max_depth,
                            max_file_size: hdr.config.max_file_size,
                            include_hidden: hdr.config.include_hidden,
                            no_ignore: hdr.config.no_ignore,
                            ..walk_cfg
                        };
                        match incremental_refresh_index(
                            &canonical_root,
                            &view,
                            refresh_cfg,
                            &index_path,
                            alloc,
                        ) {
                            Ok((fresh_bytes, _)) => {
                                refresh_us = elapsed_us(t_ref);
                                index_freshness = IndexFreshness::Fresh;
                                match IndexView::open_lazy(fresh_bytes.as_slice(), Some(root_hash)) {
                                    Ok(fresh_view) => match search_with_index(
                                        &canonical_root,
                                        &fresh_view,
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
                                            let _ = writeln!(io::stderr(), "bfind: {msg}");
                                            return ExitCode::FAILURE;
                                        }
                                    },
                                    Err(err) => {
                                        let _ = writeln!(
                                            io::stderr(),
                                            "bfind: {}: freshly written index failed verification: {err}",
                                            index_path.display()
                                        );
                                        return ExitCode::FAILURE;
                                    }
                                }
                            }
                            Err(msg) => {
                                let _ = writeln!(io::stderr(), "bfind: {msg}");
                                return ExitCode::FAILURE;
                            }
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
                                let _ = writeln!(io::stderr(), "bfind: {msg}");
                                return ExitCode::FAILURE;
                            }
                        };

                        if age_secs >= auto_ttl {
                            if cli.no_refresh {
                                index_freshness = IndexFreshness::Cached;
                            } else {
                                let bg = spawn_detached_refresh(
                                    &index_path,
                                    &canonical_root,
                                    cli.index_path.as_ref().map(|s| s.as_str()),
                                    hdr.config,
                                    cli.threads,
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
                        res
                    }
                }
            }
            Err(IndexError::UnsupportedVersion { found, expected }) => {
                index_freshness = IndexFreshness::ColdBuilt;
                let _ = writeln!(
                    io::stderr(),
                    "bfind: {}: index version {found} != {expected}; rebuilding index",
                    index_path.display()
                );
                match parallel_walk_and_build_index(
                    &canonical_root,
                    root_hash,
                    Some(&compiled),
                    query_max_depth,
                    build_cfg,
                    &index_path,
                    alloc,
                ) {
                    Ok((cands, st, _)) => (cands, st),
                    Err(msg) => {
                        let _ = writeln!(io::stderr(), "bfind: {msg}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            Err(err) => {
                let _ = writeln!(
                    io::stderr(),
                    "bfind: {}: {err} (re-run with --reindex to rebuild)",
                    index_path.display()
                );
                return ExitCode::FAILURE;
            }
        }
    } else if cli.names_only {
        match parallel_walk(&root_path, &compiled, walk_cfg, alloc) {
            Ok(res) => res,
            Err(msg) => {
                let _ = writeln!(io::stderr(), "bfind: {msg}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        index_freshness = IndexFreshness::ColdBuilt;
        match parallel_walk_and_build_index(
            &canonical_root,
            root_hash,
            Some(&compiled),
            query_max_depth,
            build_cfg,
            &index_path,
            alloc,
        ) {
            Ok((cands, st, _)) => (cands, st),
            Err(msg) => {
                let _ = writeln!(io::stderr(), "bfind: {msg}");
                return ExitCode::FAILURE;
            }
        }
    };

    // Inject any OOV Navboost-voted document not already returned by lexical search (0 cost if empty!).
    if !navboost_doc_ids.is_empty() {
        if !cli.no_index && index_path.exists() {
            let storage = match map_index_storage(&index_path) {
                Ok(st) => st,
                Err(e) => {
                    let _ = writeln!(io::stderr(), "bfind: {e} (re-run with --reindex)");
                    return ExitCode::FAILURE;
                }
            };
            let view = match open_index_parallel(&storage, Some(root_hash), cli.threads, false) {
                Ok(v) => v,
                Err(e) => {
                    let _ = writeln!(
                        io::stderr(),
                        "bfind: {}: index verification failed: {e} (re-run with --reindex)",
                        index_path.display()
                    );
                    return ExitCode::FAILURE;
                }
            };
            inject_navboost_candidates(
                &canonical_root,
                &root_prefix,
                navboost_doc_ids.as_slice(),
                &compiled,
                Some(&view),
                walk_cfg,
                &mut candidates,
                alloc,
            );
        } else {
            inject_navboost_candidates(
                &canonical_root,
                &root_prefix,
                navboost_doc_ids.as_slice(),
                &compiled,
                None,
                walk_cfg,
                &mut candidates,
                alloc,
            );
        }
    }

    let t_rank = Instant::now();
    let mut outcome =
        rank_and_diversify_with_signals(candidates, &stats, query, &rank_signals, rank_cfg, alloc);
    let rank_us = elapsed_us(t_rank);
    // Lazily extract crisp line snippets ONLY for winning files lacking snippets (< 2 ms total!).
    let t_snip = Instant::now();
    if !cli.names_only && compiled.similar_target.is_none() {
        populate_winner_snippets(&canonical_root, query, &mut outcome, 30, cli.max_file_size, alloc);
    }
    let snippets_us = elapsed_us(t_snip);
    let elapsed_ms = t0.elapsed().as_millis() as u64;

    if env::var_os("BFIND_TIMING").is_some() {
        if let Some(pt) = phase_timings {
            let _ = writeln!(
                io::stderr(),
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
            );
        } else {
            let _ = writeln!(
                io::stderr(),
                "[bfind timing] total={}ms ({}) | rank={}us snippets={}us (bg_refresh_spawned={})",
                elapsed_ms,
                index_freshness.as_str(),
                rank_us,
                snippets_us,
                bg_refresh_spawned,
            );
        }
    }

    let root_display = root_path.display().to_string();
    let query_label = compiled.display_query.as_str();
    let shown = outcome.top_dirs.len() + outcome.top_results.len();
    let total = outcome.all_ranked.len();
    let is_truncated = total > shown;

    let mut spill_path_str: Option<String> = None;
    let should_spill = (!cli.no_spill && is_truncated) || cli.spill_path_override.is_some();
    if should_spill && total > 0 {
        let spill_target = match cli.spill_path_override {
            Some(ref custom) => PathBuf::from(custom.as_str()),
            None => {
                let fname = spill_filename(query_label, &root_display, alloc);
                env::temp_dir().join(fname.as_str())
            }
        };
        let spill_meta = RenderMeta {
            query: query_label,
            root_display: &root_display,
            elapsed_ms,
            color: ColorSupport::None,
            spill_path: None,
            highlight_terms: &[],
            case_sensitive: query.case_sensitive,
            index_freshness,
            show_explain: false,
        };
        let spill_body = render_spill_file(&outcome, &stats, spill_meta, alloc);
        if let Err(e) = write_spill_atomic(&spill_target, spill_body.as_bytes()) {
            let _ = writeln!(
                io::stderr(),
                "bfind: warning: failed to write spill file {}: {e}",
                spill_target.display()
            );
        } else {
            spill_path_str = Some(spill_target.display().to_string());
        }
    }

    let color = resolve_color_support(cli.color);

    // Collect positive query terms, phrases & literals for heat-graded crimson highlighting in `Pretty` mode.
    let mut highlight_terms: Vec<&str> =
        Vec::with_capacity(query.terms.len() + query.phrases.len() + compiled.positive.literals.len());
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
        spill_path: spill_path_str.as_deref(),
        highlight_terms: highlight_terms.as_slice(),
        case_sensitive: query.case_sensitive,
        index_freshness,
        show_explain: cli.explain,
    };

    let mut out = io::stdout().lock();
    if cli.explain && cli.format == OutputFormat::Pretty {
        let plan = compiled.format_explain(alloc);
        let _ = out.write_all(plan.as_bytes());
        let _ = out.write_all(b"\n");
    }
    let rendered = render_output(&outcome, &stats, cli.format, meta, alloc);
    if let Err(e) = out.write_all(rendered.as_bytes()) {
        if e.kind() != io::ErrorKind::BrokenPipe {
            let _ = writeln!(io::stderr(), "bfind: stdout write failed: {e}");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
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

    let (action, stats): (&str, IndexBuildStats) = if !cli.reindex && index_path.exists() {
        let raw_storage = match map_index_storage(index_path) {
            Ok(res) => res,
            Err(e) => {
                let _ = writeln!(io::stderr(), "bfind: {e} (re-run with --reindex)");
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
                    match incremental_refresh_index(canonical_root, &view, walk_cfg, index_path, alloc) {
                        Ok((_, st)) => ("refreshed", st),
                        Err(msg) => {
                            let _ = writeln!(io::stderr(), "bfind: {msg}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else {
                    match parallel_walk_and_build_index(
                        canonical_root,
                        root_hash,
                        None,
                        cli.max_depth,
                        walk_cfg,
                        index_path,
                        alloc,
                    ) {
                        Ok((_, _, st)) => ("rebuilt", st),
                        Err(msg) => {
                            let _ = writeln!(io::stderr(), "bfind: {msg}");
                            return ExitCode::FAILURE;
                        }
                    }
                }
            }
            Err(IndexError::UnsupportedVersion { found, expected }) => {
                let _ = writeln!(
                    io::stderr(),
                    "bfind: {}: index version {found} != {expected}; rebuilding index",
                    index_path.display()
                );
                match parallel_walk_and_build_index(
                    canonical_root,
                    root_hash,
                    None,
                    cli.max_depth,
                    walk_cfg,
                    index_path,
                    alloc,
                ) {
                    Ok((_, _, st)) => ("rebuilt", st),
                    Err(msg) => {
                        let _ = writeln!(io::stderr(), "bfind: {msg}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            Err(err) => {
                let _ = writeln!(
                    io::stderr(),
                    "bfind: {}: {err} (re-run with --reindex to rebuild)",
                    index_path.display()
                );
                return ExitCode::FAILURE;
            }
        }
    } else {
        match parallel_walk_and_build_index(
            canonical_root,
            root_hash,
            None,
            cli.max_depth,
            walk_cfg,
            index_path,
            alloc,
        ) {
            Ok((_, _, st)) => (if cli.reindex { "rebuilt" } else { "built" }, st),
            Err(msg) => {
                let _ = writeln!(io::stderr(), "bfind: {msg}");
                return ExitCode::FAILURE;
            }
        }
    };

    let elapsed_ms = t0.elapsed().as_millis() as u64;
    let size_mib = stats.index_bytes as f64 / (1024.0 * 1024.0);
    let read_mib = stats.bytes_read as f64 / (1024.0 * 1024.0);
    let mut out = io::stdout().lock();
    let _ = writeln!(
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
    if let Some(lim) = stats.hit_limit {
        let _ = writeln!(out, "  warning:   walk stopped at bound ({lim})");
    }
    ExitCode::SUCCESS
}

fn resolve_index_path(
    cli: &CliArgs<'_>,
    root_hash: &[u8; 32],
    alloc: blaze_own::SharedAlloc<'static>,
) -> PathBuf {
    if let Some(ref custom) = cli.index_path {
        return expand_tilde(custom.as_str());
    }
    let fname = index_filename_for_hash(root_hash, alloc);
    let base_dir = match env::var("HOME") {
        Ok(home) if !home.is_empty() => Path::new(&home).join(".cache").join("bfind"),
        _ => env::temp_dir().join("bfind-cache"),
    };
    base_dir.join(fname.as_str())
}

fn expand_tilde(raw: &str) -> PathBuf {
    if raw == "~" {
        if let Ok(home) = env::var("HOME") {
            return PathBuf::from(home);
        }
    } else if let Some(rest) = raw.strip_prefix("~/") {
        if let Ok(home) = env::var("HOME") {
            return Path::new(&home).join(rest);
        }
    }
    PathBuf::from(raw)
}

fn write_spill_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    fs::write(path, bytes)
}

fn resolve_signals_path(custom: Option<&str>) -> PathBuf {
    if let Some(p) = custom {
        return expand_tilde(p);
    }
    if let Ok(env_p) = env::var("BFIND_SIGNALS_PATH") {
        if !env_p.is_empty() {
            return expand_tilde(&env_p);
        }
    }
    let base_dir = match env::var("HOME") {
        Ok(home) if !home.is_empty() => Path::new(&home).join(".cache").join("bfind"),
        _ => env::temp_dir().join("bfind-cache"),
    };
    base_dir.join("signals.bsg1")
}

fn canonicalize_target_path(raw: &str) -> String {
    let p = expand_tilde(raw);
    if let Ok(canon) = fs::canonicalize(&p) {
        return canon.to_string_lossy().into_owned();
    }
    let abs = if p.is_absolute() {
        p
    } else {
        env::current_dir().map(|cwd| cwd.join(&p)).unwrap_or(p)
    };
    abs.to_string_lossy().trim_end_matches('/').to_owned()
}

fn run_vote_command(vote: &VoteArgs<'_>, alloc: blaze_own::SharedAlloc<'static>) -> ExitCode {
    let signals_path = resolve_signals_path(vote.signals_path.as_ref().map(|s| s.as_str()));
    let canon_target = canonicalize_target_path(vote.path.as_str());
    let doc_id = doc_id_for_path(&canon_target);
    let ts_ms = now_unix_ms();
    let q_sig = query_signature(vote.query.as_str());
    let total_events = match update_signal_ledger(&signals_path, alloc, |ledger| {
        ledger.record_vote(ts_ms, vote.actor, vote.query.as_str(), doc_id, vote.up);
    }) {
        Ok(n) => n,
        Err(msg) => {
            let _ = writeln!(io::stderr(), "bfind: {msg}");
            return ExitCode::FAILURE;
        }
    };
    let ledger_display = signals_path.display().to_string();
    let ack = format_signal_ack(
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
    );
    let _ = io::stdout().write_all(ack.as_bytes());
    ExitCode::SUCCESS
}

fn run_signal_command(sig: &SignalArgs<'_>, alloc: blaze_own::SharedAlloc<'static>) -> ExitCode {
    let signals_path = resolve_signals_path(sig.signals_path.as_ref().map(|s| s.as_str()));
    let canon_target = canonicalize_target_path(sig.path.as_str());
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
            let _ = writeln!(io::stderr(), "bfind: {msg}");
            return ExitCode::FAILURE;
        }
    };
    let ledger_display = signals_path.display().to_string();
    let ack = format_signal_ack(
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
    );
    let _ = io::stdout().write_all(ack.as_bytes());
    ExitCode::SUCCESS
}

#[allow(clippy::too_many_arguments)]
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
        Vec::with_capacity(compiled.branches.len());

    // Open & verify the index ONCE across all branches when available; never swallow verification
    // or mapping failures by silently falling back to an unindexed walk (`no-fallback`).
    let mapped_storage = if !cli.no_index && !cli.reindex && index_path.exists() {
        match map_index_storage(index_path) {
            Ok(st) => Some(st),
            Err(e) => {
                let _ = writeln!(io::stderr(), "bfind: {e} (re-run with --reindex)");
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
                let _ = writeln!(
                    io::stderr(),
                    "bfind: {}: index verification failed: {e} (re-run with --reindex)",
                    index_path.display()
                );
                return ExitCode::FAILURE;
            }
        },
        None => None,
    };

    let use_view = index_view.as_ref().filter(|view| {
        let hdr = view.header();
        hdr.config.include_hidden == cli.include_hidden
            && hdr.config.no_ignore == cli.no_ignore
            && cli.max_file_size <= hdr.config.max_file_size
            && walk_cfg.max_depth <= hdr.config.max_depth
    });
    if use_view.is_some() {
        index_freshness = IndexFreshness::Fresh;
    }

    for branch in compiled.branches.iter() {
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
                    let _ = writeln!(io::stderr(), "bfind: {msg}");
                    return ExitCode::FAILURE;
                }
            }
        } else {
            match parallel_walk(root_path, &branch.compiled, walk_cfg, alloc) {
                Ok(res) => res,
                Err(msg) => {
                    let _ = writeln!(io::stderr(), "bfind: {msg}");
                    return ExitCode::FAILURE;
                }
            }
        };

        if !navboost_doc_ids.is_empty() {
            inject_navboost_candidates(
                canonical_root,
                rank_signals.root_prefix,
                navboost_doc_ids,
                &branch.compiled,
                use_view,
                walk_cfg,
                &mut cands,
                alloc,
            );
        }

        // Preserve accurate corpus scan counts (max across branches rather than N-times sum!).
        total_stats.total_dirs_scanned = total_stats.total_dirs_scanned.max(st.total_dirs_scanned);
        total_stats.total_files_scanned = total_stats.total_files_scanned.max(st.total_files_scanned);
        total_stats.total_files_read += st.total_files_read;
        total_stats.total_bytes_read += st.total_bytes_read;
        if total_stats.hit_limit.is_none() {
            total_stats.hit_limit = st.hit_limit;
        }

        let b_out = rank_and_diversify(cands, &st, &branch.compiled.legacy, branch_rank_cfg, alloc);
        branch_outcomes.push((branch.weight, b_out));
    }

    let mut outcome = fuse_branches_rrf(
        branch_outcomes.as_slice(),
        compiled.rrf_k,
        rank_signals,
        rank_cfg,
        alloc,
    );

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

    let elapsed_ms = t0.elapsed().as_millis() as u64;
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

    let mut out = io::stdout().lock();
    if cli.explain && cli.format == OutputFormat::Pretty {
        let plan = compiled.format_explain(alloc);
        let _ = out.write_all(plan.as_bytes());
        let _ = out.write_all(b"\n");
    }
    let rendered = render_output(&outcome, &total_stats, cli.format, meta, alloc);
    if let Err(e) = out.write_all(rendered.as_bytes()) {
        if e.kind() != io::ErrorKind::BrokenPipe {
            let _ = writeln!(io::stderr(), "bfind: stdout write failed: {e}");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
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
