//! Native worktree driver over `blaze-git`'s sans-IO `worktree` module.
//!
//! - `bgit worktree add [repo] <path> <branch> [--from <rev>] [--track <branch>] [--vfs] [--no-auto-delete]`
//! - `bgit worktree list [repo]`
//! - `bgit worktree sync [repo] [--dry-run] [--force]`
//! - `bgit worktree watch [repo] [--interval-ms N]`
//! - `bgit worktree remove [repo] <path-or-branch> [--force]`
//! - Post-merge hook (`on_branch_merged`) called automatically by `bgit merge --write-commit`:
//!   auto-deletes the merged branch's worktree folder by default (if clean) and auto-merges
//!   downstream worktrees tracking the target branch!

use std::{
    fs,
    io::{self, Write},
    os::unix::fs::MetadataExt as _,
    path::Path,
    thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

use blaze_git::{
    ShortOid,
    guarded::{Scratch, Text},
    commit_graph::CommitGraph,
    merge::{MergeOpts, MergeStatus},
    objects::TreeIter,
    slab::SlabCompression,
    storage::{ObjectStore, RefStore, RefTarget, RefUpdate, Signature, encode_commit_into},
    worktree::{
        DiskFile, FsAction, WorktreeRecord, WorktreeSyncDecision, commit_tree_oid,
        decode_worktrees, encode_worktrees, evaluate_worktree_sync, plan_worktree_fs_update,
    },
};
use blaze_git_fetch::{Kind as ObjectKind, Oid};
use blaze_own::Alloc;
use bstd::cli::Matches;
use bstd::int::Int;

use crate::{
    IoStreams, WorktreeInfo,
    disk::{
        BgitDiskStore, apply_ref_updates_all, infect_repo_on_disk, mirror_overlay_objects_to_git,
        mirror_ref_to_git, open_or_infect, resolve_common_git_dir, sync_directory, tree_entry_name,
        valid_ref_name, worktree_target, write_file_atomic, write_file_atomic_mode,
    },
    error::{BgitError, FsOp, fs_err, remove_file_if_present},
    index_io::{write_blob_to_worktree, write_symlink_atomic},
    print_help, resolve_bgit_binary, resolve_path,
    vfs_driver::{cmd_unmount_path, spawn_background_mount},
};

const WORKTREES_FILE: &str = "worktrees.bgwt";
const MOST_WORKTREES: usize = 4_096;
const MAX_REGISTRY_BYTES: u64 = 64 << 20;
const MAX_BLOB_BYTES: u64 = 512 << 20;

// Registry roots are absolute host paths. Only their leading slash is special.
fn check_worktree_root(path: &Path) -> io::Result<()> {
    let raw = path.as_os_str().as_encoded_bytes();
    if !raw.strip_prefix(b"/").is_some_and(|rel| blaze_git::valid_entry_path(rel, 0o040000)) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput, format!("invalid worktree root {}", path.display()),
        ));
    }
    crate::check_dir(path).map_err(io::Error::other)
}

pub(crate) fn canonical_branch_ref(name: &str) -> String {
    if name.starts_with("refs/") { name.to_string() } else { format!("refs/heads/{name}") }
}

fn short_branch_name(ref_name: &str) -> &str {
    ref_name.strip_prefix("refs/heads/").unwrap_or(ref_name)
}

fn load_worktrees<'a>(
    bgit_dir: &Path,
    alloc: Alloc<'a>,
) -> io::Result<Scratch<'a, WorktreeRecord<'a>>> {
    let path = bgit_dir.join(WORKTREES_FILE);
    let bytes = match crate::read_bounded(&path, MAX_REGISTRY_BYTES) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Scratch::new_in(alloc)),
        Err(e) => return Err(fs_err(FsOp::ReadStateFile, &path)(e)),
    };
    let records = with alloc = alloc { decode_worktrees(&bytes, MOST_WORKTREES) }
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("bad worktrees.bgwt: {e}")))?;
    let store_root = fs::canonicalize(bgit_dir)?;
    for r in records.iter() {
        let root = Path::new(r.path.as_str());
        if !valid_ref_name(r.branch.as_str())
            || (!r.track_branch.is_empty() && !valid_ref_name(r.track_branch.as_str()))
            || !root.is_absolute()
            || store_root.starts_with(root)
            || root.starts_with(&store_root)
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "bad worktrees.bgwt ref or path"));
        }
        check_worktree_root(root)?;
    }
    Ok(records)
}

// Pop in manifest order. The guard owns any unvisited records if a filesystem call fails.
fn drain_records<'a>(
    mut records: Scratch<'a, WorktreeRecord<'a>>,
) -> impl Iterator<Item = WorktreeRecord<'a>> {
    records.reverse();
    std::iter::from_fn(move || records.pop())
}

fn save_worktrees<'a>(
    bgit_dir: &Path,
    records: &[WorktreeRecord<'a>],
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let buf = with alloc = alloc { encode_worktrees(records) }
        .map_err(|e| io::Error::other(format!("encode worktree registry: {e}")))?;
    if buf.len().widen_to::<u64>() > MAX_REGISTRY_BYTES {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "worktree registry too large"));
    }
    let path = bgit_dir.join(WORKTREES_FILE);
    write_file_atomic(&path, buf.as_slice()).map_err(fs_err(FsOp::WriteStateFile, &path))
}

/// Entry point for `bgit worktree` (alias `bgit wt`).
pub(crate) fn cmd_worktree<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    use_color: bool,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    match matches.command_path().get(2).copied() {
        None => {
            print_help(matches.active_command(), matches.command_path(), use_color, alloc, io.out)?;
            Ok(())
        }
        Some("add") => cmd_wt_add(matches, cwd, alloc, io),
        Some("list") => cmd_wt_list(matches, cwd, alloc, io),
        Some("sync") => cmd_wt_sync(matches, cwd, alloc, io),
        Some("watch") => cmd_wt_watch(matches, cwd, alloc, io),
        Some("remove") => cmd_wt_remove(matches, cwd, alloc, io),
        Some(other) => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("unknown worktree subcommand `{other}` (run `bgit worktree --help`)"),
        )),
    }
}

/// Returns registered bgit worktrees for `repo_root` if `.bgit/worktrees.bgwt` exists.
pub(crate) fn query_worktrees_in_repo<'a>(
    repo_root: &Path,
    alloc: Alloc<'a>,
) -> io::Result<Option<Vec<WorktreeInfo>>> {
    let bgit_dir = repo_root.join(".bgit");
    if !bgit_dir.join(WORKTREES_FILE).try_exists()? {
        return Ok(None);
    }
    let records = load_worktrees(&bgit_dir, alloc)?;
    let mut out = Vec::new();
    out.try_reserve_exact(records.len()).map_err(io::Error::other)?;
    for r in records.iter() {
        out.push(WorktreeInfo {
            path: r.path.as_str().to_string(),
            branch: short_branch_name(r.branch.as_str()).to_string(),
            track_branch: short_branch_name(r.track_branch.as_str()).to_string(),
            head_short: format!("{}", ShortOid::from_oid(r.head_commit, 7)),
            is_vfs: r.is_vfs,
            auto_delete_on_merge: r.auto_delete_on_merge,
        });
    }
    Ok(Some(out))
}

fn cmd_wt_add<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let from_rev = matches.opt("from");
    let track_rev = matches.opt("track");
    let use_vfs = matches.flag("vfs");
    let auto_delete = !matches.flag("no-auto-delete");

    let pos = matches.positionals();
    let (repo_dir, wt_path_raw, branch_arg) = match pos {
        [path, branch] => (cwd.to_path_buf(), resolve_path(cwd, path), *branch),
        [repo, path, branch] => (resolve_path(cwd, repo), resolve_path(cwd, path), *branch),
        [] | [_] | [_, _, _, _, ..] => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "usage: bgit worktree add [repo] <path> <branch> [--from <rev>] [--track <branch>] [--vfs]",
            ));
        }
    };

    crate::check_dir(&repo_dir).map_err(io::Error::other)?;
    let canon_repo = fs::canonicalize(&repo_dir)?;
    let mut store = open_or_infect(&canon_repo, alloc)?;

    // Determine default base & tracked branch (defaults to current symbolic HEAD branch).
    let head_branch = match store
        .read_head(alloc)
        .map_err(|e| io::Error::other(format!("{e}")))?
    {
        Some(RefTarget::Symbolic(sym)) => Some(sym.as_str().to_string()),
        Some(RefTarget::Direct(_)) | None => None,
    };

    let branch_ref = canonical_branch_ref(branch_arg);
    let mut track_ref = match track_rev {
        Some(t) => canonical_branch_ref(t),
        None => match from_rev {
            Some("HEAD" | "@") | None => head_branch.unwrap_or_default(),
            Some(f) if Oid::parse_hex(f.as_bytes()).is_some() => String::new(),
            Some(f) => canonical_branch_ref(f),
        },
    };

    let track_is_branch = valid_ref_name(&track_ref)
        && (track_ref.starts_with("refs/heads/") || track_ref.starts_with("refs/remotes/"));
    if !valid_ref_name(&branch_ref) || (track_rev.is_some() && !track_is_branch) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "invalid worktree branch or track ref"));
    }
    // A revision expression, tag or object ID can seed a branch without providing an upstream.
    let track_oid = if track_is_branch {
        store.resolve_ref(&track_ref)
            .map_err(|e| io::Error::other(format!("resolve tracked ref `{track_ref}`: {e}")))?
    } else {
        None
    };
    if track_rev.is_none() && track_oid.is_none() {
        track_ref.clear();
    }
    let existing = store.resolve_ref(&branch_ref)
        .map_err(|e| io::Error::other(format!("{e}")))?;
    // Validate explicit bases before creating the destination. Never reset an existing branch.
    let branch_oid = match (existing, from_rev) {
        (Some(oid), None) => oid,
        (Some(_), Some(_)) | (None, Some(_)) | (None, None) => {
            let base_rev = from_rev.unwrap_or("HEAD");
            let base_oid = store.resolve_commit(base_rev)
                .map_err(|e| io::Error::other(format!("resolve base `{base_rev}`: {e}")))?
                .ok_or_else(|| io::Error::new(
                    io::ErrorKind::NotFound, format!("base commit not found: {base_rev}"),
                ))?;
            existing.unwrap_or(base_oid)
        }
    };
    crate::net_driver::validate_clone_destination(&wt_path_raw)?;
    fs::create_dir_all(&wt_path_raw)?;
    let canon_wt = fs::canonicalize(&wt_path_raw)?;
    check_worktree_root(&canon_wt)?;

    if fs::read_dir(&canon_wt)?.next().transpose()?.is_some() {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            format!("worktree destination is not empty: {}", canon_wt.display()),
        ));
    }

    // Check for duplicate path or duplicate checked-out branch.
    let mut records = load_worktrees(&store.bgit_dir, alloc)?;
    if records.len() >= MOST_WORKTREES {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "worktree registry full"));
    }
    let wt_str = canon_wt.to_str().ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidInput, "worktree path must be UTF-8")
    })?;
    for r in records.iter() {
        if Path::new(r.path.as_str()) == canon_wt {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!("worktree already registered at {}", canon_wt.display()),
            ));
        }
        if r.branch.as_str() == branch_ref {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!(
                    "branch {} is already checked out in worktree {}",
                    short_branch_name(&branch_ref),
                    r.path.as_str()
                ),
            ));
        }
    }

    let base_commit = if existing.is_some() {
        // A tracked branch that does not exist yet bases the worktree on the branch itself.
        track_oid.unwrap_or(branch_oid)
    } else {
        apply_ref_updates_all(
            &mut store,
            &[RefUpdate {
                name: Text::from_str_in(&branch_ref, alloc),
                old: None,
                new: branch_oid,
            }],
            alloc,
        )?;
        store.flush()?;
        mirror_ref_to_git(&canon_repo, &branch_ref, branch_oid)?;
        branch_oid
    };

    let head_tree = commit_tree_oid(&store, branch_oid, alloc)
        .map_err(|e| io::Error::other(format!("{e}")))?;

    if use_vfs {
        spawn_background_mount(
            &canon_repo,
            &canon_wt,
            short_branch_name(&branch_ref),
            false,
            io.out,
        )?;
    } else {
        let count = checkout_tree_to_dir(&store, head_tree, &canon_wt, alloc)?;
        writeln!(
            io.out,
            "Created worktree {} on {} (tracks {}, {} files, auto-delete-on-merge={})",
            canon_wt.display(),
            short_branch_name(&branch_ref),
            if track_ref.is_empty() { "none" } else { short_branch_name(&track_ref) },
            count,
            auto_delete
        )?;
    }

    let name = canon_wt
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("worktree")
        .to_string();
    records.push_in(WorktreeRecord {
        name: Text::from_str_in(&name, alloc),
        path: Text::from_str_in(wt_str, alloc),
        branch: Text::from_str_in(&branch_ref, alloc),
        track_branch: Text::from_str_in(&track_ref, alloc),
        base_commit,
        head_commit: branch_oid,
        head_tree,
        is_vfs: use_vfs,
        auto_delete_on_merge: auto_delete,
    });
    save_worktrees(&store.bgit_dir, &records, alloc)?;
    // Install lightweight `.git/hooks/reference-transaction` hook so plain `git merge` / `git pull`
    // / `git commit` automatically updates tracking worktrees and deletes merged worktrees with
    // zero daemon and zero manual `sync`!
    install_git_worktree_hooks(&canon_repo)?;
    Ok(())
}

fn cmd_wt_list<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let repo_dir = resolve_path(cwd, matches.positional(0).unwrap_or("."));
    let store = open_or_infect(&repo_dir, alloc)?;
    let records = load_worktrees(&store.bgit_dir, alloc)?;
    if records.is_empty() {
        writeln!(io.out, "No registered bgit worktrees in {}", repo_dir.display())?;
        return Ok(());
    }
    for r in records.iter() {
        let mode = if r.is_vfs { "vfs" } else { "disk" };
        let del = if r.auto_delete_on_merge { "auto-delete" } else { "keep" };
        writeln!(
            io.out,
            "{}\t{}\t-> tracks {}\t({})\t[{mode}, {del}]",
            r.path.as_str(),
            short_branch_name(r.branch.as_str()),
            if r.track_branch.is_empty() { "none" } else { short_branch_name(r.track_branch.as_str()) },
            ShortOid::from_oid(r.head_commit, 7),
        )?;
    }
    Ok(())
}

fn cmd_wt_sync<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let repo_dir = resolve_path(cwd, matches.positional(0).unwrap_or("."));
    let dry_run = matches.flag("dry-run");
    let force = matches.flag("force");
    let from_hook = matches.flag("from-hook");
    sync_all_worktrees(&repo_dir, None, dry_run, force, from_hook, alloc, io)?;
    Ok(())
}

fn cmd_wt_watch<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let repo_dir = resolve_path(cwd, matches.positional(0).unwrap_or("."));
    let interval_ms = matches
        .opt_parse::<u64>("interval-ms")
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, format!("{e}")))?
        .unwrap_or(250)
        .clamp(50, 10_000);

    crate::check_dir(&repo_dir).map_err(io::Error::other)?;
    let canon_repo = fs::canonicalize(&repo_dir)?;
    writeln!(
        io.out,
        "Watching {} for tracked-branch updates (poll={}ms, auto-merge + auto-delete-on-merge active)...",
        canon_repo.display(),
        interval_ms
    )?;
    io.out.flush()?;

    let mut last_fp = ref_tree_fingerprint(&canon_repo, alloc)?;
    // Run an initial sync immediately on startup: a failure here stops the watch before it runs.
    sync_all_worktrees(&canon_repo, None, false, false, false, alloc, io)?;
    loop {
        thread::sleep(Duration::from_millis(interval_ms));
        let fp = ref_tree_fingerprint(&canon_repo, alloc)?;
        if fp != last_fp {
            // A long-running watch reports each failed round on stderr and keeps watching: the
            // next ref change retries that round with the new state, nothing is skipped silently.
            if let Err(e) = sync_all_worktrees(&canon_repo, None, false, false, true, alloc, io) {
                writeln!(io.err, "worktree watch sync error: {e}")?;
            }
            io.out.flush()?;
            last_fp = ref_tree_fingerprint(&canon_repo, alloc)?;
        }
    }
}

fn cmd_wt_remove<'a>(
    matches: &Matches<'_, Alloc<'a>>,
    cwd: &Path,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let force = matches.flag("force");
    let pos = matches.positionals();
    let (repo_dir, target) = match pos {
        [target] => (cwd.to_path_buf(), *target),
        [repo, target] => (resolve_path(cwd, repo), *target),
        [] | [_, _, _, ..] => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "usage: bgit worktree remove [repo] <path-or-branch> [--force]",
            ));
        }
    };

    let store = open_or_infect(&repo_dir, alloc)?;
    let records = load_worktrees(&store.bgit_dir, alloc)?;
    let target_canon = match fs::canonicalize(resolve_path(cwd, target)) {
        Ok(path) => Some(path),
        Err(e) if e.kind() == io::ErrorKind::NotFound || e.kind() == io::ErrorKind::NotADirectory => None,
        Err(e) => return Err(e),
    };
    let target_ref = canonical_branch_ref(target);

    let mut kept = Scratch::with_capacity_in(records.len(), alloc);
    let mut selected = None;
    for r in drain_records(records) {
        let matches_path = target_canon
            .as_ref()
            .is_some_and(|c| Path::new(r.path.as_str()) == c.as_path())
            || r.path.as_str() == target
            || r.name.as_str() == target;
        let matches_branch = r.branch.as_str() == target_ref || r.branch.as_str() == target;
        if matches_path || matches_branch {
            if selected.is_some() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("ambiguous worktree `{target}`, specify its full path"),
                ));
            }
            selected = Some(r);
        } else {
            kept.push_in(r);
        }
    }
    let Some(r) = selected else {
        return Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("no registered worktree matching `{target}`"),
        ));
    };
    remove_worktree_folder(&store, &r, force, alloc, io.out)?;
    save_worktrees(&store.bgit_dir, &kept, alloc)?;
    writeln!(
        io.out,
        "Removed worktree {} ({})",
        r.path.as_str(),
        short_branch_name(r.branch.as_str())
    )
}

/// Post-merge hook called automatically by `bgit merge --write-commit`:
/// 1. Auto-deletes any registered worktree for `merged_branch_ref` (unless `keep_worktree` or dirty).
/// 2. Auto-merges/syncs any other registered worktree tracking `into_branch_ref` (unless `no_sync`).
pub(crate) fn on_branch_merged<'a>(
    repo_dir: &Path,
    into_branch_ref: Option<&str>,
    merged_branch_ref: &str,
    keep_worktree: bool,
    no_sync: bool,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    let bgit_dir = repo_dir.join(".bgit");
    if !bgit_dir.join(WORKTREES_FILE).try_exists()? {
        return Ok(());
    }

    if !keep_worktree {
        let store = open_or_infect(repo_dir, alloc)?;
        let records = load_worktrees(&store.bgit_dir, alloc)?;
        let merged_canon = canonical_branch_ref(merged_branch_ref);
        let mut kept = Scratch::with_capacity_in(records.len(), alloc);
        let mut changed = false;

        for r in drain_records(records) {
            if r.auto_delete_on_merge && r.branch.as_str() == merged_canon {
                match remove_worktree_folder(&store, &r, false, alloc, io.out) {
                    Ok(()) => {
                        writeln!(
                            io.out,
                            "Auto-deleted merged worktree {} ({} merged into {})",
                            r.path.as_str(),
                            short_branch_name(r.branch.as_str()),
                            into_branch_ref.map_or("target", short_branch_name),
                        )?;
                        changed = true;
                    }
                    Err(e) => {
                        writeln!(
                            io.err,
                            "warning: kept merged worktree {} ({e})",
                            r.path.as_str()
                        )?;
                        kept.push_in(r);
                    }
                }
            } else {
                kept.push_in(r);
            }
        }
        if changed {
            save_worktrees(&store.bgit_dir, &kept, alloc)?;
        }
    }

    if !no_sync {
        if let Some(target_ref) = into_branch_ref {
            sync_all_worktrees(repo_dir, Some(target_ref), false, false, false, alloc, io)?;
        }
    }
    Ok(())
}

/// Sync all registered worktrees (or only those tracking `only_tracking_ref`).
pub(crate) fn sync_all_worktrees<'a>(
    repo_dir: &Path,
    only_tracking_ref: Option<&str>,
    dry_run: bool,
    force: bool,
    force_git_refresh: bool,
    alloc: Alloc<'a>,
    io: &mut IoStreams<'_>,
) -> io::Result<()> {
    // Fast-path: if no worktrees are registered, do zero work (< 0.5 ms in Git hooks!).
    let wt_file = repo_dir.join(".bgit").join(WORKTREES_FILE);
    if !wt_file.try_exists()? {
        return Ok(());
    }

    // Refresh `.bgit` from `.git` when triggered by a Git hook or when `.git` refs are newer!
    refresh_bgit_if_git_refs_newer(repo_dir, force_git_refresh, alloc)?;

    let mut store = open_or_infect(repo_dir, alloc)?;
    let records = load_worktrees(&store.bgit_dir, alloc)?;
    if records.is_empty() {
        return Ok(());
    }

    let mut updated_records = Scratch::with_capacity_in(records.len(), alloc);
    let mut store_dirty = false;
    let mut manifest_dirty = false;

    let cg_map = store.graph_mapping();
    let cg = cg_map
        .as_ref()
        .filter(|m| !m.bytes().is_empty())
        .map(|m| CommitGraph::from_layers(&[m.bytes()], alloc))
        .transpose()
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("graph.bggp: {e}")))?;
    for mut rec in drain_records(records) {
        if only_tracking_ref.is_some_and(|filter_ref| rec.track_branch.as_str() != filter_ref) {
            updated_records.push_in(rec);
            continue;
        }

        let decision = evaluate_worktree_sync(&rec, &mut store, cg.as_ref(), MergeOpts::DEFAULT, alloc)
            .map_err(|e| io::Error::other(format!("{e}")))?;

        match decision {
            WorktreeSyncDecision::UpToDate => {
                updated_records.push_in(rec);
            }
            WorktreeSyncDecision::MissingBranch => {
                writeln!(
                    io.err,
                    "worktree {}: branch {} no longer exists",
                    rec.path.as_str(),
                    short_branch_name(rec.branch.as_str())
                )?;
                updated_records.push_in(rec);
            }
            WorktreeSyncDecision::MissingTrackedBranch => {
                writeln!(
                    io.err,
                    "worktree {}: tracked branch {} does not exist",
                    rec.path.as_str(),
                    short_branch_name(rec.track_branch.as_str())
                )?;
                updated_records.push_in(rec);
            }
            WorktreeSyncDecision::MergedIntoTracked { .. } => {
                if dry_run {
                    writeln!(
                        io.out,
                        "[dry-run] would auto-delete merged worktree {} ({} merged into {})",
                        rec.path.as_str(),
                        short_branch_name(rec.branch.as_str()),
                        short_branch_name(rec.track_branch.as_str()),
                    )?;
                    updated_records.push_in(rec);
                } else {
                    match remove_worktree_folder(&store, &rec, force, alloc, io.out) {
                        Ok(()) => {
                            writeln!(
                                io.out,
                                "Auto-deleted merged worktree {} ({} merged into {})",
                                rec.path.as_str(),
                                short_branch_name(rec.branch.as_str()),
                                short_branch_name(rec.track_branch.as_str()),
                            )?;
                            manifest_dirty = true;
                        }
                        Err(e) => {
                            writeln!(
                                io.err,
                                "warning: kept merged worktree {} ({e})",
                                rec.path.as_str()
                            )?;
                            updated_records.push_in(rec);
                        }
                    }
                }
            }
            WorktreeSyncDecision::FastForward { old_commit, new_commit, old_tree, new_tree } => {
                let wt_dir = Path::new(rec.path.as_str());
                let mut read_err = None;
                let plan = plan_worktree_fs_update(
                    &store,
                    old_tree,
                    new_tree,
                    |rel| read_disk_file_into(wt_dir, rel, alloc, &mut read_err),
                    MergeOpts::DEFAULT,
                    alloc,
                )
                .map_err(|e| io::Error::other(format!("{e}")))?;
                if let Some(e) = read_err {
                    return Err(e);
                }

                if !plan.is_clean() {
                    writeln!(
                        io.err,
                        "worktree {} ({}): skipped fast-forward due to {} filesystem conflict(s):",
                        rec.path.as_str(),
                        short_branch_name(rec.branch.as_str()),
                        plan.conflicts.len()
                    )?;
                    for c in &plan.conflicts {
                        writeln!(io.err, "  FS CONFLICT ({:?}): {}", c.kind, c.path.as_str())?;
                    }
                    updated_records.push_in(rec);
                    continue;
                }

                if dry_run {
                    writeln!(
                        io.out,
                        "[dry-run] fast-forward {} ({} -> {}, {} fs ops, {} auto-merged dirty files)",
                        rec.path.as_str(),
                        ShortOid::from_oid(old_commit, 7),
                        ShortOid::from_oid(new_commit, 7),
                        plan.actions.len(),
                        plan.auto_merged_files,
                    )?;
                    updated_records.push_in(rec);
                    continue;
                }

                apply_fs_actions(wt_dir, &plan.actions)?;
                apply_ref_updates_all(
                    &mut store,
                    &[RefUpdate {
                        name: Text::from_str_in(rec.branch.as_str(), alloc),
                        old: None,
                        new: new_commit,
                    }],
                    alloc,
                )?;
                mirror_ref_to_git(repo_dir, rec.branch.as_str(), new_commit)?;
                store_dirty = true;
                if rec.head_commit == rec.base_commit {
                    rec.base_commit = new_commit;
                }
                rec.head_commit = new_commit;
                rec.head_tree = new_tree;
                manifest_dirty = true;
                writeln!(
                    io.out,
                    "Synced worktree {} ({} fast-forwarded to {}, {} fs ops, {} auto-merged dirty files)",
                    rec.path.as_str(),
                    short_branch_name(rec.branch.as_str()),
                    ShortOid::from_oid(new_commit, 7),
                    plan.actions.len(),
                    plan.auto_merged_files,
                )?;
                updated_records.push_in(rec);
            }
            WorktreeSyncDecision::AutoMerge {
                old_commit,
                track_oid,
                old_tree,
                merged_tree,
                status,
                conflicts,
            } => {
                if status != MergeStatus::MergedClean {
                    writeln!(
                        io.err,
                        "worktree {} ({}): auto-merge from {} had {} tree conflict(s), leaving untouched:",
                        rec.path.as_str(),
                        short_branch_name(rec.branch.as_str()),
                        short_branch_name(rec.track_branch.as_str()),
                        conflicts.len()
                    )?;
                    for c in &conflicts {
                        writeln!(io.err, "  TREE CONFLICT ({:?}): {}", c.kind, c.path.as_str())?;
                    }
                    updated_records.push_in(rec);
                    continue;
                }

                let wt_dir = Path::new(rec.path.as_str());
                let mut read_err = None;
                let plan = plan_worktree_fs_update(
                    &store,
                    old_tree,
                    merged_tree,
                    |rel| read_disk_file_into(wt_dir, rel, alloc, &mut read_err),
                    MergeOpts::DEFAULT,
                    alloc,
                )
                .map_err(|e| io::Error::other(format!("{e}")))?;
                if let Some(e) = read_err {
                    return Err(e);
                }

                if !plan.is_clean() {
                    writeln!(
                        io.err,
                        "worktree {} ({}): auto-merge had {} local filesystem conflict(s), leaving untouched:",
                        rec.path.as_str(),
                        short_branch_name(rec.branch.as_str()),
                        plan.conflicts.len()
                    )?;
                    for c in &plan.conflicts {
                        writeln!(io.err, "  FS CONFLICT ({:?}): {}", c.kind, c.path.as_str())?;
                    }
                    updated_records.push_in(rec);
                    continue;
                }

                if dry_run {
                    writeln!(
                        io.out,
                        "[dry-run] auto-merge {} into {} ({} fs ops, {} auto-merged dirty files)",
                        short_branch_name(rec.track_branch.as_str()),
                        rec.path.as_str(),
                        plan.actions.len(),
                        plan.auto_merged_files,
                    )?;
                    updated_records.push_in(rec);
                    continue;
                }

                // Write merge commit on the worktree's branch and project actions onto disk!
                let elapsed = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?;
                let now = i64::try_from(elapsed.as_secs()).map_err(io::Error::other)?;
                let sig =
                    Signature { name: "bgit", email: "bgit@ix.dev", timestamp: now, tz: "+0000" };
                let msg = format!(
                    "Auto-merge {} into {}\n",
                    short_branch_name(rec.track_branch.as_str()),
                    short_branch_name(rec.branch.as_str())
                );
                let mut commit_buf = Scratch::new_in(alloc);
                with alloc = alloc {
                    encode_commit_into(
                        merged_tree,
                        &[old_commit, track_oid],
                        sig,
                        sig,
                        &msg,
                        &mut commit_buf,
                    );
                }
                let merge_oid = store
                    .write_object(ObjectKind::Commit, &commit_buf)
                    .map_err(|e| io::Error::other(format!("{e}")))?;
                apply_ref_updates_all(
                    &mut store,
                    &[RefUpdate {
                        name: Text::from_str_in(rec.branch.as_str(), alloc),
                        old: None,
                        new: merge_oid,
                    }],
                    alloc,
                )?;
                apply_fs_actions(wt_dir, &plan.actions)?;
                mirror_overlay_objects_to_git(&store, repo_dir, alloc)?;
                mirror_ref_to_git(repo_dir, rec.branch.as_str(), merge_oid)?;
                store_dirty = true;
                rec.head_commit = merge_oid;
                rec.head_tree = merged_tree;
                manifest_dirty = true;
                writeln!(
                    io.out,
                    "Auto-merged {} into worktree {} ({} -> {}, {} fs ops, {} auto-merged dirty files)",
                    short_branch_name(rec.track_branch.as_str()),
                    rec.path.as_str(),
                    short_branch_name(rec.branch.as_str()),
                    ShortOid::from_oid(merge_oid, 7),
                    plan.actions.len(),
                    plan.auto_merged_files,
                )?;
                updated_records.push_in(rec);
            }
        }
    }

    if store_dirty {
        store.flush()?;
    }
    if manifest_dirty {
        save_worktrees(&store.bgit_dir, &updated_records, alloc)?;
    }
    Ok(())
}

fn remove_worktree_folder<'a>(
    store: &BgitDiskStore<'a>,
    rec: &WorktreeRecord<'a>,
    force: bool,
    alloc: Alloc<'a>,
    out: &mut dyn Write,
) -> io::Result<()> {
    let wt_path = Path::new(rec.path.as_str());
    let canonical = match fs::canonicalize(wt_path) {
        Ok(path) => path,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(fs_err(FsOp::Canonicalize, wt_path)(e)),
    };
    if canonical != wt_path || wt_path.parent().is_none() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "worktree location changed"));
    }
    if !force && !rec.is_vfs {
        let dirty = count_dirty_against_tree(store, rec.head_tree, wt_path, alloc)?;
        if dirty > 0 {
            return Err(io::Error::other(format!(
                "{dirty} uncommitted change(s) on disk; commit or pass --force"
            )));
        }
    }
    if rec.is_vfs {
        // Removing the folder under a live NFS mount would delete through the overlay: an
        // unmount that fails stops the removal.
        cmd_unmount_path(wt_path, force, out)?;
    }
    if wt_path.try_exists()? {
        crate::check_dir(wt_path).map_err(io::Error::other)?;
        fs::remove_dir_all(wt_path)?;
        if let Some(parent) = wt_path.parent() {
            sync_directory(parent)?;
        }
    }
    Ok(())
}

/// Reads one working-tree file for the sync planner. `Ok(None)` is "not a file on disk" (absent,
/// or a directory); a file that exists but cannot be read is an error, never "absent" (the
/// planner would otherwise overwrite or delete what it could not see).
fn read_disk_file<'a>(wt_dir: &Path, rel: &str, alloc: Alloc<'a>) -> io::Result<Option<DiskFile<'a>>> {
    let full = worktree_target(wt_dir, rel)?;
    let meta = match fs::symlink_metadata(&full) {
        Ok(meta) => meta,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(fs_err(FsOp::ReadWorktreeFile, &full)(e)),
    };
    let mode = meta.mode();
    let bytes = if meta.file_type().is_symlink() {
        let target = fs::read_link(&full).map_err(fs_err(FsOp::ReadWorktreeFile, &full))?;
        let raw = target.as_os_str().as_encoded_bytes();
        Scratch::from_slice_in(raw, alloc)
    } else if meta.is_file() {
        let raw = crate::read_bounded(&full, MAX_BLOB_BYTES)
            .map_err(fs_err(FsOp::ReadWorktreeFile, &full))?;
        Scratch::from_slice_in(&raw, alloc)
    } else {
        return Ok(None);
    };
    Ok(Some(DiskFile { mode, bytes }))
}

/// Adapter for `plan_worktree_fs_update`, whose reader returns `Option`: the first read error is
/// kept in `err` (and the plan discarded by the caller), never turned into "absent".
fn read_disk_file_into<'a>(
    wt_dir: &Path,
    rel: &str,
    alloc: Alloc<'a>,
    err: &mut Option<io::Error>,
) -> Option<DiskFile<'a>> {
    match read_disk_file(wt_dir, rel, alloc) {
        Ok(file) => file,
        Err(e) => {
            err.get_or_insert(e);
            None
        }
    }
}

fn apply_fs_actions(wt_dir: &Path, actions: &[FsAction<'_>]) -> io::Result<()> {
    for action in actions {
        match action {
            FsAction::WriteFile { path, mode, bytes } => {
                let full = worktree_target(wt_dir, path.as_str())?;
                let perms = if mode & 0o111 != 0 { 0o755 } else { 0o644 };
                write_file_atomic_mode(&full, bytes.as_slice(), perms)
                    .map_err(fs_err(FsOp::WriteWorktreeFile, &full))?;
            }
            FsAction::WriteSymlink { path, target } => {
                let full = worktree_target(wt_dir, path.as_str())?;
                write_symlink_atomic(&full, target.as_slice())?;
            }
            FsAction::DeleteFile { path } => {
                let full = worktree_target(wt_dir, path.as_str())?;
                remove_file_if_present(&full, FsOp::RemoveFile)?;
                crate::index_io::prune_empty_parents(wt_dir, full.parent())?;
            }
        }
    }
    Ok(())
}

/// Both projection and removal must account for the same set of tree entries.
fn walk_worktree<'a>(
    store: &BgitDiskStore<'a>,
    root: Oid,
    alloc: Alloc<'a>,
    mut visit: impl FnMut(String, u32, Oid) -> io::Result<()>,
) -> io::Result<()> {
    let mut stack = Scratch::new_in(alloc);
    stack.push_in((root, String::new(), 0u16));
    // A small DAG can expand to many distinct paths in the deletion scan.
    let mut remaining = 256usize << 20;
    let mut raw = Scratch::new_in(alloc);
    while let Some((tree, prefix, depth)) = stack.pop() {
        let kind = with alloc = alloc { store.read_object_into(&tree, &mut raw) }
            .map_err(|e| io::Error::other(format!("{e}")))?;
        if kind != Some(ObjectKind::Tree) {
            return Err(BgitError::WrongObject { oid: tree, want: ObjectKind::Tree, got: kind }.into());
        }
        let mut iter = TreeIter::new(tree, &raw);
        while let Some(te) = iter.next_entry().map_err(|e| io::Error::other(format!("{e}")))? {
            let name = tree_entry_name(tree, te.name)?;
            let path_len = prefix.len() + usize::from(!prefix.is_empty()) + name.len();
            if path_len > 4096 {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "worktree path too long"));
            }
            remaining = remaining.checked_sub(path_len + 64).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "worktree entry budget exceeded")
            })?;
            let rel = if prefix.is_empty() { name.to_owned() } else { format!("{prefix}/{name}") };
            if te.is_dir() {
                if depth >= MergeOpts::DEFAULT.limits.most_tree_depth {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, format!("tree too deep at {rel}")));
                }
                stack.push_in((te.oid, rel.clone(), depth + 1));
            }
            visit(rel, te.mode, te.oid)?;
        }
    }
    Ok(())
}

fn checkout_tree_to_dir<'a>(
    store: &BgitDiskStore<'a>,
    tree_oid: Oid,
    dir: &Path,
    alloc: Alloc<'a>,
) -> io::Result<usize> {
    let mut count = 0usize;
    let mut blob = Scratch::new_in(alloc);
    walk_worktree(store, tree_oid, alloc, |rel, mode, oid| {
        let target = worktree_target(dir, &rel)?;
        // Gitlinks materialize as empty directories.
        if mode == 0o040000 || mode == 0o160000 {
            fs::create_dir(&target).map_err(fs_err(FsOp::CreateDir, &target))?;
            if let Some(parent) = target.parent() {
                sync_directory(parent)?;
            }
            return Ok(());
        }
        with alloc = alloc { write_blob_to_worktree(store, &target, mode, oid, &mut blob) }?;
        count += 1;
        Ok(())
    })?;
    Ok(count)
}

/// Only a complete scan can establish that a worktree is safe to remove.
fn count_dirty_against_tree<'a>(
    store: &BgitDiskStore<'a>,
    tree_oid: Oid,
    wt_dir: &Path,
    alloc: Alloc<'a>,
) -> io::Result<usize> {
    let mut expected = std::collections::HashMap::new();
    walk_worktree(store, tree_oid, alloc, |rel, mode, oid| {
        if expected.insert(rel, (mode, oid)).is_some() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "duplicate worktree entry"));
        }
        Ok(())
    })?;

    let mut dirty = 0usize;
    let mut stack = Scratch::new_in(alloc);
    stack.push_in(String::new());
    while let Some(rel_dir) = stack.pop() {
        let full_dir = wt_dir.join(&rel_dir);
        crate::check_dir(&full_dir).map_err(io::Error::other)?;
        let rd = fs::read_dir(&full_dir).map_err(fs_err(FsOp::ReadWorktreeFile, &full_dir))?;
        for entry in rd {
            let entry = entry.map_err(fs_err(FsOp::ReadWorktreeFile, &full_dir))?;
            let path = entry.path();
            let name = entry.file_name().into_string().map_err(|name| {
                crate::error::with_detail(
                    io::Error::new(io::ErrorKind::InvalidData, format!("non-UTF-8 path {}", path.display())),
                    name,
                )
            })?;
            let rel = if rel_dir.is_empty() { name } else { format!("{rel_dir}/{name}") };
            let Some((mode, oid)) = expected.remove(&rel) else {
                dirty += 1;
                continue;
            };
            let meta = fs::symlink_metadata(&path).map_err(fs_err(FsOp::ReadWorktreeFile, &path))?;
            if mode == 0o040000 || mode == 0o160000 {
                if meta.is_dir() {
                    stack.push_in(rel);
                } else {
                    dirty += 1;
                }
                continue;
            }
            let actual = if (mode & 0o170000) == 0o120000 && meta.file_type().is_symlink() {
                let link = fs::read_link(&path).map_err(fs_err(FsOp::ReadWorktreeFile, &path))?;
                blaze_git_fetch::oid_of(ObjectKind::Blob, link.as_os_str().as_encoded_bytes())
            } else if (mode & 0o170000) == 0o100000 && meta.is_file()
                && ((mode & 0o111 != 0) == (meta.mode() & 0o111 != 0))
            {
                let bytes = crate::read_bounded(&path, MAX_BLOB_BYTES)
                    .map_err(fs_err(FsOp::ReadWorktreeFile, &path))?;
                blaze_git_fetch::oid_of(ObjectKind::Blob, &bytes)
            } else {
                dirty += 1;
                continue;
            };
            if actual != oid {
                dirty += 1;
            }
        }
    }
    // Entries left in the map were deleted on disk.
    Ok(dirty + expected.len())
}

/// Install idempotent, non-destructive `.git/hooks/reference-transaction` so plain `git merge`,
/// `git pull`, `git commit`, `git fetch`, and `git reset` automatically update tracking worktrees
/// and auto-delete merged worktree folders with zero daemon and zero manual `sync`.
pub(crate) fn install_git_worktree_hooks(repo_root: &Path) -> io::Result<()> {
    let Some(git_dir) = resolve_common_git_dir(repo_root)? else {
        return Ok(());
    };
    let hooks_dir = git_dir.join("hooks");
    let hook_path = hooks_dir.join("reference-transaction");
    const MARKER: &str = "# bgit-worktree-hook";

    // No hook yet is the normal case; a hook that exists but cannot be read (or is not UTF-8)
    // must not be overwritten as if it were empty.
    let existing = match crate::read_bounded_text(&hook_path, 8 << 20) {
        Ok(existing) => existing,
        Err(e) if e.kind() == io::ErrorKind::NotFound => String::new(),
        Err(e) => return Err(fs_err(FsOp::ReadHook, &hook_path)(e)),
    };
    if existing.contains(MARKER) {
        return Ok(());
    }

    let exe_str = resolve_bgit_binary().to_string_lossy().into_owned();
    let escaped_exe = exe_str.replace('\'', "'\\''");
    let canon_root = fs::canonicalize(repo_root).map_err(fs_err(FsOp::Canonicalize, repo_root))?;
    let escaped_root = canon_root.to_string_lossy().replace('\'', "'\\''");
    let snippet = format!(
        "{MARKER}\n\
         if [ \"${{1:-}}\" = \"committed\" ] && [ -z \"${{BGIT_HOOK_ACTIVE:-}}\" ]; then\n\
           BGIT_REPO=\"$(cd \"$(dirname \"$0\")/../..\" 2>/dev/null && pwd)\"\n\
           if [ ! -d \"$BGIT_REPO/.bgit\" ]; then\n\
             BGIT_REPO='{escaped_root}'\n\
           fi\n\
           if [ -f \"$BGIT_REPO/.bgit/worktrees.bgwt\" ]; then\n\
             if [ -z \"${{BGIT_BIN:-}}\" ]; then\n\
               BGIT_BIN='{escaped_exe}'\n\
             fi\n\
             if [ ! -x \"$BGIT_BIN\" ]; then\n\
               BGIT_BIN=\"$(command -v bgit 2>/dev/null || true)\"\n\
             fi\n\
             if [ -n \"$BGIT_BIN\" ]; then\n\
               BGIT_HOOK_ACTIVE=1 \"$BGIT_BIN\" worktree sync \"$BGIT_REPO\" --from-hook || true\n\
             fi\n\
           fi\n\
         fi\n"
    );

    let mut content = if existing.is_empty() {
        String::from("#!/bin/sh\n")
    } else {
        let mut s = existing;
        if !s.ends_with('\n') {
            s.push('\n');
        }
        s
    };
    content.push_str(&snippet);

    write_file_atomic_mode(&hook_path, content.as_bytes(), 0o755)
        .map_err(fs_err(FsOp::WriteHook, &hook_path))
}

/// If a sibling `.git` directory has refs modified more recently than `.bgit/refs.bgref`
/// (or when invoked from a Git `reference-transaction` hook), refresh `.bgit` automatically.
pub(crate) fn refresh_bgit_if_git_refs_newer<'a>(
    repo_dir: &Path,
    force_refresh: bool,
    alloc: Alloc<'a>,
) -> io::Result<()> {
    let Some(common_git) = resolve_common_git_dir(repo_dir)? else {
        return Ok(());
    };
    let should_refresh = if force_refresh {
        true
    } else {
        let bgref = repo_dir.join(".bgit/refs.bgref");
        let bg_mtime = match fs::metadata(&bgref) {
            Ok(meta) => meta.modified()?,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(fs_err(FsOp::ReadStateFile, &bgref)(e)),
        };
        let wt_git = crate::disk::locate_git_dir(repo_dir)?;
        newest_git_ref_mtime(&wt_git, &common_git)?.is_some_and(|t| t > bg_mtime)
    };
    if should_refresh {
        if repo_dir.join(".bgit/VERSION").try_exists()? {
            crate::disk::refresh_bgit_incremental_on_disk(repo_dir, force_refresh, alloc)?;
        } else {
            infect_repo_on_disk(repo_dir, SlabCompression::AutoZstd, alloc)?;
        }
    }
    Ok(())
}

/// Stat the active branch, common ref directories and immediate remote directories.
fn newest_git_ref_mtime(wt_git_dir: &Path, common_git_dir: &Path) -> io::Result<Option<SystemTime>> {
    let mut newest: Option<SystemTime> = None;
    let mut bump = |p: &Path| -> io::Result<()> {
        match fs::metadata(p) {
            Ok(meta) => {
                let t = meta.modified()?;
                newest = Some(newest.map_or(t, |cur| cur.max(t)));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(fs_err(FsOp::ReadStateFile, p)(e)),
        }
        Ok(())
    };
    let head_path = wt_git_dir.join("HEAD");
    bump(&head_path)?;
    bump(&wt_git_dir.join("logs/HEAD"))?;
    for rel in ["packed-refs", "refs", "refs/heads", "refs/tags", "refs/remotes"] {
        bump(&common_git_dir.join(rel))?;
    }
    let raw = crate::read_bounded_text(&head_path, 64 << 10)
        .map_err(fs_err(FsOp::ReadStateFile, &head_path))?;
    if let Some(sym) = raw.trim().strip_prefix("ref:") {
        let sym = sym.trim();
        if !valid_ref_name(sym) {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("invalid HEAD ref {sym:?}")));
        }
        let ref_p = common_git_dir.join(sym);
        bump(&ref_p)?;
        if let Some(parent) = ref_p.parent() {
            bump(parent)?;
        }
    }
    let remotes = common_git_dir.join("refs/remotes");
    crate::check_dir(&remotes).map_err(io::Error::other)?;
    if remotes.try_exists()? {
        for entry in fs::read_dir(remotes)? {
            bump(&entry?.path())?;
        }
    }
    Ok(newest)
}

fn ref_tree_fingerprint(repo_dir: &Path, alloc: Alloc<'_>) -> io::Result<u64> {
    let mut h = blaze_hash::Fnv1a64::new();
    let mut hash_file = |p: &Path| -> io::Result<()> {
        match fs::symlink_metadata(p) {
            Ok(m) => {
                h = h.bytes(p.as_os_str().as_encoded_bytes())
                    .word(m.ino()).word(m.len())
                    .word(u64::from_le_bytes(m.mtime().to_le_bytes()))
                    .word(u64::from_le_bytes(m.mtime_nsec().to_le_bytes()));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(fs_err(FsOp::ReadStateFile, p)(e)),
        }
        Ok(())
    };
    hash_file(&repo_dir.join(".bgit/refs.bgref"))?;
    hash_file(&repo_dir.join(".bgit/worktrees.bgwt"))?;
    if let Some(common) = resolve_common_git_dir(repo_dir)? {
        hash_file(&crate::disk::locate_git_dir(repo_dir)?.join("HEAD"))?;
        hash_file(&common.join("packed-refs"))?;
        let mut stack = Scratch::new_in(alloc);
        stack.push_in(common.join("refs"));
        while let Some(dir) = stack.pop() {
            crate::check_dir(&dir).map_err(io::Error::other)?;
            let rd = match fs::read_dir(&dir) {
                Ok(rd) => rd,
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                Err(e) => return Err(fs_err(FsOp::ReadStateFile, &dir)(e)),
            };
            for item in rd {
                let entry = item?;
                if entry.file_type()?.is_dir() {
                    stack.push_in(entry.path());
                } else {
                    hash_file(&entry.path())?;
                }
            }
        }
    }
    Ok(h.get())
}
