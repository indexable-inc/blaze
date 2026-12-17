//! In-process Rust Starship-class prompt powered by `blaze-git`'s sans-IO hardware-floor
//! status engine (`crates/blaze-git`): zero subprocesses, full `.git/index` v2–v4 + `TREE`
//! cache-tree pruning, `.gitignore` stack, binary `commit-graph` ahead/behind, stash &
//! rebase/merge state, and a single coalesced background status worker.

use crate::{CaptureLimit, capture_command};
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use core::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
#[cfg(not(unix))]
use std::time::UNIX_EPOCH;

use blaze_git::{
    ChangeKind, Divergence, Head, PromptStyle, RepoState, StatusOpts, WorktreeKind, format_status,
};
use blaze_own::planted::NoPlant;
use blaze_own::{Alloc, DropWith, LinearGuard};

const GIT_CAPTURE_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(10);
const MAX_REF_BYTES: u64 = 64 * 1024;
const MAX_REF_LIST_BYTES: u64 = 16 * 1024 * 1024;
const MAX_IGNORE_BYTES: u64 = 1024 * 1024;
const MAX_INDEX_BYTES: u64 = 128 * 1024 * 1024;

/// Reject oversized files instead of parsing a partial record. Limit the read
/// itself too, since a file can grow after the metadata check.
pub(crate) fn read_limited(path: impl AsRef<Path>, limit: u64) -> std::io::Result<Vec<u8>> {
    let mut file = File::open(path.as_ref())?;
    let too_large = || std::io::Error::new(
        std::io::ErrorKind::InvalidData,
        format!("{} exceeds {limit} bytes", path.as_ref().display()),
    );
    if file.metadata()?.len() > limit {
        return Err(too_large());
    }
    let mut bytes = Vec::new();
    file.by_ref().take(limit).read_to_end(&mut bytes)?;
    if crate::usize_to_u64(bytes.len()) == limit && file.read(&mut [0u8; 1])? != 0 {
        return Err(too_large());
    }
    Ok(bytes)
}

pub(crate) fn read_text_limited(path: impl AsRef<Path>, limit: u64) -> std::io::Result<String> {
    String::from_utf8(read_limited(path, limit)?)
        .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))
}

/// Parsed git HEAD reference for the enclosing repository.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GitHead {
    /// Branch name (e.g. `main`), tag, or short detached SHA (`a1b2c3d`).
    pub label: String,
    /// True when HEAD is detached at a commit hash rather than a symbolic ref.
    pub detached: bool,
    /// Resolved per-worktree `.git` directory (for worktrees, the `gitdir:` target).
    pub git_dir: PathBuf,
    /// Shared common `.git` directory (`commondir` for linked worktrees, else same as `git_dir`).
    pub common_dir: PathBuf,
    /// Repository working-tree root containing `.git`.
    pub work_tree: PathBuf,
    /// Normal checkout vs linked worktree.
    pub kind: WorktreeKind,
}

/// One file's diff stat inside a git stash entry (parsed from `git stash show --numstat`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GitStashFileStat {
    pub path: String,
    pub icon: &'static str,
    pub added: u32,
    pub removed: u32,
    pub is_binary: bool,
}

/// Rich git stash entry shown in the interactive stash popover (`branch`, `summary`, files, `+`/`-`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GitStashEntry {
    pub index: u32,
    pub branch: String,
    pub summary: String,
    pub files: Vec<GitStashFileStat>,
    pub total_files: u32,
    pub total_added: u32,
    pub total_removed: u32,
}

/// Rich per-file metadata for uncommitted changes shown in the prompt hover popover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChangedFileDetail {
    pub path: String,
    pub icon: &'static str,
    /// Short single-char status tag (`"+"`, `"M"`, `"D"`, `"?"`, `"!"`).
    pub tag: &'static str,
    /// Human-readable status word (`"staged"`, `"modified"`, `"deleted"`, `"untracked"`, `"conflict"`).
    pub status_label: &'static str,
    /// Semantic file type from `blaze-sniff` (e.g. `"Lockfile"`, `"Env"`, `"Rust"`, `"TOML"`).
    pub kind_label: &'static str,
    /// On-disk byte size when the file exists.
    pub size_bytes: Option<u64>,
    /// Diff line additions/deletions for tracked modified/staged files (`+N -M`), when available.
    pub added_lines: Option<u32>,
    pub deleted_lines: Option<u32>,
}

/// Compact commit entry with diff churn (`+added` / `-deleted`) for the visual branch commit graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchCommit {
    pub short_sha: String,
    pub time_secs: i64,
    pub subject: String,
    pub added_lines: u32,
    pub deleted_lines: u32,
    pub files_changed: u32,
}

/// Relation of the current HEAD to the repository's base branch (`main`/`master`/`origin/...`),
/// including ahead/behind commit counts, total branch diff churn, per-commit graph entries,
/// and common ancestor (`git merge-base`) commit summary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchRelation {
    /// Short display name of the comparison ref (e.g. `"main"`, `"master"`, `"origin/main"`).
    pub base_ref: String,
    /// Commits reachable from `HEAD` but not from `base_ref`.
    pub ahead: u32,
    /// Commits reachable from `base_ref` but not from `HEAD`.
    pub behind: u32,
    /// Aggregate diff stats across `base_ref...HEAD` (`git diff --shortstat`).
    pub total_added: u32,
    pub total_deleted: u32,
    pub total_files: u32,
    /// Abbreviated SHA of the common ancestor (`git merge-base <base_ref> HEAD`).
    pub merge_base_short: String,
    /// Unix timestamp (seconds) of the common ancestor commit.
    pub merge_base_time_secs: i64,
    /// Single-line subject of the common ancestor commit.
    pub merge_base_subject: String,
    /// Up to 5 newest commits on `HEAD` ahead of `base_ref` (newest first).
    pub ahead_commits: Vec<BranchCommit>,
    /// Up to 3 newest commits on `base_ref` behind `HEAD` (newest first).
    pub behind_commits: Vec<BranchCommit>,
    /// Up to 3 newest commits at `HEAD` when `ahead == 0 && behind == 0` (up to date).
    pub recent_commits: Vec<BranchCommit>,
}

/// Full Starship-class Git prompt summary produced by `blaze-git`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GitStatusSummary {
    /// Branch name (or detached short OID).
    pub branch: String,
    pub detached: bool,
    /// Optional exact tag at HEAD when detached.
    pub tag: Option<String>,
    /// Active merge / rebase / cherry-pick / bisect label (e.g. `"REBASING 2/4"`).
    pub state_label: Option<String>,
    /// Exact Starship status bracket (e.g. `"[?]"`, `"[!2+1?]"`, `"[⇡1]"`, or `""` when clean).
    pub status_badge: String,
    /// Distinct IntelliJ SVG icon names for uncommitted files (`(icon_name, count)`), ordered by frequency.
    pub changed_icons: Vec<(&'static str, u32)>,
    /// Representative uncommitted files `(rel_path, icon_name, status_tag)` for hover inspection.
    pub changed_files: Vec<(String, &'static str, &'static str)>,
    /// Rich per-file metadata for uncommitted files (status, sniffed kind, size, diff stats), max 32.
    pub changed_details: Vec<ChangedFileDetail>,
    /// Recent stash descriptions parsed directly from `logs/refs/stash` (newest first, max 8).
    pub stashes: Vec<String>,
    /// Rich stash entries with per-file `+`/`-` diff stats (cached by stash reflog mtime).
    pub stash_entries: Vec<GitStashEntry>,
    /// Local git branches read directly from `refs/heads` + `packed-refs` (current first, max 16).
    pub branches: Vec<String>,
    /// Relation of current HEAD to the repo's default/base branch (`main`/`master`/`origin/...`)
    /// and their common ancestor commit, cached by `(head_oid, base_oid)`.
    pub branch_relation: Option<BranchRelation>,
    pub dirty: bool,
    pub conflicted: u32,
    pub staged: u32,
    pub modified: u32,
    pub deleted: u32,
    pub untracked: u32,
    pub stashed: u32,
    pub ahead: u32,
    pub behind: u32,
}

/// Snapshot of prompt metadata captured at block submission and displayed live in the composer.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct PromptInfo {
    /// Machine hostname (local laptop or remote server over SSH/BSH1).
    pub host: String,
    /// True when this session is connected to a remote server rather than the local Mac.
    pub is_remote: bool,
    /// Optional custom host symbol/emoji from `~/.config/blaze-shell/config.toml` (e.g. `"🦑"`).
    pub host_symbol: Option<String>,
    /// Optional custom host label (`Some("")` hides hostname for symbol-only display).
    pub host_label_override: Option<String>,
    pub cwd: String,
    /// Full `~`-abbreviated path (used in tooltips / titlebar).
    pub cwd_display: String,
    /// Concise Starship directory label (repo-rooted inside git, e.g. `blaze-shell-1124`).
    pub dir_short: String,
    /// Optional custom project symbol/emoji from `~/.config/blaze-shell/config.toml` or live
    /// `TermServer` inode binding (e.g. `"👋🌎"` or a registered custom symbol name like `"rocket"`).
    pub project_symbol: Option<String>,
    /// Optional custom project display label (`Some("")` hides dir name for symbol-only display).
    pub project_label_override: Option<String>,
    /// Optional custom accent color from live `TermServer` inode binding.
    pub project_color: Option<[f32; 4]>,
    /// Optional short badge pill from live `TermServer` inode binding (e.g. `"prod"`).
    pub project_badge: Option<String>,
    /// Canonical entity id when matched from `TermServer` (e.g. `"file:16777234:9812345"`).
    pub project_entity_id: Option<String>,
    pub git_branch: Option<String>,
    pub git_detached: bool,
    pub git_status: Option<GitStatusSummary>,
    /// True when a `Cargo.toml` lives in cwd or repo root.
    pub in_rust_project: bool,
    /// Detected project toolchain/ecosystem IntelliJ SVG icons (e.g. `rust_dark`, `nix_dark`, `typeScript_dark`).
    pub project_icons: Vec<&'static str>,
    /// Detailed project markers `(icon_name, toolchain_name, marker_file)` for hover inspection.
    pub project_details: Vec<(&'static str, &'static str, &'static str)>,
    /// Draw the toolchain icons: `[prompt] show_toolchains = true` in
    /// `~/.config/blaze-shell/config.toml` (off by default).
    pub show_toolchains: bool,
    /// Live processes running in `cwd`, subfolders, and descendants (updated asynchronously).
    pub folder_procs: crate::sysmon_driver::FolderProcSnapshot,
    /// Draw the live-processes segment: `[prompt] show_processes = true` (off by default).
    pub show_folder_procs: bool,
    pub last_exit: i32,
    pub last_duration_ms: u64,
}

impl PromptInfo {
    /// Build a prompt snapshot synchronously (zero subprocesses: only direct stat/HEAD read).
    pub fn from_cwd(cwd: &str, home: &str, last_exit: i32, last_duration_ms: u64) -> Self {
        let head = read_git_head(cwd);
        let cwd_display = abbreviate_home(cwd, home);
        let dir_short = short_dir_display(cwd, home, head.as_ref().map(|h| h.work_tree.as_path()));
        let root = head.as_ref().map(|h| h.work_tree.as_path());
        let has_marker = |name: &str| {
            Path::new(cwd).join(name).exists() || root.is_some_and(|r| r.join(name).exists())
        };
        let in_rust_project = has_marker("Cargo.toml");
        let mut project_icons = Vec::new();
        let mut project_details = Vec::new();
        if in_rust_project {
            project_icons.push("rust_dark");
            project_details.push(("rust_dark", "Rust", "Cargo.toml"));
        }
        if has_marker("tsconfig.json") {
            project_icons.push("typeScript_dark");
            project_details.push(("typeScript_dark", "TypeScript", "tsconfig.json"));
        } else if has_marker("package.json") {
            project_icons.push("javaScript_dark");
            project_details.push(("javaScript_dark", "JavaScript", "package.json"));
        }
        if has_marker("pyproject.toml") {
            project_icons.push("python_dark");
            project_details.push(("python_dark", "Python", "pyproject.toml"));
        } else if has_marker("requirements.txt") {
            project_icons.push("python_dark");
            project_details.push(("python_dark", "Python", "requirements.txt"));
        }
        if has_marker("go.mod") {
            project_icons.push("go_dark");
            project_details.push(("go_dark", "Go", "go.mod"));
        }
        if has_marker("flake.nix") {
            project_icons.push("nix_dark");
            project_details.push(("nix_dark", "Nix", "flake.nix"));
        }
        if has_marker("Dockerfile") {
            project_icons.push("docker_dark");
            project_details.push(("docker_dark", "Docker", "Dockerfile"));
        }
        let (git_branch, git_detached) = match head {
            Some(h) => (Some(h.label), h.detached),
            None => (None, false),
        };
        let host = crate::zoxide::detect_local_hostname();
        let mut info = Self {
            host,
            is_remote: false,
            host_symbol: None,
            host_label_override: None,
            cwd: cwd.to_owned(),
            cwd_display,
            dir_short,
            project_symbol: None,
            project_label_override: None,
            project_color: None,
            project_badge: None,
            project_entity_id: None,
            git_branch,
            git_detached,
            git_status: None,
            in_rust_project,
            project_icons,
            project_details,
            show_toolchains: false,
            folder_procs: crate::sysmon_driver::FolderProcSnapshot::default(),
            show_folder_procs: false,
            last_exit,
            last_duration_ms,
        };
        let cfg = crate::config::load_cached(home);
        info.apply_user_config(&cfg, home);
        info
    }

    /// Apply host & project symbol/label overrides from `~/.config/blaze-shell/config.toml`.
    pub fn apply_user_config(&mut self, cfg: &crate::config::UserConfig<'_>, home: &str) {
        if let Some(host_rule) = cfg.resolve_host(&self.host, self.is_remote) {
            self.host_symbol = host_rule.symbol_str().map(str::to_owned);
            self.host_label_override = host_rule.label_str().map(str::to_owned);
        } else {
            self.host_symbol = None;
            self.host_label_override = None;
        }
        if let Some(proj) = cfg.resolve_project(&self.cwd, home) {
            self.project_symbol = proj.symbol_str().map(str::to_owned);
            self.project_label_override = proj.label_str().map(str::to_owned);
        } else {
            self.project_symbol = None;
            self.project_label_override = None;
        }
        self.show_toolchains = cfg.show_toolchains;
        self.show_folder_procs = cfg.show_processes;
        self.project_color = None;
        self.project_badge = None;
        self.project_entity_id = None;

        // Live `TermServer` entity bindings (inode-keyed for folders so renames/moves preserve
        // metadata, and hostname-keyed for hosts) override static config.toml entries!
        if let Some(host_ent) = crate::term_server::lookup_global_host_entity(&self.host) {
            if let Some(sym) = host_ent.symbol {
                self.host_symbol = Some(sym);
            }
            if let Some(lbl) = host_ent.display_name {
                self.host_label_override = Some(lbl);
            }
        }
        if let Some(dir_ent) =
            crate::term_server::lookup_global_dir_entity_with_ancestors(Path::new(&self.cwd))
        {
            if let Some(sym) = dir_ent.symbol {
                self.project_symbol = Some(sym);
            }
            if let Some(lbl) = dir_ent.display_name {
                self.project_label_override = Some(lbl);
            }
            if let Some([r, g, b, a]) = dir_ent.color {
                self.project_color = Some([
                    f32::from(r) / 255.0,
                    f32::from(g) / 255.0,
                    f32::from(b) / 255.0,
                    f32::from(a) / 255.0,
                ]);
            }
            self.project_badge = dir_ent.badge;
            self.project_entity_id = Some(format!("{}:{}", dir_ent.kind.as_str(), dir_ent.id));
        }
    }

    /// Synchronously compute full `blaze-git` Starship status (used in `--demo --screenshot`).
    pub fn refresh_git_sync(&mut self) {
        if let Some(summary) = query_blaze_git_status(&self.cwd) {
            self.git_branch = Some(summary.branch.clone());
            self.git_detached = summary.detached;
            self.git_status = Some(summary);
        }
    }
}

/// Starship-style concise directory label:
/// - Inside a git repo: `<repo_name>` at root, or `<repo_name>/<rel>` (last 3 segments if deep).
/// - Outside a git repo: `~` or last 2–3 path segments.
pub fn short_dir_display(cwd: &str, home: &str, work_tree: Option<&Path>) -> String {
    if let Some(root) = work_tree {
        let root_name = root
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("/");
        if let Ok(rel) = Path::new(cwd).strip_prefix(root) {
            let rel_str = rel.to_string_lossy();
            if rel_str.is_empty() {
                return root_name.to_owned();
            }
            let comps: Vec<&str> = rel_str.split('/').filter(|s| !s.is_empty()).collect();
            return match comps.as_slice() {
                [_, .., parent, leaf] => format!("{root_name}/…/{parent}/{leaf}"),
                _ => format!("{root_name}/{}", comps.join("/")),
            };
        }
    }
    let abbr = abbreviate_home(cwd, home);
    if abbr == "~" || abbr == "/" {
        return abbr;
    }
    let parts: Vec<&str> = abbr.split('/').filter(|s| !s.is_empty()).collect();
    match parts.as_slice() {
        [_, _, .., parent, leaf] if abbr.starts_with("~/") => format!("~/…/{parent}/{leaf}"),
        [_, .., parent, leaf] if !abbr.starts_with("~/") => format!("{parent}/{leaf}"),
        _ => abbr,
    }
}

/// Replace a leading `home` directory prefix with `~` on a path boundary.
pub fn abbreviate_home(cwd: &str, home: &str) -> String {
    if home.is_empty() || home == "/" {
        return cwd.to_owned();
    }
    let home_trimmed = home.trim_end_matches('/');
    if cwd == home_trimmed {
        return "~".to_owned();
    }
    if let Some(rest) = cwd.strip_prefix(home_trimmed).filter(|s| s.starts_with('/')) {
        return format!("~{rest}");
    }
    cwd.to_owned()
}

/// Walk upward from `cwd` looking for `.git` (directory or worktree file) and parse `HEAD`
/// directly in-process with zero subprocesses.
pub fn read_git_head(cwd: &str) -> Option<GitHead> {
    let mut dir = PathBuf::from(cwd);
    for _ in 0..64 {
        let dot_git = dir.join(".git");
        if let Ok(meta) = fs::symlink_metadata(&dot_git) {
            let (git_dir, common_dir, kind) = if meta.is_dir() {
                (dot_git.clone(), dot_git, WorktreeKind::Normal)
            } else if meta.is_file() {
                let gd = parse_gitdir_file(&dot_git, &dir)?;
                let cd = resolve_common_dir(&gd);
                (gd, cd, WorktreeKind::LinkedWorktree)
            } else {
                return None;
            };
            let head_path = git_dir.join("HEAD");
            let head_text = read_text_limited(&head_path, MAX_REF_BYTES).ok()?;
            let (label, detached) = parse_head_contents(&head_text)?;
            return Some(GitHead {
                label,
                detached,
                git_dir,
                common_dir,
                work_tree: dir,
                kind,
            });
        }
        if !dir.pop() {
            break;
        }
    }
    None
}

fn parse_gitdir_file(dot_git_file: &Path, work_tree: &Path) -> Option<PathBuf> {
    let content = read_text_limited(dot_git_file, MAX_REF_BYTES).ok()?;
    let line = content.lines().next()?.trim();
    let raw = line.strip_prefix("gitdir:")?.trim();
    if raw.is_empty() {
        return None;
    }
    let p = PathBuf::from(raw);
    if p.is_absolute() { Some(p) } else { Some(work_tree.join(p)) }
}

fn resolve_common_dir(git_dir: &Path) -> PathBuf {
    let cd_file = git_dir.join("commondir");
    if let Ok(raw) = read_text_limited(&cd_file, MAX_REF_BYTES) {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            return if p.is_absolute() { p } else { git_dir.join(p) };
        }
    }
    git_dir.to_path_buf()
}

fn parse_head_contents(contents: &str) -> Option<(String, bool)> {
    let line = contents.lines().next()?.trim();
    if line.is_empty() {
        return None;
    }
    if let Some(rest) = line.strip_prefix("ref:") {
        let r = rest.trim();
        let label = r
            .strip_prefix("refs/heads/")
            .or_else(|| r.strip_prefix("refs/tags/"))
            .or_else(|| r.strip_prefix("refs/remotes/"))
            .unwrap_or(r);
        if label.is_empty() {
            return None;
        }
        return Some((label.to_owned(), false));
    }
    let short: String = line.chars().take(7).collect();
    if short.is_empty() { None } else { Some((short, true)) }
}

// =============================================================================
// Thin OS driver over `blaze-git`'s sans-IO `StatusMachine`
// =============================================================================

/// Status of the repo at `cwd` for the prompt and a typed `git status`, through bgit's
/// watcher-backed snapshot (`bgit::query_status`): both callers pass `StatusOpts::STARSHIP`, so
/// they share one snapshot, kept current by the prompt's background thread, and a typed
/// `git status` answers from the watched dirty set instead of scanning the tree again.
pub fn query_blaze_git_status(cwd: &str) -> Option<GitStatusSummary> {
    let head = read_git_head(cwd)?;
    let alloc = Alloc::global();
    let status = match bgit::query_status(Path::new(cwd), StatusOpts::STARSHIP, alloc) {
        Ok(status) => status,
        Err(error) => {
            eprintln!("blaze-shell: git status of {cwd} failed: {error}");
            return None;
        }
    };
    {
            {
                let (branch, detached) = match &status.head {
                    Head::Branch { name, .. } => (name.as_str().to_owned(), false),
                    Head::Detached { short, .. } => (short.as_str().to_owned(), true),
                };
                let tag = status.tag.as_ref().map(|t| t.as_str().to_owned());
                let state_label = status.state.label().map(|lbl| match status.state {
                    RepoState::Rebase { step: Some(s), total: Some(t), .. }
                    | RepoState::Am { step: Some(s), total: Some(t) }
                    | RepoState::AmOrRebase { step: Some(s), total: Some(t) } => {
                        format!("{lbl} {s}/{t}")
                    }
                    RepoState::Clean | RepoState::Merge | RepoState::CherryPick
                    | RepoState::Revert | RepoState::Bisect | RepoState::Rebase { .. }
                    | RepoState::Am { .. } | RepoState::AmOrRebase { .. } => lbl.to_owned(),
                });
                let c = status.counts;
                let staged = c.staged();
                let div = status.upstream.as_ref().map(|u| u.divergence);
                let ahead = div.map_or(0, Divergence::ahead);
                let behind = div.map_or(0, Divergence::behind);

                // Format exact Starship status bracket using `blaze-git`'s formatter.
                let mut full_fmt = String::new();
                let _ = format_status(&status, &PromptStyle::STARSHIP, &mut full_fmt);
                let status_badge = full_fmt
                    .rfind(" [")
                    .and_then(|idx| full_fmt.get(idx + 1..))
                    .map(str::to_owned)
                    .unwrap_or_default();

                // Collect distinct IntelliJ SVG icons and representative file paths for uncommitted files.
                const MAX_CHANGED_DETAILS: usize = 32;
                let mut changed_icons: Vec<(&'static str, u32)> = Vec::new();
                let mut changed_files: Vec<(String, &'static str, &'static str)> = Vec::new();
                let mut changed_details: Vec<ChangedFileDetail> = Vec::new();
                let mut tracked_diff_paths: Vec<String> = Vec::new();
                for sample in status.changed_samples.iter() {
                    let p = sample.path.as_str();
                    let leaf = p.rsplit('/').next().unwrap_or(p);
                    let icon = crate::svg_icons::icon_name_for_file(leaf, Some("file"));
                    let tag = match sample.kind {
                        ChangeKind::Modified => "M",
                        ChangeKind::Untracked => "?",
                        ChangeKind::Deleted => "D",
                        ChangeKind::Staged => "+",
                        ChangeKind::Conflicted => "!",
                    };
                    changed_files.push((p.to_owned(), icon, tag));
                    if let Some(slot) = changed_icons.iter_mut().find(|(n, _)| *n == icon) {
                        slot.1 = slot.1.saturating_add(1);
                    } else {
                        changed_icons.push((icon, 1));
                    }
                    if changed_details.len() < MAX_CHANGED_DETAILS {
                        let abs = head.work_tree.join(p);
                        let size_bytes = fs::metadata(&abs)
                            .ok()
                            .filter(|m| m.is_file())
                            .map(|m| m.len());
                        let kind_label = classify_changed_file_kind(&abs, leaf);
                        if tag != "?" {
                            tracked_diff_paths.push(p.to_owned());
                        }
                        changed_details.push(ChangedFileDetail {
                            path: p.to_owned(),
                            icon,
                            tag,
                            status_label: status_label_for_tag(tag),
                            kind_label,
                            size_bytes,
                            added_lines: None,
                            deleted_lines: None,
                        });
                    }
                }
                changed_icons.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(b.0)));

                if !tracked_diff_paths.is_empty() {
                    let diff_stats = read_git_diff_numstat(&head.work_tree, &tracked_diff_paths);
                    for detail in changed_details.iter_mut().filter(|d| d.tag != "?") {
                        if let Some(&(added, deleted)) = diff_stats.get(detail.path.as_str()) {
                            detail.added_lines = Some(added);
                            detail.deleted_lines = Some(deleted);
                        }
                    }
                }

                let stashes = read_git_stashes(&head.common_dir, 8).unwrap_or_else(|error| {
                    eprintln!("blaze-shell: cannot read stash log in {}: {error}", head.common_dir.display());
                    Vec::new()
                });
                let stash_entries = if stashes.is_empty() {
                    Vec::new()
                } else {
                    read_git_stash_entries(&head.common_dir, &head.work_tree, &stashes, 6)
                };
                let branches = read_local_branches(&head.common_dir, &branch, 16);
                let branch_relation = read_branch_relation(&head, &branch, detached);

                let dirty = c.conflicted > 0
                    || staged > 0
                    || c.modified > 0
                    || c.deleted > 0
                    || c.typechanged > 0
                    || c.untracked > 0;

                return Some(GitStatusSummary {
                    branch,
                    detached,
                    tag,
                    state_label,
                    status_badge,
                    changed_icons,
                    changed_files,
                    changed_details,
                    stashes,
                    stash_entries,
                    branches,
                    branch_relation,
                    dirty,
                    conflicted: c.conflicted,
                    staged,
                    modified: c.modified,
                    deleted: c.deleted,
                    untracked: c.untracked,
                    stashed: c.stashed,
                    ahead,
                    behind,
                });
            }
    }
}

/// Map a short status tag (`"+"`, `"M"`, `"D"`, `"?"`, `"!"`) to its human-readable status word.
fn status_label_for_tag(tag: &'static str) -> &'static str {
    match tag {
        "+" => "staged",
        "M" => "modified",
        "D" => "deleted",
        "?" => "untracked",
        "!" => "conflict",
        other => other,
    }
}

/// Classify a changed working-tree entry using `blaze-sniff` (reading up to 512 header bytes
/// when the file exists on disk so magic headers & shebangs are detected).
fn classify_changed_file_kind(abs: &Path, leaf: &str) -> &'static str {
    let sym_meta = fs::symlink_metadata(abs).ok();
    if let Some(ref m) = sym_meta {
        if m.file_type().is_symlink() {
            return blaze_sniff::sniff_symlink().label;
        }
        if m.is_dir() {
            return blaze_sniff::sniff_dir(leaf, blaze_sniff::DirMarkers::default()).label;
        }
    }
    let mut head_buf = [0u8; blaze_sniff::SNIFF_HEAD_BYTES];
    let n = if sym_meta.as_ref().is_some_and(|m| m.is_file()) {
        File::open(abs)
            .and_then(|mut f| f.read(&mut head_buf))
            .unwrap_or(0)
    } else {
        0
    };
    let res = blaze_sniff::sniff_file(leaf, head_buf.get(..n).unwrap_or_default());
    if matches!(res.label, "Plain text" | "Empty") {
        if leaf.rsplit_once('.').is_some_and(|(_, ext)| ext.eq_ignore_ascii_case("env")) {
            return "Env";
        }
        if sym_meta.is_none() && res.label == "Empty" {
            return "File";
        }
    }
    res.label
}

/// Parse `git diff --numstat` lines (`<added>\t<deleted>\t<path>`) into `path -> (added, deleted)`
/// via the pure `#![no_std]` parser in `blaze-git-meta`.
fn parse_git_diff_numstat(stdout: &str) -> std::collections::HashMap<String, (u32, u32)> {
    let alloc = Alloc::global();
    let rows = with alloc = alloc { blaze_git_meta::parse_git_diff_numstat_in(stdout) };
    let rows = LinearGuard::new(rows, |v| v.drop_with_fn(alloc, |(path, _, _)| path.drop_with(alloc)));
    rows.as_slice()
        .iter()
        .map(|(path, added, deleted)| (path.as_str().to_owned(), (*added, *deleted)))
        .collect()
}

/// Run one fast bounded `git -C <work_tree> diff --numstat HEAD` for up to 32 tracked paths.
fn read_git_diff_numstat(
    work_tree: &Path,
    tracked_paths: &[String],
) -> std::collections::HashMap<String, (u32, u32)> {
    use std::process::{Command, Stdio};

    if tracked_paths.is_empty() {
        return std::collections::HashMap::new();
    }
    let mut cmd = Command::new("git");
    cmd.arg("--literal-pathspecs")
        .arg("-C")
        .arg(work_tree)
        .args(["-c", "core.quotepath=false", "diff", "--numstat", "--no-renames", "HEAD", "--"]);
    for p in tracked_paths.iter().take(32) {
        cmd.arg(p);
    }
    cmd.stdin(Stdio::null());
    let Ok(out) = capture_command(cmd, GIT_CAPTURE_TIMEOUT, CaptureLimit::Complete(1024 * 1024)) else {
        return std::collections::HashMap::new();
    };
    if !out.status.success() {
        return std::collections::HashMap::new();
    }
    let text = String::from_utf8_lossy(&out.stdout);
    parse_git_diff_numstat(&text)
}

/// `tree_rel` (a path below `work_tree`) as it is typed from `cwd`, the way `git status` prints
/// it: `src/a.rs` below `cwd`, `../b.rs` beside it. A `cwd` outside `work_tree` gets the absolute
/// path.
fn path_from_cwd(work_tree: &Path, cwd: &Path, tree_rel: &str) -> PathBuf {
    let Ok(cwd_rel) = cwd.strip_prefix(work_tree) else {
        return work_tree.join(tree_rel);
    };
    let cwd_parts: Vec<&std::ffi::OsStr> = cwd_rel.iter().collect();
    let parts: Vec<&str> = tree_rel.split('/').collect();
    // The last part names the entry itself, so it is never a folder shared with `cwd`.
    let shared = cwd_parts
        .iter()
        .zip(parts.iter().take(parts.len().saturating_sub(1)))
        .take_while(|(dir, part)| dir.to_str() == Some(**part))
        .count();
    let mut out = "../".repeat(cwd_parts.len() - shared);
    out.push_str(&parts.get(shared..).unwrap_or_default().join("/"));
    if out.is_empty() {
        // `tree_rel` is `cwd` itself (an untracked folder listed as `dir/`).
        out.push_str("./");
    }
    PathBuf::from(out)
}

/// `git diff` of one file against `HEAD` (staged and unstaged together, one line of context
/// round each change so a hover shows more of the change), not yet run. Its output is empty when
/// the file is unchanged or untracked, and it fails outside a repository or before a first commit.
pub fn git_file_diff_command(path: &Path) -> Option<std::process::Command> {
    use std::process::{Command, Stdio};

    let (dir, name) = (path.parent()?, path.file_name()?);
    let mut cmd = Command::new("git");
    cmd.arg("--literal-pathspecs")
        .arg("-C")
        .arg(dir)
        .args(["-c", "core.quotepath=false", "diff", "--no-color", "--no-ext-diff", "-U1", "HEAD", "--"])
        .arg(name)
        .stdin(Stdio::null())
        .stderr(Stdio::null());
    Some(cmd)
}

/// Read local git branch names for `cwd` with zero subprocesses (for prompt popover & `git` tab completion).
pub fn read_local_branches_for_cwd(cwd: &str, limit: usize) -> Vec<String> {
    let Some(head) = read_git_head(cwd) else {
        return Vec::new();
    };
    read_local_branches(&head.common_dir, &head.label, limit)
}

fn read_git_stashes(common_dir: &Path, limit: usize) -> std::io::Result<Vec<String>> {
    let raw = match read_text_limited(common_dir.join("logs/refs/stash"), MAX_REF_LIST_BYTES) {
        Ok(raw) => raw,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(error),
    };
    Ok(raw.lines()
        .rev()
        .filter(|l| !l.trim().is_empty())
        .take(limit)
        .map(|line| {
            line.split_once('\t')
                .map(|(_, msg)| msg.trim().to_owned())
                .unwrap_or_else(|| line.trim().to_owned())
        })
        .collect())
}

/// Split `"WIP on main: c54fc93e6 Merge..."` or `"On main: pre-pull-backup"` into `(branch, summary)`.
fn parse_stash_header(raw: &str) -> (String, String) {
    let (br, msg) = blaze_git_meta::parse_stash_header(raw);
    (br.to_owned(), msg.to_owned())
}

/// Read rich per-stash file diff stats (`+added` / `-removed`), cached by `(common_dir, reflog mtime, len)`.
fn read_git_stash_entries(
    common_dir: &Path,
    work_tree: &Path,
    stashes: &[String],
    limit: usize,
) -> Vec<GitStashEntry> {
    use std::collections::HashMap;
    use std::process::{Command, Stdio};
    use std::sync::{Mutex, OnceLock};
    use std::time::UNIX_EPOCH;

    struct CachedStashes {
        mtime_ns: u128,
        len: u64,
        entries: Vec<GitStashEntry>,
    }
    static STASH_CACHE: OnceLock<Mutex<HashMap<PathBuf, CachedStashes>>> = OnceLock::new();

    let reflog = common_dir.join("logs/refs/stash");
    let (mtime_ns, len) = fs::metadata(&reflog)
        .ok()
        .map(|m| {
            let mt = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos());
            (mt, m.len())
        })
        .unwrap_or((0, 0));

    let map = STASH_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = map.lock() {
        if let Some(hit) = guard.get(common_dir).filter(|h| h.mtime_ns == mtime_ns && h.len == len) {
            return hit.entries.clone();
        }
    }

    let mut entries = Vec::new();
    for (idx, raw_msg) in stashes.iter().take(limit).enumerate() {
        let (branch, summary) = parse_stash_header(raw_msg);
        let stash_ref = format!("stash@{{{idx}}}");
        let mut files: Vec<GitStashFileStat> = Vec::new();
        let mut total_files = 0u32;
        let mut total_added = 0u32;
        let mut total_removed = 0u32;

        let mut command = Command::new("git");
        command.args(["stash", "show", "--numstat", "--include-untracked", &stash_ref])
            .current_dir(work_tree)
            .stdin(Stdio::null());
        if let Ok(out) = capture_command(command, GIT_CAPTURE_TIMEOUT, CaptureLimit::Complete(4 * 1024 * 1024)) {
            if out.status.success() {
                let text = String::from_utf8_lossy(&out.stdout);
                for line in text.lines() {
                    let mut parts = line.splitn(3, '\t');
                    let (Some(a_s), Some(r_s), Some(path)) = (parts.next(), parts.next(), parts.next())
                    else {
                        continue;
                    };
                    if path.trim().is_empty() {
                        continue;
                    }
                    total_files = total_files.saturating_add(1);
                    let is_binary = a_s == "-" || r_s == "-";
                    let added = a_s.parse::<u32>().unwrap_or(0);
                    let removed = r_s.parse::<u32>().unwrap_or(0);
                    total_added = total_added.saturating_add(added);
                    total_removed = total_removed.saturating_add(removed);
                    if files.len() < 8 {
                        let leaf = path.rsplit('/').next().unwrap_or(path);
                        let icon = crate::svg_icons::icon_name_for_file(leaf, Some("file"));
                        files.push(GitStashFileStat {
                            path: path.to_owned(),
                            icon,
                            added,
                            removed,
                            is_binary,
                        });
                    }
                }
                // Sort by largest churn first so the most meaningful files show at the top.
                files.sort_by_key(|f| core::cmp::Reverse(u64::from(f.added) + u64::from(f.removed)));
            }
        }

        entries.push(GitStashEntry {
            index: u32::try_from(idx).unwrap_or(u32::MAX),
            branch,
            summary,
            files,
            total_files,
            total_added,
            total_removed,
        });
    }

    if let Ok(mut guard) = map.lock() {
        if guard.len() > 16 {
            guard.clear();
        }
        guard.insert(
            common_dir.to_path_buf(),
            CachedStashes {
                mtime_ns,
                len,
                entries: entries.clone(),
            },
        );
    }
    entries
}

fn read_local_branches(common_dir: &Path, current: &str, limit: usize) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    fn walk_heads(dir: &Path, prefix: &str, out: &mut Vec<String>, depth: usize, remaining: &mut usize) {
        if depth > 6 || out.len() >= 128 || *remaining == 0 {
            return;
        }
        let Ok(rd) = fs::read_dir(dir) else { return };
        for ent in rd.flatten() {
            if out.len() >= 128 || *remaining == 0 {
                break;
            }
            *remaining -= 1;
            let name = ent.file_name().to_string_lossy().into_owned();
            let full = if prefix.is_empty() { name } else { format!("{prefix}/{name}") };
            if let Ok(ft) = ent.file_type() {
                if ft.is_dir() {
                    walk_heads(&ent.path(), &full, out, depth + 1, remaining);
                } else {
                    out.push(full);
                }
            }
        }
    }
    let mut remaining = 4096;
    walk_heads(&common_dir.join("refs/heads"), "", &mut names, 0, &mut remaining);
    if let Ok(packed) = read_text_limited(common_dir.join("packed-refs"), MAX_REF_LIST_BYTES) {
        for line in packed.lines() {
            if names.len() >= 4096 {
                break;
            }
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') || line.starts_with('^') {
                continue;
            }
            if let Some(branch) = line.split_once(' ').and_then(|(_, name)| name.strip_prefix("refs/heads/")) {
                names.push(branch.to_owned());
            }
        }
    }
    names.sort();
    names.dedup();
    // Place current branch first, then `main`/`master`, then alphabetical.
    names.sort_by(|a, b| {
        let rank = |s: &str| {
            if s == current {
                0
            } else if s == "main" || s == "master" {
                1
            } else {
                2
            }
        };
        rank(a).cmp(&rank(b)).then_with(|| a.cmp(b))
    });
    names.truncate(limit);
    names
}

/// Resolve a git ref (such as `"HEAD"`, `"refs/heads/main"`, `"refs/remotes/origin/main"`)
/// directly from loose ref files and `packed-refs` with zero subprocesses.
fn resolve_git_ref_oid(git_dir: &Path, common_dir: &Path, refname: &str) -> Option<String> {
    let mut current = refname.to_owned();
    for _ in 0..5 {
        let loose = if current == "HEAD" {
            git_dir.join("HEAD")
        } else {
            common_dir.join(&current)
        };
        let loose_ref = match read_text_limited(&loose, MAX_REF_BYTES) {
            Ok(raw) => Some(raw),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            // Even an unreadable or oversized loose ref shadows a packed value.
            Err(_) => return None,
        };
        if let Some(raw) = loose_ref {
            let line = raw.lines().next().unwrap_or("").trim();
            if let Some(target) = line.strip_prefix("ref:") {
                let next = target.trim();
                if next.is_empty() {
                    return None;
                }
                current = next.to_owned();
                continue;
            }
            if is_git_oid_hex(line) {
                return Some(line.to_owned());
            }
            return None;
        }
        // Loose ref absent: fall back to `packed-refs` in `common_dir`.
        let packed = read_text_limited(common_dir.join("packed-refs"), MAX_REF_LIST_BYTES).ok()?;
        for line in packed.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') || line.starts_with('^') {
                continue;
            }
            if let Some((oid, name)) = line.split_once(' ') {
                if name == current && is_git_oid_hex(oid) {
                    return Some(oid.to_owned());
                }
            }
        }
        return None;
    }
    None
}

#[inline]
fn is_git_oid_hex(s: &str) -> bool {
    (s.len() == 40 || s.len() == 64) && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Read the remote default branch name from `refs/remotes/origin/HEAD` (e.g. `"main"` or `"master"`).
fn read_origin_default_branch(common_dir: &Path) -> Option<String> {
    let raw = read_text_limited(common_dir.join("refs/remotes/origin/HEAD"), MAX_REF_BYTES).ok()?;
    let line = raw.lines().next()?.trim();
    let target = line.strip_prefix("ref:")?.trim();
    let name = target.strip_prefix("refs/remotes/origin/")?;
    if name.is_empty() { None } else { Some(name.to_owned()) }
}

/// Pick the best comparison base ref for `current_branch`, returning `(display_name, full_ref, oid)`.
///
/// - On a feature branch or detached HEAD: prefers the repo's default branch (`origin/HEAD` target,
///   then `main`, `origin/main`, `master`, `origin/master`).
/// - On the default branch itself (`main`/`master`): compares against `origin/<current>` when present.
fn pick_base_branch_ref(
    common_dir: &Path,
    current_branch: &str,
    detached: bool,
) -> Option<(String, String, String)> {
    let origin_def = read_origin_default_branch(common_dir);
    let on_default = !detached
        && (current_branch == "main"
            || current_branch == "master"
            || origin_def.as_deref() == Some(current_branch));

    let mut candidates: Vec<(String, String)> = Vec::with_capacity(8);
    if on_default {
        candidates.push((
            format!("origin/{current_branch}"),
            format!("refs/remotes/origin/{current_branch}"),
        ));
    } else {
        if let Some(def) = &origin_def {
            candidates.push((def.clone(), format!("refs/heads/{def}")));
            candidates.push((format!("origin/{def}"), format!("refs/remotes/origin/{def}")));
        }
        candidates.push(("main".to_owned(), "refs/heads/main".to_owned()));
        candidates.push(("origin/main".to_owned(), "refs/remotes/origin/main".to_owned()));
        candidates.push(("master".to_owned(), "refs/heads/master".to_owned()));
        candidates.push(("origin/master".to_owned(), "refs/remotes/origin/master".to_owned()));
    }

    let mut seen: Vec<String> = Vec::with_capacity(8);
    for (display, full_ref) in candidates {
        if (!detached && display == current_branch) || seen.contains(&full_ref) {
            continue;
        }
        seen.push(full_ref.clone());
        if let Some(oid) = resolve_git_ref_oid(common_dir, common_dir, &full_ref) {
            return Some((display, full_ref, oid));
        }
    }
    None
}

/// Compute ahead/behind divergence and common ancestor (`git merge-base`) against the repository's
/// base branch (`main`/`master`/`origin/...`), cached in-process by `(work_tree, head_oid, base_oid)`.
fn read_branch_relation(
    head: &GitHead,
    current_branch: &str,
    detached: bool,
) -> Option<BranchRelation> {
    use std::collections::HashMap;
    use std::process::{Command, Stdio};
    use std::sync::{Mutex, OnceLock};

    struct CachedBranchRel {
        head_oid: String,
        base_ref: String,
        base_oid: String,
        relation: Option<BranchRelation>,
    }
    static BRANCH_REL_CACHE: OnceLock<Mutex<HashMap<PathBuf, CachedBranchRel>>> = OnceLock::new();

    let head_oid = resolve_git_ref_oid(&head.git_dir, &head.common_dir, "HEAD")?;
    let (base_ref, full_ref, base_oid) =
        pick_base_branch_ref(&head.common_dir, current_branch, detached)?;

    let cache = BRANCH_REL_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(hit) = guard.get(&head.work_tree) {
            if hit.head_oid == head_oid && hit.base_ref == base_ref && hit.base_oid == base_oid {
                return hit.relation.clone();
            }
        }
    }

    let (ahead, behind, merge_base_oid) = if head_oid == base_oid {
        (0u32, 0u32, Some(head_oid.clone()))
    } else {
        let range = format!("{full_ref}...HEAD");
        let mut command = Command::new("git");
        command.arg("-C")
            .arg(&head.work_tree)
            .args(["rev-list", "--left-right", "--count", &range])
            .stdin(Stdio::null());
        let count_out = capture_command(command, GIT_CAPTURE_TIMEOUT, CaptureLimit::Complete(64 * 1024))
            .ok()?;
        if !count_out.status.success() {
            return None;
        }
        let count_str = String::from_utf8_lossy(&count_out.stdout);
        let mut parts = count_str.split_whitespace();
        let behind = parts.next()?.parse::<u32>().ok()?;
        let ahead = parts.next()?.parse::<u32>().ok()?;

        let mut command = Command::new("git");
        command.arg("-C")
            .arg(&head.work_tree)
            .args(["merge-base", &full_ref, "HEAD"])
            .stdin(Stdio::null());
        let mb_oid = capture_command(command, GIT_CAPTURE_TIMEOUT, CaptureLimit::Complete(64 * 1024))
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
            .filter(|s| !s.is_empty());

        (ahead, behind, mb_oid)
    };

    let (merge_base_short, merge_base_time_secs, merge_base_subject) =
        if let Some(mb) = merge_base_oid {
            let mut command = Command::new("git");
            command.arg("-C")
                .arg(&head.work_tree)
                .args(["show", "-s", "--format=%h\x1f%ct\x1f%s", &mb])
                .stdin(Stdio::null());
            capture_command(command, GIT_CAPTURE_TIMEOUT, CaptureLimit::Complete(1024 * 1024))
                .ok()
                .filter(|o| o.status.success())
                .and_then(|o| {
                    let s = String::from_utf8_lossy(&o.stdout);
                    let mut it = s.trim_end_matches(['\r', '\n']).splitn(3, '\x1f');
                    let short = it.next()?.trim().to_owned();
                    let ts = it.next()?.trim().parse::<i64>().unwrap_or(0);
                    let subj = it.next().unwrap_or("").trim().to_owned();
                    Some((short, ts, subj))
                })
                .unwrap_or_else(|| (mb.chars().take(7).collect(), 0, String::new()))
        } else {
            (String::new(), 0, String::new())
        };

    let (total_files, total_added, total_deleted) = if ahead > 0 {
        let range = format!("{full_ref}...HEAD");
        let mut command = Command::new("git");
        command.arg("-C")
            .arg(&head.work_tree)
            .args(["diff", "--shortstat", &range])
            .stdin(Stdio::null());
        capture_command(command, GIT_CAPTURE_TIMEOUT, CaptureLimit::Complete(64 * 1024))
            .ok()
            .filter(|o| o.status.success())
            .map(|o| parse_git_shortstat(&String::from_utf8_lossy(&o.stdout)))
            .unwrap_or((0, 0, 0))
    } else {
        (0, 0, 0)
    };

    let ahead_commits = if ahead > 0 {
        read_git_log_commits(&head.work_tree, &format!("{full_ref}..HEAD"), 5)
    } else {
        Vec::new()
    };
    let behind_commits = if behind > 0 {
        read_git_log_commits(&head.work_tree, &format!("HEAD..{full_ref}"), 3)
    } else {
        Vec::new()
    };
    let recent_commits = if ahead == 0 && behind == 0 {
        read_git_log_commits(&head.work_tree, "HEAD", 3)
    } else {
        Vec::new()
    };

    let rel = Some(BranchRelation {
        base_ref: base_ref.clone(),
        ahead,
        behind,
        total_added,
        total_deleted,
        total_files,
        merge_base_short,
        merge_base_time_secs,
        merge_base_subject,
        ahead_commits,
        behind_commits,
        recent_commits,
    });

    if let Ok(mut guard) = cache.lock() {
        if guard.len() > 16 {
            guard.clear();
        }
        guard.insert(
            head.work_tree.clone(),
            CachedBranchRel {
                head_oid,
                base_ref,
                base_oid,
                relation: rel.clone(),
            },
        );
    }
    rel
}

/// Parse one `git diff --shortstat` / `git log --shortstat` summary line into
/// `(files_changed, added_lines, deleted_lines)` via `blaze-git-meta`.
fn parse_git_shortstat(line: &str) -> (u32, u32, u32) {
    let stat = blaze_git_meta::parse_git_shortstat(line);
    (stat.files_changed, stat.added_lines, stat.deleted_lines)
}

/// Fetch up to `limit` commits for `rev_range` with compact `--shortstat` `+`/`-` churn.
fn read_git_log_commits(work_tree: &Path, rev_range: &str, limit: usize) -> Vec<BranchCommit> {
    use std::process::{Command, Stdio};

    let max_flag = format!("-n{limit}");
    let mut command = Command::new("git");
    command.arg("-C")
        .arg(work_tree)
        .args([
            "log",
            &max_flag,
            "--shortstat",
            "--format=\x1e%h\x1f%ct%x1f%s",
            rev_range,
        ])
        .stdin(Stdio::null());
    let Ok(out) = capture_command(command, GIT_CAPTURE_TIMEOUT, CaptureLimit::Complete(4 * 1024 * 1024)) else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let alloc = Alloc::global();
    let commits = with alloc = alloc { blaze_git_meta::parse_git_log_commits_in(&text, limit) };
    let commits = LinearGuard::new(commits, |v| v.drop_with_alloc_elems(alloc));
    commits.as_slice()
        .iter()
        .map(|c| BranchCommit {
            short_sha: c.short_sha.as_str().to_owned(),
            time_secs: c.time_secs,
            subject: c.subject.as_str().to_owned(),
            added_lines: c.stat.added_lines,
            deleted_lines: c.stat.deleted_lines,
            files_changed: c.stat.files_changed,
        })
        .collect()
}











// =============================================================================
// Single coalesced background status worker
// =============================================================================

struct WorkerSlot {
    pending_cwd: Option<String>,
    shutdown: bool,
}

/// Single background thread running `blaze-git`'s Starship status engine without ever
/// blocking a keystroke (bounded 1-slot coalescing mailbox + single atomic poll).
pub struct GitStatusWorker {
    req: Arc<(Mutex<WorkerSlot>, Condvar)>,
    result: Arc<Mutex<Option<(String, Option<GitStatusSummary>)>>>,
    has_update: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl GitStatusWorker {
    pub fn spawn() -> Self {
        let req = Arc::new((
            Mutex::new(WorkerSlot { pending_cwd: None, shutdown: false }),
            Condvar::new(),
        ));
        let result: Arc<Mutex<Option<(String, Option<GitStatusSummary>)>>> =
            Arc::new(Mutex::new(None));
        let has_update = Arc::new(AtomicBool::new(false));

        let req_bg = Arc::clone(&req);
        let res_bg = Arc::clone(&result);
        let flag_bg = Arc::clone(&has_update);

        let handle = match thread::Builder::new()
            .name("blaze-git-status".to_owned())
            .spawn(move || {
                loop {
                    let cwd = {
                        let (lock, cvar) = &*req_bg;
                        let Ok(mut slot) = lock.lock() else { return };
                        while slot.pending_cwd.is_none() && !slot.shutdown {
                            match cvar.wait(slot) {
                                Ok(g) => slot = g,
                                Err(_) => return,
                            }
                        }
                        if slot.shutdown {
                            return;
                        }
                        slot.pending_cwd.take()
                    };
                    if let Some(cwd) = cwd {
                        let summary = query_blaze_git_status(&cwd);
                        // Also keeps bgit's watcher-backed snapshot current off the UI thread, so a
                        // typed `git status` (same opts) answers from it.
                        if let Ok(mut out) = res_bg.lock() {
                            *out = Some((cwd, summary));
                            flag_bg.store(true, Ordering::Release);
                        }
                    }
                }
            }) {
            Ok(handle) => Some(handle),
            Err(error) => {
                use std::io::Write;
                let _ = writeln!(std::io::stderr(), "blaze-shell: cannot start git status worker: {error}");
                None
            }
        };

        Self { req, result, has_update, handle }
    }

    /// Schedule a background `blaze-git` refresh for `cwd`. Coalesces pending requests.
    pub fn request(&self, cwd: &str) {
        let (lock, cvar) = &*self.req;
        if let Ok(mut slot) = lock.lock() {
            slot.pending_cwd = Some(cwd.to_owned());
            cvar.notify_one();
        }
    }

    /// Non-blocking poll for a completed status result (single atomic load when idle).
    pub fn poll(&self) -> Option<(String, Option<GitStatusSummary>)> {
        if !self.has_update.swap(false, Ordering::AcqRel) {
            return None;
        }
        self.result.lock().ok()?.take()
    }
}

impl Drop for GitStatusWorker {
    fn drop(&mut self) {
        let (lock, cvar) = &*self.req;
        if let Ok(mut slot) = lock.lock() {
            slot.shutdown = true;
            cvar.notify_all();
        }
        if let Some(h) = self.handle.take() {
            if h.join().is_err() {
                use std::io::Write;
                let _ = writeln!(std::io::stderr(), "blaze-shell: git status worker panicked");
            }
        }
    }
}

/// Each command requests avatars for at most 16 distinct authors.
fn commit_authors(cwd: &str) -> impl FnMut(&str, &str, i64) -> blaze_sh::Value<'static> {
    let gh_repo = crate::git_meta_driver::github_repo_for_dir(Path::new(cwd));
    let mut warmed = std::collections::HashSet::new();
    move |email: &str, sha: &str, secs: i64| {
        if !email.is_empty() && warmed.len() < 16 && warmed.insert(email.to_owned()) {
            let _ = crate::git_meta_driver::request_avatar(email, Some(sha), gh_repo.as_ref());
        }
        if secs > 0 {
            blaze_sh::Value::Date(blaze_sh::DateTime {
                utc_ns: secs.saturating_mul(1_000_000_000),
                offset_secs: 0,
            })
        } else {
            blaze_sh::Value::Nothing
        }
    }
}

/// Native `blaze-git` rich command overrides for `git status` / `git st`, `git branch`, and
/// `git stash list` (bypassed automatically if raw-text flags like `--porcelain` or `^git`
/// are passed). Returns structured typed `blaze_sh::Value` tables with IntelliJ SVG file icons,
/// proportional byte size bars, hover file previews, and clickable header sorting!
pub fn try_native_git_command(src: &str, cwd: &str) -> Option<blaze_sh::Value<'static>> {
    // Only plain words can be split here. Leave quoting, expansion, redirections,
    // comments and statement boundaries to blaze-sh, including for `git blame`.
    if !src.bytes().all(|b| {
        b.is_ascii_alphanumeric() || matches!(b, b' ' | b'\t' | b'-' | b'_' | b'.' | b'/')
    }) {
        return None;
    }
    let parts: Vec<&str> = src.split_ascii_whitespace().collect();
    let cmd = parts.first().copied()?;
    if cmd != "git" && cmd != "bgit" {
        return None;
    }
    let sub = parts.get(1).copied()?;
    // For `bgit`, intercept rich structured table commands (`status`, `log`, `worktree list`),
    // letting all other `bgit` subcommands run in-process via `host.rs::try_run_in_process_bgit`.
    if cmd == "bgit"
        && !matches!(sub, "status" | "st" | "log" | "worktree" | "wt")
    {
        return None;
    }
    let rest = parts.get(2..)?;
    let alloc = Alloc::global();

    match sub {
        "status" | "st" => {
            // Only intercept plain `git status` / `git st` (let `--porcelain`, `-s`, `-u`, etc. hit git).
            if !rest.is_empty() {
                return None;
            }
            let head = read_git_head(cwd)?;
            let summary = query_blaze_git_status(cwd)?;
            if summary.changed_files.is_empty() && !summary.dirty {
                let mut rec = blaze_sh::Record::new(alloc);
                rec.insert_str("branch", blaze_sh::Value::string(&summary.branch, alloc));
                rec.insert_str("state", blaze_sh::Value::string("clean", alloc));
                rec.insert_str("ahead", blaze_sh::Value::Int(i64::from(summary.ahead)));
                rec.insert_str("behind", blaze_sh::Value::Int(i64::from(summary.behind)));
                rec.insert_str("stashes", blaze_sh::Value::Int(i64::from(summary.stashed)));
                return Some(blaze_sh::Value::Record(rec));
            }
            let mut tbl = blaze_sh::Table::from_col_names(&["status", "name", "size", "modified"], alloc);
            tbl.set_col_display("status", blaze_sh::ColDisplay::Status);
            tbl.set_col_display("name", blaze_sh::ColDisplay::FileEntry);
            tbl.set_col_display("size", blaze_sh::ColDisplay::FileSize);
            tbl.set_col_display("modified", blaze_sh::ColDisplay::HumanTime);
            tbl.default_grid = false;

            for (rel_path, _icon, tag) in &summary.changed_files {
                let status_label = status_label_for_tag(*tag);
                let abs = head.work_tree.join(rel_path);
                let (size_val, mod_val) = match fs::metadata(&abs) {
                    Ok(meta) => {
                        let sz = blaze_sh::Value::Size(blaze_sh::Bytes(i64::try_from(meta.len()).unwrap_or(i64::MAX)));
                        let dt = meta
                            .modified()
                            .ok()
                            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                            .map(|d| {
                                blaze_sh::Value::Date(blaze_sh::DateTime {
                                    utc_ns: i64::try_from(d.as_nanos()).unwrap_or(i64::MAX),
                                    offset_secs: 0,
                                })
                            })
                            .unwrap_or(blaze_sh::Value::Nothing);
                        (sz, dt)
                    }
                    Err(_) => (blaze_sh::Value::Nothing, blaze_sh::Value::Nothing),
                };
                // Named as typed from `cwd`, like `git status` itself, so hovering, dragging and
                // opening a row from a subfolder reach the file.
                let shown_path = path_from_cwd(&head.work_tree, Path::new(cwd), rel_path);
                tbl.push_row_values(&[
                    blaze_sh::Value::string(status_label, alloc),
                    blaze_sh::Value::string(&shown_path.to_string_lossy(), alloc),
                    size_val,
                    mod_val,
                ]);
            }
            Some(blaze_sh::Value::Table(tbl))
        }
        "branch" if rest.is_empty() => {
            let head = read_git_head(cwd)?;
            let branches = read_local_branches(&head.common_dir, &head.label, 64);
            let mut tbl = blaze_sh::Table::from_col_names(&["branch", "status"], alloc);
            tbl.set_col_display("status", blaze_sh::ColDisplay::Status);
            for br in branches {
                let is_cur = br == head.label;
                tbl.push_row_values(&[
                    blaze_sh::Value::string(&br, alloc),
                    blaze_sh::Value::string(if is_cur { "current" } else { "local" }, alloc),
                ]);
            }
            Some(blaze_sh::Value::Table(tbl))
        }
        "stash" if rest == ["list"] => {
            let head = read_git_head(cwd)?;
            let Ok(stashes) = read_git_stashes(&head.common_dir, 32) else {
                return None;
            };
            let mut tbl = blaze_sh::Table::from_col_names(&["stash", "message"], alloc);
            for (i, msg) in stashes.iter().enumerate() {
                tbl.push_row_values(&[
                    blaze_sh::Value::string(&format!("stash@{{{i}}}"), alloc),
                    blaze_sh::Value::string(msg, alloc),
                ]);
            }
            Some(blaze_sh::Value::Table(tbl))
        }
        "blame" if !rest.is_empty() => {
            // Let explicit porcelain / raw / help flags pass straight through to external `git`.
            if rest.iter().any(|a| {
                matches!(
                    *a,
                    "--porcelain" | "-p" | "--line-porcelain" | "--incremental" | "-h" | "--help"
                )
            }) {
                return None;
            }
            let mut command = std::process::Command::new("git");
            command.arg("-C")
                .arg(cwd)
                .arg("blame")
                .arg("--porcelain")
                .args(rest)
                .stdin(std::process::Stdio::null());
            let out = capture_command(command, GIT_CAPTURE_TIMEOUT, CaptureLimit::Complete(16 * 1024 * 1024))
                .ok()?;
            if !out.status.success() {
                return None;
            }
            let raw = String::from_utf8_lossy(&out.stdout);
            let lines = with alloc = alloc { blaze_git_meta::parse_blame_porcelain_in(&raw, 2000) };
            let lines = LinearGuard::new(lines, |v| v.drop_with_alloc_elems(alloc));
            if lines.is_empty() {
                return None;
            }
            let mut tbl = blaze_sh::Table::from_col_names(
                &["line", "commit", "author", "modified", "code", "summary", "email", "sha"],
                alloc,
            );
            tbl.set_col_display("commit", blaze_sh::ColDisplay::GitCommit);
            tbl.set_col_display("author", blaze_sh::ColDisplay::GitAuthor);
            tbl.set_col_display("modified", blaze_sh::ColDisplay::HumanTime);
            tbl.hide_col_by_name("summary");
            tbl.hide_col_by_name("email");
            tbl.hide_col_by_name("sha");
            tbl.default_grid = false;

            let mut author_date = commit_authors(cwd);
            for bl in lines.as_slice() {
                let email = bl.author_email.as_str();
                let dt_val = author_date(email, bl.full_sha.as_str(), bl.author_time_secs);
                tbl.push_row_values(&[
                    blaze_sh::Value::Int(i64::from(bl.line_no)),
                    blaze_sh::Value::string(bl.short_sha.as_str(), alloc),
                    blaze_sh::Value::string(bl.author_name.as_str(), alloc),
                    dt_val,
                    blaze_sh::Value::string(bl.code.as_str(), alloc),
                    blaze_sh::Value::string(bl.summary.as_str(), alloc),
                    blaze_sh::Value::string(email, alloc),
                    blaze_sh::Value::string(bl.full_sha.as_str(), alloc),
                ]);
            }
            Some(blaze_sh::Value::Table(tbl))
        }
        "log" => {
            // Intercept plain `git log` / `bgit log` (and optional `-n N` / `-N`) when backed by
            // an existing `.bgit` store -> rich interactive commit table with avatars!
            let mut limit = 30usize;
            match rest {
                [] => {}
                ["-n", n] => limit = n.parse().ok()?,
                [tok] => {
                    let d = tok.strip_prefix("-n").or_else(|| tok.strip_prefix('-'))?;
                    if d.is_empty() || !d.bytes().all(|b| b.is_ascii_digit()) {
                        return None;
                    }
                    limit = d.parse().ok()?;
                }
                _ => return None,
            }
            if limit > 4096 {
                return None;
            }
            let entries = bgit::query_log_entries(Path::new(cwd), "HEAD", limit, alloc).ok()??;
            if entries.is_empty() {
                return None;
            }
            let mut tbl = blaze_sh::Table::from_col_names(
                &["commit", "author", "modified", "summary", "email", "sha"],
                alloc,
            );
            tbl.set_col_display("commit", blaze_sh::ColDisplay::GitCommit);
            tbl.set_col_display("author", blaze_sh::ColDisplay::GitAuthor);
            tbl.set_col_display("modified", blaze_sh::ColDisplay::HumanTime);
            tbl.hide_col_by_name("email");
            tbl.hide_col_by_name("sha");
            tbl.default_grid = false;

            let mut author_date = commit_authors(cwd);
            for e in &entries {
                let dt_val = author_date(&e.author_email, &e.oid, e.timestamp_secs);
                tbl.push_row_values(&[
                    blaze_sh::Value::string(&e.short_oid, alloc),
                    blaze_sh::Value::string(&e.author_name, alloc),
                    dt_val,
                    blaze_sh::Value::string(&e.subject, alloc),
                    blaze_sh::Value::string(&e.author_email, alloc),
                    blaze_sh::Value::string(&e.oid, alloc),
                ]);
            }
            Some(blaze_sh::Value::Table(tbl))
        }
        "worktree" | "wt" if matches!(rest, ["list"] | ["ls"]) => {
            let wts = bgit::query_worktrees(Path::new(cwd), alloc).ok()??;
            let mut tbl = blaze_sh::Table::from_col_names(
                &["path", "branch", "tracks", "commit", "mode", "policy"],
                alloc,
            );
            tbl.set_col_display("path", blaze_sh::ColDisplay::FileEntry);
            tbl.set_col_display("commit", blaze_sh::ColDisplay::GitCommit);
            tbl.default_grid = false;
            for wt in &wts {
                tbl.push_row_values(&[
                    blaze_sh::Value::string(&wt.path, alloc),
                    blaze_sh::Value::string(&wt.branch, alloc),
                    blaze_sh::Value::string(&wt.track_branch, alloc),
                    blaze_sh::Value::string(&wt.head_short, alloc),
                    blaze_sh::Value::string(if wt.is_vfs { "vfs" } else { "disk" }, alloc),
                    blaze_sh::Value::string(
                        if wt.auto_delete_on_merge { "auto-delete" } else { "keep" },
                        alloc,
                    ),
                ]);
            }
            Some(blaze_sh::Value::Table(tbl))
        }
        "branch" | "br"
            if matches!(
                rest,
                [] | ["-v"]
                    | ["-vv"]
                    | ["--verbose"]
                    | ["-a"]
                    | ["--all"]
                    | ["-r"]
                    | ["--remotes"]
                    | ["-av"]
                    | ["-va"]
                    | ["-rv"]
                    | ["-vr"]
            ) =>
        {
            let include_all = rest.iter().any(|&a| matches!(a, "-a" | "--all" | "-av" | "-va"));
            let remotes_only =
                rest.iter().any(|&a| matches!(a, "-r" | "--remotes" | "-rv" | "-vr"));
            let branches =
                bgit::query_branches(Path::new(cwd), include_all, remotes_only, alloc).ok()??;
            if branches.is_empty() {
                return None;
            }
            let mut tbl = blaze_sh::Table::from_col_names(
                &["active", "branch", "commit", "summary", "sha"],
                alloc,
            );
            tbl.set_col_display("commit", blaze_sh::ColDisplay::GitCommit);
            tbl.hide_col_by_name("sha");
            tbl.default_grid = false;
            for br in &branches {
                tbl.push_row_values(&[
                    blaze_sh::Value::string(if br.is_current { "*" } else { "" }, alloc),
                    blaze_sh::Value::string(&br.name, alloc),
                    blaze_sh::Value::string(&br.short_oid, alloc),
                    blaze_sh::Value::string(&br.subject, alloc),
                    blaze_sh::Value::string(&br.oid, alloc),
                ]);
            }
            Some(blaze_sh::Value::Table(tbl))
        }
        "diff" | "df"
            if matches!(
                rest,
                ["--stat"]
                    | ["--staged", "--stat"]
                    | ["--cached", "--stat"]
                    | ["--stat", "--staged"]
                    | ["--stat", "--cached"]
            ) =>
        {
            let cwd_path = Path::new(cwd);
            if let Err(error) = bgit::ensure_fsmonitor_watching(cwd_path) {
                eprintln!("blaze-shell: the fsmonitor of {cwd} did not start: {error}");
                return None;
            }
            let staged = rest.iter().any(|&a| matches!(a, "--staged" | "--cached"));
            let rows = bgit::query_diff_stat(cwd_path, staged, alloc).ok()??;
            if rows.is_empty() {
                return None;
            }
            let mut tbl = blaze_sh::Table::from_col_names(
                &["status", "path", "added", "removed", "changes"],
                alloc,
            );
            tbl.set_col_display("path", blaze_sh::ColDisplay::FileEntry);
            tbl.default_grid = false;
            for r in &rows {
                let mut st_buf = [0; 4];
                let st_str = r.status.encode_utf8(&mut st_buf);
                // Round to the nearest cell without losing precision on large diffs.
                let added = u128::from(crate::usize_to_u64(r.insertions));
                let removed = u128::from(crate::usize_to_u64(r.deletions));
                let scale = (added + removed).max(24);
                let cells = |count: u128| usize::try_from((count * 24 + scale / 2) / scale).unwrap_or(24);
                let plus_n = cells(added).min(24);
                let minus_n = cells(removed).min(24 - plus_n);
                let bar = format!("{}{}", "+".repeat(plus_n), "-".repeat(minus_n));
                tbl.push_row_values(&[
                    blaze_sh::Value::string(st_str, alloc),
                    blaze_sh::Value::string(&r.path, alloc),
                    blaze_sh::Value::Int(i64::try_from(r.insertions).unwrap_or(i64::MAX)),
                    blaze_sh::Value::Int(i64::try_from(r.deletions).unwrap_or(i64::MAX)),
                    blaze_sh::Value::string(&bar, alloc),
                ]);
            }
            Some(blaze_sh::Value::Table(tbl))
        }
        _ => None,
    }
}

/// Per-entry Git tracking / dirty status for `ls` grids and tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GitFileStatus {
    Tracked,
    Modified,
    Staged,
    Untracked,
    Deleted,
    Conflicted,
    Ignored,
}

impl GitFileStatus {
    /// Short single-char status tag (`None` for clean tracked/ignored entries).
    pub const fn tag(self) -> Option<&'static str> {
        match self {
            Self::Conflicted => Some("!"),
            Self::Modified => Some("M"),
            Self::Staged => Some("+"),
            Self::Deleted => Some("D"),
            Self::Untracked => Some("?"),
            Self::Tracked | Self::Ignored => None,
        }
    }

    const fn severity(self) -> u8 {
        match self {
            Self::Conflicted => 5,
            Self::Modified => 4,
            Self::Staged => 3,
            Self::Deleted => 2,
            Self::Untracked => 1,
            Self::Tracked | Self::Ignored => 0,
        }
    }

    fn from_tag(tag: &str) -> Self {
        match tag {
            "!" => Self::Conflicted,
            "M" => Self::Modified,
            "+" => Self::Staged,
            "D" => Self::Deleted,
            "?" => Self::Untracked,
            _ => Self::Tracked,
        }
    }
}

struct CachedIndexPaths {
    mtime_ns: u128,
    len: u64,
    /// Lexicographically sorted worktree-relative tracked file paths from `.git/index`.
    paths: Arc<Vec<String>>,
}

fn load_cached_index_paths(git_dir: &Path) -> Option<Arc<Vec<String>>> {
    use std::collections::HashMap;
    use std::sync::OnceLock;
    use std::time::UNIX_EPOCH;

    static CACHE: OnceLock<Mutex<HashMap<PathBuf, CachedIndexPaths>>> = OnceLock::new();

    let index_path = git_dir.join("index");
    let meta = fs::metadata(&index_path).ok()?;
    let len = meta.len();
    let mtime_ns = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0, |d| d.as_nanos());

    let map = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = map.lock() {
        if let Some(hit) = guard.get(git_dir).filter(|h| h.mtime_ns == mtime_ns && h.len == len) {
            return Some(Arc::clone(&hit.paths));
        }
    }

    let bytes = read_limited(&index_path, MAX_INDEX_BYTES).ok()?;
    let parsed = blaze_git::index::parse_index(&bytes, blaze_git::Limits::SHIPPED, Alloc::global(), NoPlant).ok()?;
    let mut paths = Vec::with_capacity(parsed.entries.len().min(65_536));
    for entry in parsed.entries.iter() {
        if let Some(p) = parsed.path_str(entry) {
            paths.push(p.to_owned());
        }
    }
    let arc = Arc::new(paths);
    if let Ok(mut guard) = map.lock() {
        if guard.len() > 16 {
            guard.clear();
        }
        guard.insert(git_dir.to_path_buf(), CachedIndexPaths { mtime_ns, len, paths: Arc::clone(&arc) });
    }
    Some(arc)
}

fn repo_relative_dir(work_tree: &Path, dir: &Path) -> Option<String> {
    let rel = dir.strip_prefix(work_tree).ok().or_else(|| {
        let cw = fs::canonicalize(work_tree).ok()?;
        let cd = fs::canonicalize(dir).ok()?;
        cd.strip_prefix(&cw).ok().map(Path::to_path_buf).and_then(|_| None)
    });
    if let Some(r) = rel {
        let s = r.to_string_lossy().replace('\\', "/");
        return Some(s.trim_matches('/').to_owned());
    }
    let cw = fs::canonicalize(work_tree).ok()?;
    let cd = fs::canonicalize(dir).ok()?;
    let r = cd.strip_prefix(&cw).ok()?;
    let s = r.to_string_lossy().replace('\\', "/");
    Some(s.trim_matches('/').to_owned())
}

fn paths_dir_range(paths: &[String], dir: &str) -> core::ops::Range<usize> {
    if dir.is_empty() {
        return 0..paths.len();
    }
    let start = paths.partition_point(|p| {
        p.bytes().cmp(dir.bytes().chain(std::iter::once(b'/'))).is_lt()
    });
    let end = start
        + paths.get(start..).unwrap_or_default().partition_point(|p| {
            p.strip_prefix(dir).is_some_and(|rest| rest.starts_with('/'))
        });
    start..end
}

/// Return git-tracked subfolder paths strictly beneath `search_dir` (e.g. `src/main.rs`) for
/// lower-priority recursive fuzzy file completion inside git repositories (zero subprocesses!).
pub fn git_tracked_subpaths(search_dir: &Path, dirs_only: bool, max_results: usize) -> Option<Vec<String>> {
    if max_results == 0 {
        return Some(Vec::new());
    }
    let dir_str = search_dir.to_str()?;
    let head = read_git_head(dir_str)?;
    let paths = load_cached_index_paths(&head.git_dir)?;
    let rel_dir = repo_relative_dir(&head.work_tree, search_dir)?;
    let entries = paths.get(paths_dir_range(&paths, &rel_dir))?;
    let strip_len = if rel_dir.is_empty() { 0 } else { rel_dir.len() + 1 };

    let mut out = Vec::new();
    if dirs_only {
        let mut seen = std::collections::HashSet::new();
        for p in entries {
            let rel = p.get(strip_len..)?;
            // Collect nested directories (`a/b/`, `a/b/c/`), skipping top-level dirs already from read_dir.
            for (end, _) in rel.match_indices('/').skip(1) {
                let sub = rel.get(..end)?;
                if seen.insert(sub.to_owned()) {
                    out.push(format!("{sub}/"));
                    if out.len() >= max_results {
                        return Some(out);
                    }
                }
            }
        }
    } else {
        for p in entries {
            let rel = p.get(strip_len..)?;
            if rel.contains('/') {
                out.push(rel.to_owned());
                if out.len() >= max_results {
                    break;
                }
            }
        }
    }
    Some(out)
}

/// Classify every `ls` entry `(name, is_dir)` inside `dir` against the enclosing git repository's
/// `.git/index`, `.gitignore` stack, and working-tree status (zero subprocesses, cached).
/// Returns `None` when `dir` is not inside a git repository.
pub fn git_ls_entry_statuses(
    dir: &Path,
    entries: &[(String, bool)],
    hint: Option<&GitStatusSummary>,
) -> Option<Vec<GitFileStatus>> {
    use std::collections::HashMap;
    use std::sync::OnceLock;
    use std::time::{Duration, Instant};

    let dir_str = dir.to_str()?;
    let head = read_git_head(dir_str)?;
    let rel_dir = repo_relative_dir(&head.work_tree, dir)?;
    let index_paths = load_cached_index_paths(&head.git_dir);

    // Use the block's captured GitStatusSummary when available; otherwise cache a quick query
    // for 750ms per worktree so 60-120fps layout frames never re-scan disk.
    let owned_summary: Option<GitStatusSummary> = if hint.is_some() {
        None
    } else {
        static STATUS_CACHE: OnceLock<Mutex<HashMap<PathBuf, (Instant, Option<GitStatusSummary>)>>> =
            OnceLock::new();
        let cache = STATUS_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
        let cached = cache.lock().ok().and_then(|g| {
            g.get(&head.work_tree)
                .filter(|(t, _)| t.elapsed() < Duration::from_millis(750))
                .map(|(_, s)| s.clone())
        });
        if let Some(hit) = cached {
            hit
        } else {
            let fresh = query_blaze_git_status(dir_str);
            if let Ok(mut g) = cache.lock() {
                if g.len() > 16 {
                    g.clear();
                }
                g.insert(head.work_tree.clone(), (Instant::now(), fresh.clone()));
            }
            fresh
        }
    };
    let status_ref = hint.or(owned_summary.as_ref());

    // Build IgnoreStack from global ignore, `.git/info/exclude`, and `.gitignore` chain down to `dir`.
    let alloc = Alloc::global();
    let mut ignore = blaze_git::ignore::IgnoreStack::new(blaze_git::Limits::SHIPPED, alloc);
    if let Ok(home) = std::env::var("HOME") {
        if let Ok(bytes) = read_limited(Path::new(&home).join(".config/git/ignore"), MAX_IGNORE_BYTES) {
            ignore.set_global_exclude(&bytes, NoPlant);
        }
    }
    if let Ok(bytes) = read_limited(head.common_dir.join("info/exclude"), MAX_IGNORE_BYTES) {
        ignore.set_info_exclude(&bytes, NoPlant);
    }
    if let Ok(bytes) = read_limited(head.work_tree.join(".gitignore"), MAX_IGNORE_BYTES) {
        ignore.add_folder_gitignore("", &bytes, NoPlant);
    }
    if !rel_dir.is_empty() {
        let mut accum = String::new();
        for part in rel_dir.split('/') {
            if !accum.is_empty() {
                accum.push('/');
            }
            accum.push_str(part);
            if let Ok(bytes) = read_limited(head.work_tree.join(&accum).join(".gitignore"), MAX_IGNORE_BYTES) {
                ignore.add_folder_gitignore(&accum, &bytes, NoPlant);
            }
        }
    }

    let changed = status_ref.map(|s| s.changed_files.as_slice()).unwrap_or(&[]);
    let mut out = Vec::with_capacity(entries.len().min(65_536));

    for (raw_name, is_dir) in entries {
        let name = raw_name.trim_end_matches('/');
        if name == ".git" {
            out.push(GitFileStatus::Ignored);
            continue;
        }
        let repo_rel = if rel_dir.is_empty() {
            name.to_owned()
        } else {
            format!("{rel_dir}/{name}")
        };

        // 1. Check dirty/staged/untracked working-tree changes (bubbling up onto parent dirs).
        let mut best_dirty: Option<GitFileStatus> = None;
        if *is_dir {
            let prefix = format!("{repo_rel}/");
            for (p, _, tag) in changed {
                if p == &repo_rel || p.starts_with(&prefix) {
                    let st = GitFileStatus::from_tag(tag);
                    if best_dirty.map_or(true, |cur| st.severity() > cur.severity()) {
                        best_dirty = Some(st);
                    }
                }
            }
        } else {
            for (p, _, tag) in changed {
                if p == &repo_rel {
                    let st = GitFileStatus::from_tag(tag);
                    if best_dirty.map_or(true, |cur| st.severity() > cur.severity()) {
                        best_dirty = Some(st);
                    }
                }
            }
        }
        if let Some(st) = best_dirty {
            out.push(st);
            continue;
        }

        // 2. Check `.git/index` tracked membership (`O(log N)` binary search).
        let tracked = if let Some(ref paths) = index_paths {
            if *is_dir {
                !paths_dir_range(paths, &repo_rel).is_empty()
            } else {
                paths.binary_search(&repo_rel).is_ok()
            }
        } else {
            false
        };
        if tracked {
            out.push(GitFileStatus::Tracked);
            continue;
        }

        // 3. Not tracked in `.git/index`: distinguish `.gitignore`d artifacts (`target/`) vs untracked.
        if ignore.is_ignored(&repo_rel, *is_dir) {
            out.push(GitFileStatus::Ignored);
        } else {
            out.push(GitFileStatus::Untracked);
        }
    }

    Some(out)
}

#[cfg(test)]
mod tests {
    use super::{
        classify_changed_file_kind, parse_git_diff_numstat, path_from_cwd, query_blaze_git_status,
        status_label_for_tag,
    };
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Stdio};
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn status_paths_are_named_from_the_current_folder() {
        let tree = Path::new("/repo");
        let from = |cwd: &str, rel: &str| path_from_cwd(tree, Path::new(cwd), rel);
        let shown = |cwd: &str, rel: &str| from(cwd, rel).to_string_lossy().into_owned();
        assert_eq!(shown("/repo", "crates/shell/src/view.rs"), "crates/shell/src/view.rs");
        assert_eq!(shown("/repo/crates/shell", "crates/shell/src/view.rs"), "src/view.rs");
        assert_eq!(shown("/repo/crates/shell", "crates/sh/src/lib.rs"), "../sh/src/lib.rs");
        assert_eq!(shown("/repo/crates/shell", "README.md"), "../../README.md");
        // A file named like the folder it sits beside is not that folder.
        assert_eq!(shown("/repo/crates", "crates"), "../crates");
        assert_eq!(shown("/repo/crates/new", "crates/new/"), "./");
        assert_eq!(shown("/elsewhere", "a.rs"), "/repo/a.rs");
    }

    fn make_temp_repo(tag: &str) -> std::io::Result<PathBuf> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "blaze-shell-prompt-{tag}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(dir)
    }

    fn run_git(dir: &Path, args: &[&str]) -> std::io::Result<()> {
        let st = Command::new("git")
            .arg("-C")
            .arg(dir)
            .args(args)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()?;
        assert!(st.success(), "git {args:?} failed");
        Ok(())
    }

    #[test]
    fn parse_numstat_handles_text_and_binary() {
        let raw = "12\t3\tsrc/prompt.rs\n-\t-\tassets/logo.png\n0\t5\told.md\r\n\n";
        let map = parse_git_diff_numstat(raw);
        assert_eq!(map.get("src/prompt.rs"), Some(&(12, 3)));
        assert_eq!(map.get("old.md"), Some(&(0, 5)));
        assert!(!map.contains_key("assets/logo.png"));
        assert_eq!(status_label_for_tag("+"), "staged");
        assert_eq!(status_label_for_tag("M"), "modified");
        assert_eq!(status_label_for_tag("D"), "deleted");
        assert_eq!(status_label_for_tag("?"), "untracked");
        assert_eq!(status_label_for_tag("!"), "conflict");
    }

    #[test]
    fn changed_details_populates_status_kind_size_and_diff_stats() -> std::io::Result<()> {
        let dir = make_temp_repo("changed-details")?;
        run_git(&dir, &["init", "-q", "-b", "main"])?;
        run_git(&dir, &["config", "user.email", "test@blaze.dev"])?;
        run_git(&dir, &["config", "user.name", "Blaze Test"])?;

        fs::create_dir_all(dir.join("src"))?;
        fs::write(dir.join("src/lib.rs"), "pub fn a() {}\npub fn b() {}\n")?;
        fs::write(dir.join("config.toml"), "mode = \"slow\"\n")?;
        fs::write(dir.join("old.md"), "# old doc\n")?;
        run_git(&dir, &["add", "."])?;
        run_git(&dir, &["commit", "-q", "-m", "init"])?;

        // 1. Untracked-only snapshot first (verifies 0ms no-git-diff path too).
        fs::write(dir.join("k3-meta.install.lock"), "v1\n")?;
        fs::write(dir.join("local-bf16.env"), "MODEL=bf16\n")?;
        let Some(cwd) = dir.to_str() else { panic!("non-UTF-8 fixture path {dir:?}") };
        let Some(untracked_only) = query_blaze_git_status(cwd) else {
            panic!("missing git status");
        };
        assert_eq!(untracked_only.changed_details.len(), 2);
        let Some(lock) = untracked_only
            .changed_details
            .iter()
            .find(|d| d.path == "k3-meta.install.lock") else {
            panic!("missing lock detail");
        };
        assert_eq!(lock.tag, "?");
        assert_eq!(lock.status_label, "untracked");
        assert_eq!(lock.kind_label, "Lockfile");
        assert_eq!(lock.size_bytes, Some(3));
        assert_eq!(lock.added_lines, None);
        assert_eq!(lock.deleted_lines, None);

        let Some(env) = untracked_only
            .changed_details
            .iter()
            .find(|d| d.path == "local-bf16.env") else {
            panic!("missing env detail");
        };
        assert_eq!(env.tag, "?");
        assert_eq!(env.status_label, "untracked");
        assert_eq!(env.kind_label, "Env");
        assert_eq!(env.size_bytes, Some(11));
        assert_eq!(env.added_lines, None);
        assert_eq!(env.deleted_lines, None);

        // 2. Mix tracked modified, deleted, and untracked files.
        fs::write(
            dir.join("src/lib.rs"),
            "pub fn a() {}\npub fn c() {}\npub fn d() {}\n",
        )?;
        fs::write(dir.join("config.toml"), "mode = \"fast\"\nworkers = 8\n")?;
        fs::remove_file(dir.join("old.md"))?;

        let Some(mixed) = query_blaze_git_status(cwd) else {
            panic!("missing mixed git status");
        };
        assert_eq!(mixed.changed_details.len(), mixed.changed_files.len());

        let Some(modified) = mixed
            .changed_details
            .iter()
            .find(|d| d.path == "src/lib.rs") else {
            panic!("missing modified lib.rs");
        };
        assert_eq!(modified.tag, "M");
        assert_eq!(modified.status_label, "modified");
        assert_eq!(modified.kind_label, "Rust");
        assert!(modified.size_bytes.is_some_and(|n| n > 0));
        assert_eq!(modified.added_lines, Some(2));
        assert_eq!(modified.deleted_lines, Some(1));

        let Some(toml) = mixed
            .changed_details
            .iter()
            .find(|d| d.path == "config.toml") else {
            panic!("missing modified config.toml");
        };
        assert_eq!(toml.tag, "M");
        assert_eq!(toml.status_label, "modified");
        assert_eq!(toml.kind_label, "TOML");
        assert!(toml.size_bytes.is_some_and(|n| n > 0));
        assert_eq!(toml.added_lines, Some(2));
        assert_eq!(toml.deleted_lines, Some(1));

        assert_eq!(mixed.deleted, 1);
        assert_eq!(
            classify_changed_file_kind(&dir.join("old.md"), "old.md"),
            "Markdown"
        );
        assert_eq!(
            classify_changed_file_kind(&dir.join("deleted_noext"), "deleted_noext"),
            "File"
        );

        fs::remove_dir_all(&dir)
    }

    #[test]
    fn branch_relation_reports_divergence_and_common_ancestor() -> std::io::Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "blaze_shell_branch_rel_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;

        let run_git = |args: &[&str]| -> std::io::Result<()> {
            let status = Command::new("git")
                .current_dir(&dir)
                .env("GIT_AUTHOR_NAME", "Blaze")
                .env("GIT_AUTHOR_EMAIL", "blaze@example.com")
                .env("GIT_COMMITTER_NAME", "Blaze")
                .env("GIT_COMMITTER_EMAIL", "blaze@example.com")
                .args(args)
                .status()?;
            assert!(status.success(), "git {args:?} failed");
            Ok(())
        };

        run_git(&["init", "-q", "-b", "main"])?;
        fs::write(dir.join("a.txt"), "base\n")?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-q", "-m", "common base commit"])?;

        // Create feature branch with 2 commits ahead of common base.
        run_git(&["switch", "-q", "-c", "feat/demo"])?;
        fs::write(dir.join("feat1.txt"), "1\n2\n3\n")?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-q", "-m", "feat commit one"])?;
        fs::write(dir.join("a.txt"), "updated\nmore\n")?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-q", "-m", "feat commit two"])?;

        // Advance `main` by 1 commit so `feat/demo` is 2 ahead, 1 behind `main`.
        run_git(&["switch", "-q", "main"])?;
        fs::write(dir.join("main2.txt"), "m\n")?;
        run_git(&["add", "."])?;
        run_git(&["commit", "-q", "-m", "main moved ahead"])?;

        // Switch back to `feat/demo` and verify `query_blaze_git_status` populates `branch_relation`.
        run_git(&["switch", "-q", "feat/demo"])?;
        let Some(cwd) = dir.to_str() else { panic!("non-UTF-8 fixture path {dir:?}") };
        let Some(st) = query_blaze_git_status(cwd) else {
            panic!("missing git status");
        };
        let Some(rel) = st.branch_relation else {
            panic!("missing branch relation vs main");
        };
        assert_eq!(rel.base_ref, "main");
        assert_eq!(rel.ahead, 2);
        assert_eq!(rel.behind, 1);
        assert_eq!(rel.total_added, 5);
        assert_eq!(rel.total_deleted, 1);
        assert_eq!(rel.total_files, 2);
        assert!(!rel.merge_base_short.is_empty());
        assert!(rel.merge_base_time_secs > 0);
        assert_eq!(rel.merge_base_subject, "common base commit");
        assert_eq!(rel.ahead_commits.len(), 2);
        assert_eq!(rel.ahead_commits[0].subject, "feat commit two");
        assert_eq!(rel.ahead_commits[0].added_lines, 2);
        assert_eq!(rel.ahead_commits[0].deleted_lines, 1);
        assert_eq!(rel.ahead_commits[1].subject, "feat commit one");
        assert_eq!(rel.ahead_commits[1].added_lines, 3);
        assert_eq!(rel.ahead_commits[1].deleted_lines, 0);
        assert_eq!(rel.behind_commits.len(), 1);
        assert_eq!(rel.behind_commits[0].subject, "main moved ahead");
        assert_eq!(rel.behind_commits[0].added_lines, 1);
        assert_eq!(rel.behind_commits[0].deleted_lines, 0);

        // Second call hits the in-process OID cache and returns the exact same relation.
        let Some(st2) = query_blaze_git_status(cwd) else {
            panic!("missing cached git status");
        };
        assert_eq!(st2.branch_relation, Some(rel));

        fs::remove_dir_all(&dir)
    }
}
