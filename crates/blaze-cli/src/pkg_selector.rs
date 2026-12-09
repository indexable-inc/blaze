//! Shared workspace package-graph discovery, sans-IO git `changed()` detection, and composable
//! `-p <SPEC>` query expansion (Rule 30: one home shared by `blaze query`, `check`, `build`,
//! `run`, and `test`).
//!
//! Zero-IO fast path: when every `-p` argument satisfies [`is_plain_package_name`] (e.g.
//! `-p blaze-cli`), [`expand_package_specs`] returns [`ExpandedPackages::Plain`] without reading
//! `Cargo.toml` or `.git`. When any `-p` argument uses glob or query syntax (`blaze-*`,
//! `deps(blaze-cli)`, `rdeps(changed()) - blaze-gui`), the workspace graph is loaded once via
//! `bstd::fs::Dir` and git status is inspected via `blaze_build_script::git::answer` ONLY when
//! [`QueryExpr::uses_changed`] is `true`.

use blaze_build_script::git::{self, FileKind, FileStat, GitFiles, Question, Vcs};
use blaze_own::{AString, AVec, Alloc, Box as OwnBox, String as OwnString, Vec as OwnVec};
use blaze_ws_query::parser::is_plain_package_name;
use blaze_ws_query::{
    EvalContext, QueryExpr, QueryResult, WorkspaceGraph, evaluate, glob_match, parse_query,
    parse_workspace_excludes, parse_workspace_members,
};
use bstd::Cx;
use bstd::fs::{Dir, EntryKind, FsError, FsKind, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use crate::CliError;

/// Maximum workspace member manifests scanned when building the package graph (Rule 18).
pub(crate) const MAX_WORKSPACE_MEMBERS: usize = 512;

/// Maximum bytes read from any single `Cargo.toml` manifest.
pub(crate) const MAX_MANIFEST_BYTES: usize = 256 * 1024;

#[derive(Clone, Copy)]
enum Ignore {
    ManifestScanIo,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::ManifestScanIo => {
                "pkg-selector-manifest-scan-io: workspace member manifest or directory was absent or unreadable while building the package graph"
            }
        }
    }
}

/// Result of expanding `-p <SPEC>` selector arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ExpandedPackages<'f> {
    /// Every `-p` spec is a plain literal package name (zero-IO fast path; caller keeps its raw
    /// `-p` names verbatim).
    Plain,
    /// At least one `-p` spec used glob or query syntax and was expanded against the workspace
    /// graph into a sorted, deduplicated slice of matching workspace package names.
    Query {
        packages: &'f [&'f str],
        total_members: usize,
    },
}

/// Reads a single UTF-8 file up to `max_bytes` from `root` into `alloc`, reusing `read_buf`.
/// Returns `None` if the path is invalid, absent, a directory, larger than `max_bytes`,
/// non-UTF-8, or fails with an ignored scan IO error.
pub(crate) fn read_utf8_bounded<'a, W: bstd::error::Why>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    rel_path: &str,
    max_bytes: usize,
    read_buf: &mut Bytes<'_>,
    alloc: Alloc<'a>,
    ignore: W,
) -> Option<OwnString<Alloc<'a>>> {
    let path = Path::new(rel_path).ok()?;
    match root.stat(cx, &path) {
        Ok(Some(meta)) if !meta.dir && usize::try_from(meta.len).is_ok_and(|n| n <= max_bytes) => {}
        Ok(_) => return None,
        Err(err) => {
            bstd::error::ignored(err, ignore);
            return None;
        }
    }
    read_buf.clear();
    match root.read_all(cx, &path, read_buf) {
        Ok(_) => core::str::from_utf8(read_buf.as_slice())
            .ok()
            .map(|text| OwnString::from_str_in(text, alloc)),
        Err(err) => {
            bstd::error::ignored(err, ignore);
            None
        }
    }
}

/// Loads the workspace package graph from `Cargo.toml` and all member manifests under `root`.
pub(crate) fn load_workspace_graph(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    read_buf: &mut Bytes<'_>,
    alloc: Alloc<'static>,
) -> Result<WorkspaceGraph<Alloc<'static>>, CliError> {
    let Some(root_toml) = read_utf8_bounded(
        cx,
        root,
        "Cargo.toml",
        MAX_MANIFEST_BYTES,
        read_buf,
        alloc,
        Ignore::ManifestScanIo,
    ) else {
        return Err(CliError::Text {
            what: "workspace query: no readable Cargo.toml found in workspace root",
        });
    };

    let mut graph = WorkspaceGraph::new_in(alloc);
    let _ = graph.add_cargo_toml("", root_toml.as_str(), alloc);

    let raw_members = parse_workspace_members(root_toml.as_str(), alloc);
    let raw_excludes = parse_workspace_excludes(root_toml.as_str(), alloc);
    let member_dirs = expand_member_dirs(
        cx,
        root,
        raw_members.as_slice(),
        raw_excludes.as_slice(),
        alloc,
    );

    let mut manifest_paths: OwnVec<OwnString<Alloc<'static>>, Alloc<'static>> =
        OwnVec::with_capacity_in(member_dirs.len(), alloc);
    for dir_name in member_dirs.as_slice() {
        let mut manifest_path = OwnString::with_capacity_in(dir_name.len() + 11, alloc);
        manifest_path.push_str(dir_name.as_str());
        manifest_path.push_str("/Cargo.toml");
        manifest_paths.push(manifest_path);
    }
    let mut path_refs: OwnVec<&str, Alloc<'static>> =
        OwnVec::with_capacity_in(manifest_paths.len(), alloc);
    for path in manifest_paths.as_slice() {
        path_refs.push(path.as_str());
    }

    let mut loader = crate::source_io::WorkspaceSourceLoader::open(cx, root);
    let mut total_manifest_bytes = 0usize;
    let max_total = MAX_MANIFEST_BYTES.saturating_mul(MAX_WORKSPACE_MEMBERS);
    loader.read_batch_utf8_lenient(
        cx,
        path_refs.as_slice(),
        MAX_MANIFEST_BYTES,
        max_total,
        &mut total_manifest_bytes,
        read_buf,
        Ignore::ManifestScanIo,
        |idx, toml| {
            if let Some(dir_name) = member_dirs.as_slice().get(idx) {
                let _ = graph.add_cargo_toml(dir_name.as_str(), toml, alloc);
            }
        },
    );

    Ok(graph)
}

/// Expands `[workspace].members` entries (including single-level `dir/*` globs) while applying
/// `[workspace].exclude` patterns (with explicit member entries overriding excludes, matching
/// Cargo semantics).
pub(crate) fn expand_member_dirs(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    members: &[OwnString<Alloc<'static>>],
    excludes: &[OwnString<Alloc<'static>>],
    alloc: Alloc<'static>,
) -> OwnVec<OwnString<Alloc<'static>>, Alloc<'static>> {
    let mut dirs = OwnVec::new_in(alloc);

    let is_excluded = |candidate: &str| -> bool {
        excludes.iter().any(|ex| {
            let pat = ex.as_str().trim_start_matches("./").trim_end_matches('/');
            !pat.is_empty() && (pat == candidate || glob_match(pat, candidate))
        })
    };

    for raw in members {
        if dirs.len() >= MAX_WORKSPACE_MEMBERS {
            break;
        }
        let clean = raw.as_str().trim_start_matches("./").trim_end_matches('/');
        if clean.is_empty() || clean == "." {
            continue;
        }
        if let Some(parent) = clean.strip_suffix("/*") {
            if parent.contains('*') || parent.contains('?') || parent.contains('[') {
                continue;
            }
            let Ok(parent_path) = Path::new(parent) else {
                continue;
            };
            let entries = match root.entries(cx, &parent_path) {
                Ok(Some(e)) => e,
                Ok(None) => continue,
                Err(err) => {
                    bstd::error::ignored(err, Ignore::ManifestScanIo);
                    continue;
                }
            };
            for i in 0..entries.len() {
                if dirs.len() >= MAX_WORKSPACE_MEMBERS {
                    break;
                }
                if entries.kind(i) != EntryKind::Dir {
                    continue;
                }
                let mut member = OwnString::with_capacity_in(parent.len() + 1 + entries.name(i).len(), alloc);
                member.push_str(parent);
                member.push('/');
                member.push_str(entries.name(i));
                if !is_excluded(member.as_str())
                    && !dirs.as_slice().iter().any(|d: &OwnString<Alloc<'_>>| d.as_str() == member.as_str())
                {
                    dirs.push(member);
                }
            }
        } else if !clean.contains('*')
            && !clean.contains('?')
            && !clean.contains('[')
            && Path::new(clean).is_ok()
            && !dirs.as_slice().iter().any(|d| d.as_str() == clean)
        {
            // Explicit member entries override workspace `exclude` (matching Cargo semantics),
            // while still enforcing relative workspace containment via `Path::new`.
            dirs.push(OwnString::from_str_in(clean, alloc));
        }
    }

    dirs
}

/// Sans-IO [`GitFiles`] adapter over a checkout root [`Dir<ReadWrite>`], using `Dir::look` for
/// symlink-safe metadata (`mtime`, `ctime`, `ino`, `mode`) and `Dir::own_entries` for the root
/// directory so `blaze_build_script::git::answer(Question::Status { .. })` works identically on
/// real checkouts and `SimWorld` tests.
struct CheckoutGitFiles<'a> {
    cx: &'a Cx,
    root: &'a Dir<ReadWrite>,
    frame: &'a Frame,
    io_error: Option<FsError>,
}

impl<'a> CheckoutGitFiles<'a> {
    fn new(cx: &'a Cx, root: &'a Dir<ReadWrite>, frame: &'a Frame) -> Self {
        Self { cx, root, frame, io_error: None }
    }

    fn record_error(&mut self, err: FsError) {
        if self.io_error.is_none() {
            self.io_error = Some(err);
        }
    }

    fn plain_path(rel: &str) -> Option<Path> {
        let trimmed = rel.trim_start_matches("./");
        if trimmed.is_empty() || trimmed == "." {
            return None;
        }
        Path::new(trimmed).ok()
    }
}

impl GitFiles for CheckoutGitFiles<'_> {
    fn read(&mut self, rel: &str, into: &mut AVec<'_, u8>) -> bool {
        let Some(path) = Self::plain_path(rel) else {
            return false;
        };
        let meta = match self.root.stat(self.cx, &path) {
            Ok(Some(meta)) => meta,
            Ok(None) => return false,
            Err(err) if err.kind == FsKind::NotFound => return false,
            Err(err) => {
                self.record_error(err);
                return false;
            }
        };
        if meta.dir {
            return false;
        }
        let mut bytes = Bytes::new_in(self.frame, "pkg_selector git read");
        match self.root.read_all(self.cx, &path, &mut bytes) {
            Ok(_) => {
                into.extend_from_slice(bytes.as_slice());
                true
            }
            Err(err) if err.kind == FsKind::NotFound => false,
            Err(err) => {
                self.record_error(err);
                false
            }
        }
    }

    fn read_range(&mut self, rel: &str, at: u64, len: u64, into: &mut AVec<'_, u8>) -> bool {
        let Ok(count) = usize::try_from(len) else {
            return false;
        };
        let Some(path) = Self::plain_path(rel) else {
            return false;
        };
        let meta = match self.root.stat(self.cx, &path) {
            Ok(Some(meta)) => meta,
            Ok(None) => return false,
            Err(err) if err.kind == FsKind::NotFound => return false,
            Err(err) => {
                self.record_error(err);
                return false;
            }
        };
        if meta.dir || at.checked_add(len).is_none_or(|end| end > meta.len) {
            return false;
        }
        let file = match self.root.open_read(self.cx, &path) {
            Ok(file) => file,
            Err(err) if err.kind == FsKind::NotFound => return false,
            Err(err) => {
                self.record_error(err);
                return false;
            }
        };
        let mut bytes = Bytes::new_in(self.frame, "pkg_selector git read_range");
        match file.read_at(self.cx, at, count, &mut bytes) {
            Ok(read) if read == count => {
                into.extend_from_slice(bytes.as_slice());
                true
            }
            Ok(_) => false,
            Err(err) => {
                self.record_error(err);
                false
            }
        }
    }

    fn stat(&mut self, rel: &str) -> Option<FileStat> {
        let trimmed = rel.trim_start_matches("./");
        if trimmed.is_empty() || trimmed == "." {
            return Some(FileStat {
                kind: FileKind::Dir,
                size: 0,
                mtime: (0, 0),
                ctime: (0, 0),
                ino: 0,
                uid: 0,
                gid: 0,
                executable: true,
            });
        }
        let path = Path::new(trimmed).ok()?;
        let look_at = match self.root.look(self.cx, &path) {
            Ok(look_at) => look_at,
            Err(err) if err.kind == FsKind::NotFound => return None,
            Err(err) => {
                self.record_error(err);
                return None;
            }
        };
        let kind = match look_at.look.kind {
            EntryKind::File => FileKind::File,
            EntryKind::Dir => FileKind::Dir,
            EntryKind::Link => FileKind::Symlink,
            EntryKind::Other => FileKind::Other,
            EntryKind::Gone | EntryKind::Unknown => return None,
        };
        let split_ns = |ns: u64| -> (i64, u32) {
            let secs = i64::try_from(ns / 1_000_000_000).unwrap_or(0);
            let sub = u32::try_from(ns % 1_000_000_000).unwrap_or(0);
            (secs, sub)
        };
        Some(FileStat {
            kind,
            size: look_at.look.len,
            mtime: split_ns(look_at.look.modified_ns),
            ctime: split_ns(look_at.look.changed_ns),
            ino: look_at.look.ino,
            uid: 0,
            gid: 0,
            executable: (look_at.mode & 0o111) != 0,
        })
    }

    fn list<'a>(&mut self, rel: &str, alloc: Alloc<'a>, into: &mut AVec<'a, AString<'a>>) {
        let trimmed = rel.trim_start_matches("./").trim_end_matches('/');
        let listed = if trimmed.is_empty() || trimmed == "." {
            match self.root.own_entries(self.cx) {
                Ok(e) => e,
                Err(err) => {
                    self.record_error(err);
                    return;
                }
            }
        } else {
            let Ok(path) = Path::new(trimmed) else {
                return;
            };
            match self.root.entries(self.cx, &path) {
                Ok(Some(e)) => e,
                Ok(None) => return,
                Err(err) if err.kind == FsKind::NotFound => return,
                Err(err) => {
                    self.record_error(err);
                    return;
                }
            }
        };
        let start = into.len();
        for i in 0..listed.len() {
            into.push(OwnString::from_str_in(listed.name(i), alloc));
        }
        into[start..].sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    }

    fn within<'p>(&self, _path: &'p str) -> Option<&'p str> {
        None
    }
}

/// Strips optional git porcelain quoting (`"..."`) and basic C escapes (`\"`, `\\`) from a path.
fn unquote_porcelain<'a>(raw: &str, alloc: Alloc<'a>) -> AString<'a> {
    let bytes = raw.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'"' && bytes[bytes.len() - 1] == b'"' {
        let mut out = OwnString::with_capacity_in(bytes.len() - 2, alloc);
        let inner = &raw[1..raw.len() - 1];
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            if c == '\\' {
                match chars.next() {
                    Some('\\') => out.push('\\'),
                    Some('"') => out.push('"'),
                    Some('t') => out.push('\t'),
                    Some('n') => out.push('\n'),
                    Some(other) => {
                        out.push('\\');
                        out.push(other);
                    }
                    None => out.push('\\'),
                }
            } else {
                out.push(c);
            }
        }
        return out;
    }
    OwnString::from_str_in(raw, alloc)
}

/// Detects modified, staged, deleted, and untracked checkout-relative file paths using blaze's
/// pure sans-IO git status implementation (`blaze_build_script::git::answer`).
///
/// Fails with a typed [`CliError`] if `root` is not inside a readable git repository or if git
/// status cannot be evaluated (Rule 3: never silently return an empty list for `changed()`).
pub(crate) fn detect_changed_files<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, AString<'a>>, CliError> {
    let mut files = CheckoutGitFiles::new(cx, root, frame);
    let answer = git::answer(
        Question::Status { untracked: true, all: false },
        "",
        Vcs::Served,
        &mut files,
        alloc,
    );
    if let Some(io_err) = files.io_error {
        return Err(CliError::Fs(io_err));
    }
    let answer = answer.map_err(|refused| {
        CliError::UsageText(crate::format_usage_text(&format_args!(
            "`changed()` could not read git status: {refused:?}"
        )))
    })?;
    if answer.code != 0 {
        return Err(CliError::Usage(
            "`changed()` requires a git repository (no readable `.git` found in workspace root)",
        ));
    }

    let mut out: AVec<'a, AString<'a>> = OwnVec::new_in(alloc);
    for line in answer.stdout.lines() {
        if line.len() < 4 {
            continue;
        }
        let rest = &line[3..];
        if let Some((old, new)) = rest.split_once(" -> ") {
            out.push(unquote_porcelain(old, alloc));
            out.push(unquote_porcelain(new, alloc));
        } else {
            out.push(unquote_porcelain(rest, alloc));
        }
    }
    out.sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    out.dedup_by(|a, b| a.as_str() == b.as_str());
    Ok(out)
}

/// Expands `-p <SPEC>` package selectors into either [`ExpandedPackages::Plain`] (zero-IO fast
/// path when every spec is a plain package name) or [`ExpandedPackages::Query`] (evaluated
/// against the workspace package graph and, if `changed()` is referenced, git status).
///
/// Multiple `-p` specs are combined via set union (`|`). Source-only queries (`sigs`, `fields`,
/// `item`, `callers`, `tests`) are rejected with a typed error (Rule 3).
pub(crate) fn expand_package_specs<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    specs: &[&str],
    frame: &'f Frame,
    alloc: Alloc<'static>,
) -> Result<ExpandedPackages<'f>, CliError> {
    if specs.is_empty() || specs.iter().all(|spec| is_plain_package_name(spec)) {
        return Ok(ExpandedPackages::Plain);
    }

    let mut combined: Option<QueryExpr<Alloc<'static>>> = None;
    for &spec in specs {
        let expr = parse_query(spec, alloc)
            .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
        if expr.needs_sources() {
            return Err(CliError::Usage(
                "`-p` selector only accepts package-graph expressions (`pkg`, `deps`, `rdeps`, `changed`, globs, `|`, `&`, `-`); use `blaze query` for source queries",
            ));
        }
        combined = Some(match combined {
            None => expr,
            Some(prev) => QueryExpr::Union(
                OwnBox::new_in(prev, alloc),
                OwnBox::new_in(expr, alloc),
            ),
        });
    }
    let Some(expr) = combined else {
        return Ok(ExpandedPackages::Plain);
    };

    let mut read_buf = Bytes::new_in(frame, "pkg_selector manifest read");
    let graph = load_workspace_graph(cx, root, &mut read_buf, alloc)?;
    let changed_owned = if expr.uses_changed() {
        detect_changed_files(cx, root, frame, alloc)?
    } else {
        OwnVec::new_in(alloc)
    };
    let changed_refs = with alloc = alloc {
        let mut refs = crate::guarded::Scratch::with_capacity(changed_owned.len());
        for path in changed_owned.as_slice() {
            refs.push(path.as_str());
        }
        refs
    };

    let ctx = EvalContext {
        graph: &graph,
        files: &[],
        changed_files: changed_refs.as_slice(),
    };
    let result = evaluate(&expr, &ctx, alloc)
        .map_err(|err| CliError::UsageText(crate::format_usage_text(&err)))?;
    let QueryResult::Packages(hits) = result else {
        return Err(CliError::Usage(
            "`-p` selector must evaluate to a set of workspace packages",
        ));
    };

    let mut names: OwnVec<&'f str, &'f Frame> = OwnVec::with_capacity_in(hits.len(), frame);
    for hit in hits.as_slice() {
        let s: &'f str = OwnString::from_str_in(hit.name.as_str(), frame).into_bump_str();
        names.push(s);
    }
    names.sort_unstable();
    names.dedup();
    Ok(ExpandedPackages::Query {
        packages: names.into_bump_slice(),
        total_members: graph.packages.len(),
    })
}

#[cfg(test)]
mod tests {
    use blaze_git_fetch::{Kind as GitKind, Oid};
    use blaze_own::{String as OwnString, Vec as OwnVec};
    use bstd::fs::{Content, Dir, FsKind, ReadWrite};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::path::Path;

    use super::{ExpandedPackages, detect_changed_files, expand_package_specs};

    fn write_sim_file(cx: &bstd::Cx, root: &Dir<ReadWrite>, rel: &str, bytes: &[u8]) {
        let mut prefix = std::string::String::new();
        let parts: std::vec::Vec<&str> = rel.split('/').collect();
        for dir in &parts[..parts.len().saturating_sub(1)] {
            if !prefix.is_empty() {
                prefix.push('/');
            }
            prefix.push_str(dir);
            let p = Path::new(prefix.as_str()).expect("dir path");
            match root.make_dir_synced(cx, &p) {
                Ok(_) => {}
                Err(e) if e.kind == FsKind::Exists => {}
                Err(e) => panic!("mkdir {prefix}: {e:?}"),
            }
        }
        let p = Path::new(rel).expect("file path");
        root.publish_synced(cx, &p, Content::bytes(bytes)).expect("publish");
    }

    /// Wraps `payload` in a valid RFC 1950 zlib uncompressed stored block (for loose git objects).
    fn zlib_stored(payload: &[u8]) -> std::vec::Vec<u8> {
        assert!(payload.len() <= u16::MAX as usize);
        let len = payload.len() as u16;
        let mut out = std::vec::Vec::with_capacity(payload.len() + 11);
        out.extend_from_slice(&[0x78, 0x01, 0x01]);
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&(!len).to_le_bytes());
        out.extend_from_slice(payload);
        let mut s1: u32 = 1;
        let mut s2: u32 = 0;
        for &b in payload {
            s1 = (s1 + u32::from(b)) % 65_521;
            s2 = (s2 + s1) % 65_521;
        }
        let adler = (s2 << 16) | s1;
        out.extend_from_slice(&adler.to_be_bytes());
        out
    }

    const SAMPLE_ROOT_CARGO: &[u8] = br#"
[workspace]
members = ["crates/*"]
"#;
    const SAMPLE_CORE_CARGO: &[u8] = br#"
[package]
name = "blaze-core-pkg"
version = "0.1.0"
"#;
    const SAMPLE_CLI_CARGO: &[u8] = br#"
[package]
name = "blaze-cli-pkg"
version = "0.1.0"

[dependencies]
blaze-core-pkg = { path = "../core" }
"#;
    const SAMPLE_GUI_CARGO: &[u8] = br#"
[package]
name = "blaze-gui-pkg"
version = "0.1.0"

[dependencies]
blaze-core-pkg = { path = "../core" }
"#;

    fn setup_sample_workspace(cx: &bstd::Cx, root: &Dir<ReadWrite>) {
        write_sim_file(cx, root, "Cargo.toml", SAMPLE_ROOT_CARGO);
        write_sim_file(cx, root, "crates/core/Cargo.toml", SAMPLE_CORE_CARGO);
        write_sim_file(cx, root, "crates/cli/Cargo.toml", SAMPLE_CLI_CARGO);
        write_sim_file(cx, root, "crates/gui/Cargo.toml", SAMPLE_GUI_CARGO);
    }

    /// Initializes a minimal valid `.git` repository (HEAD, loose commit pointing to empty tree,
    /// and v2 `DIRC` index tracking all sample workspace manifests with matching `TREE` cache
    /// extension) inside `SimWorld` so subsequent untracked/modified files under a single crate
    /// resolve exclusively to that package.
    fn init_minimal_git_repo(cx: &bstd::Cx, root: &Dir<ReadWrite>) {
        let empty_tree = Oid::of(GitKind::Tree, b"");
        let tree_hex = empty_tree.hex();
        let tree_hex_str = core::str::from_utf8(&tree_hex).expect("hex");
        let commit_body = std::format!(
            "tree {tree_hex_str}\nauthor Test <t@example.com> 1700000000 +0000\ncommitter Test <t@example.com> 1700000000 +0000\n\ninit\n"
        );
        let commit_oid = Oid::of(GitKind::Commit, commit_body.as_bytes());
        let commit_hex = commit_oid.hex();
        let commit_hex_str = core::str::from_utf8(&commit_hex).expect("commit hex");

        let mut loose_raw = std::format!("commit {}\0", commit_body.len()).into_bytes();
        loose_raw.extend_from_slice(commit_body.as_bytes());
        let loose_zlib = zlib_stored(&loose_raw);
        let obj_path = std::format!(".git/objects/{}/{}", &commit_hex_str[..2], &commit_hex_str[2..]);

        write_sim_file(cx, root, ".git/HEAD", b"ref: refs/heads/main\n");
        write_sim_file(
            cx,
            root,
            ".git/refs/heads/main",
            std::format!("{commit_hex_str}\n").as_bytes(),
        );
        write_sim_file(cx, root, &obj_path, &loose_zlib);

        // Minimal v2 DIRC index tracking all four sample workspace manifests in sorted path order
        // (with matching TREE cache extension) so the initial workspace is clean and only newly
        // added/edited files under `crates/cli/` resolve to `blaze-cli-pkg`.
        let tracked: [(&str, &[u8]); 4] = [
            ("Cargo.toml", SAMPLE_ROOT_CARGO),
            ("crates/cli/Cargo.toml", SAMPLE_CLI_CARGO),
            ("crates/core/Cargo.toml", SAMPLE_CORE_CARGO),
            ("crates/gui/Cargo.toml", SAMPLE_GUI_CARGO),
        ];
        let mut idx = b"DIRC\0\0\0\x02".to_vec();
        idx.extend_from_slice(&(tracked.len() as u32).to_be_bytes());
        for (i, (tracked_path, tracked_bytes)) in tracked.iter().enumerate() {
            let entry_start = idx.len();
            for field in [0u32, 0, 0, 0, 0, (i as u32) + 1, 0o100644, 0, 0, tracked_bytes.len() as u32] {
                idx.extend_from_slice(&field.to_be_bytes());
            }
            idx.extend_from_slice(&Oid::of(GitKind::Blob, tracked_bytes).0);
            idx.extend_from_slice(&(tracked_path.len() as u16).to_be_bytes());
            idx.extend_from_slice(tracked_path.as_bytes());
            let entry_len = idx.len() - entry_start;
            let pad = (entry_len + 8) / 8 * 8 - entry_len;
            idx.extend(core::iter::repeat_n(0u8, pad));
        }

        let mut tree_ext = b"\x004 0\n".to_vec();
        tree_ext.extend_from_slice(&empty_tree.0);
        idx.extend_from_slice(b"TREE");
        idx.extend_from_slice(&(tree_ext.len() as u32).to_be_bytes());
        idx.extend_from_slice(&tree_ext);
        let sum = blaze_sha1::digest(&idx);
        idx.extend_from_slice(&sum);
        write_sim_file(cx, root, ".git/index", &idx);
    }

    #[test]
    fn plain_fast_path_skips_manifest_io() {
        let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.root();
        let frame = cx.frame();
        let alloc = blaze_own::testing::heap().alloc();

        // No Cargo.toml exists at all; plain package names must return `Plain` with ZERO IO.
        let res = expand_package_specs(&cx, &root, &["blaze-cli", "blaze_core"], frame, alloc)
            .expect("plain fast path");
        assert_eq!(res, ExpandedPackages::Plain);
    }

    #[test]
    fn expands_globs_deps_rdeps_diff_and_rejects_source_queries() {
        let io = Io::simulated(SimWorld::new(12, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.root();
        let frame = cx.frame();
        let alloc = blaze_own::testing::heap().alloc();

        setup_sample_workspace(&cx, &root);

        let ExpandedPackages::Query { packages, total_members } =
            expand_package_specs(&cx, &root, &["blaze-* - blaze-gui-pkg"], frame, alloc)
                .expect("glob diff")
        else {
            panic!("expected Query");
        };
        assert_eq!(total_members, 3);
        assert_eq!(packages, &["blaze-cli-pkg", "blaze-core-pkg"]);

        let ExpandedPackages::Query { packages: rdeps, .. } =
            expand_package_specs(&cx, &root, &["rdeps(blaze-core-pkg)"], frame, alloc)
                .expect("rdeps")
        else {
            panic!("expected Query");
        };
        assert_eq!(rdeps, &["blaze-cli-pkg", "blaze-gui-pkg"]);

        let ExpandedPackages::Query { packages: deps, .. } =
            expand_package_specs(&cx, &root, &["deps(blaze-cli-pkg)"], frame, alloc)
                .expect("deps")
        else {
            panic!("expected Query");
        };
        assert_eq!(deps, &["blaze-core-pkg"]);

        // Empty query match returns empty slice (caller turns into `PickError::EmptySelector`).
        let ExpandedPackages::Query { packages: empty, .. } =
            expand_package_specs(&cx, &root, &["nonexistent-*"], frame, alloc).expect("empty glob")
        else {
            panic!("expected Query");
        };
        assert!(empty.is_empty());

        // Source-only query must be rejected in `-p`.
        bstd::test::assert_err(expand_package_specs(&cx, &root, &["sigs(Dir)"], frame, alloc));
        bstd::test::assert_err(expand_package_specs(&cx, &root, &["tests(pure)"], frame, alloc));
    }

    #[test]
    fn changed_errors_outside_git_repo_and_detects_untracked_files_in_sim_git_repo() {
        let io = Io::simulated(SimWorld::new(13, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let root = fs.root();
        let frame = cx.frame();
        let alloc = blaze_own::testing::heap().alloc();

        setup_sample_workspace(&cx, &root);

        // No `.git`: `detect_changed_files` and `changed()` MUST return a typed error (Rule 3).
        bstd::test::assert_err(detect_changed_files(&cx, &root, frame, alloc));
        bstd::test::assert_err(expand_package_specs(&cx, &root, &["changed()"], frame, alloc));

        // Initialize minimal `.git` repo and add an untracked file under `crates/cli/src/main.rs`.
        init_minimal_git_repo(&cx, &root);
        write_sim_file(&cx, &root, "crates/cli/src/main.rs", b"fn main() {}\n");

        let changed = detect_changed_files(&cx, &root, frame, alloc).expect("git status in sim");
        assert!(
            changed.as_slice().iter().any(|p| p.as_str().starts_with("crates/")),
            "expected untracked workspace files in git status, got {:?}",
            changed.as_slice().iter().map(|s| s.as_str()).collect::<std::vec::Vec<_>>(),
        );

        let ExpandedPackages::Query { packages, .. } =
            expand_package_specs(&cx, &root, &["changed()"], frame, alloc).expect("changed()")
        else {
            panic!("expected Query");
        };
        assert_eq!(
            packages,
            &["blaze-cli-pkg"],
            "changed() must resolve untracked/modified files under crates/cli to blaze-cli-pkg",
        );

        // Verify pure OwnVec/OwnString helper types remain usable.
        let mut check_vec: OwnVec<OwnString<blaze_own::Alloc<'static>>, blaze_own::Alloc<'static>> =
            OwnVec::new_in(alloc);
        for &p in packages {
            check_vec.push(OwnString::from_str_in(p, alloc));
        }
        assert_eq!(check_vec.len(), packages.len());
    }
}
