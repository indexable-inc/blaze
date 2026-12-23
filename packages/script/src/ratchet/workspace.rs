//! Workspace membership, crate ownership and the walk of Rust source files.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

use super::{Counts, FileTests, Hit, Tests};
use crate::{fail, universal_newlines};

const TEST_DIRS: [&str; 2] = ["tests", "benches"];
const TEST_FILES: [&str; 2] = ["tests.rs", "test.rs"];
/// The files whose out-of-line modules are beside them, not in a directory named for them.
const ROOT_FILES: [&str; 4] = ["lib.rs", "main.rs", "mod.rs", "build.rs"];
/// The Workspace 2 manifest path (apps / everything else), from the checkout root.
pub const APPS_MANIFEST: &str = "apps/Cargo.toml";

/// Which directories under `crates/` a walk reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrateScope {
    /// Only members of the root `Cargo.toml`'s `[workspace]` (skipping excluded/parked dirs).
    Members,
    /// Every directory under `crates/` (excluding `target`).
    AllDirs,
}

/// One `.rs` file visited by [`walk_with`].
pub struct File<'a> {
    /// Path components from the checkout root (e.g. `["crates", "a", "src", "lib.rs"]`).
    pub parts: &'a [String],
    /// The file's text (universal newlines, invalid UTF-8 replaced).
    pub text: &'a str,
    /// Test lines and out-of-line modules found in this file.
    pub tests: &'a FileTests,
}

/// Each crate's sites outside test code, in file and line order; a crate with none is absent.
/// `scan` is given each file's text and returns its sites, as (line from 1, what), test code
/// included: the sites on a test line or in a test file are dropped here.
pub fn walk<T>(script: &str, root: &Path, tests: &Tests, mut scan: impl FnMut(&str) -> Vec<(usize, T)>) -> BTreeMap<String, Vec<Hit<T>>> {
    walk_with(script, root, CrateScope::Members, tests, |_| false, |file, emit| {
        for (line, what) in scan(file.text) {
            emit(line, what);
        }
    })
}

/// Walks `.rs` files under `crates/` according to `scope`, skips test files, any file for
/// which `skip` returns true, and transitively any out-of-line module they declare, and
/// groups the remaining sites by crate.
///
/// `scan` is called only for files that are not already skipped; it emits `(line, what)` pairs
/// through `emit` (lines that are test code are dropped automatically).
pub fn walk_with<T>(
    script: &str,
    root: &Path,
    scope: CrateScope,
    tests: &Tests,
    mut skip: impl FnMut(&File<'_>) -> bool,
    mut scan: impl FnMut(&File<'_>, &mut dyn FnMut(usize, T)),
) -> Counts<T> {
    let files = match scope {
        // Only workspace members' code (Workspace 1 `Cargo.toml` and, when present, Workspace 2
        // `apps/Cargo.toml`): a directory under crates/ neither workspace holds (its own
        // workspace, or a parked crate) is not built and not counted.
        CrateScope::Members => {
            let members = Workspaces::load(script, root);
            rust_files(root).into_iter().filter(|parts| parts.len() < 2 || members.holds_file(parts)).collect()
        }
        CrateScope::AllDirs => rust_files(root),
    };
    let known: BTreeSet<String> = files.iter().map(|it| it.join("/")).collect();
    let mut scanned: Vec<(Vec<String>, Vec<(usize, T)>)> = Vec::new();
    let mut skipped: BTreeSet<String> = BTreeSet::new();
    let mut children: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for parts in files {
        let path = parts.join("/");
        let full = parts.iter().fold(root.to_path_buf(), |path, part| path.join(part));
        // What is not UTF-8 becomes U+FFFD.
        let Ok(bytes) = std::fs::read(&full) else { fail(script, &format!("{} could not be read", full.display())) };
        let text = universal_newlines(String::from_utf8_lossy(&bytes).into_owned());
        let found = tests.of(&text);
        let file = File { parts: &parts, text: &text, tests: &found };
        let is_skipped = test_path(&parts) || found.whole || skip(&file);
        if is_skipped {
            skipped.insert(path.clone());
        }
        for (name, in_test) in &found.mods {
            for child in module_files(&parts, name) {
                if !known.contains(&child) {
                    continue;
                }
                if *in_test {
                    skipped.insert(child.clone());
                }
                children.entry(path.clone()).or_default().push(child);
            }
        }
        let mut sites = Vec::new();
        if !is_skipped {
            scan(&file, &mut |line, what| {
                let Some(is_test) = line.checked_sub(1).and_then(|index| found.test.get(index)) else {
                    fail(script, &format!("{path}: scanner emitted an invalid line number {line}"))
                };
                if !*is_test {
                    sites.push((line, what));
                }
            });
        }
        scanned.push((parts, sites));
    }
    // A module that skipped code declares is skipped, and so is every module it declares.
    let mut todo: Vec<String> = skipped.iter().cloned().collect();
    // Bounded: a file enters `skipped` once, and only a file that entered is taken again.
    while let Some(path) = todo.pop() {
        for child in children.get(&path).into_iter().flatten() {
            if skipped.insert(child.clone()) {
                todo.push(child.clone());
            }
        }
    }
    let mut manifests: BTreeMap<Vec<String>, bool> = BTreeMap::new();
    let mut out: Counts<T> = Default::default();
    for (parts, sites) in scanned {
        let path = parts.join("/");
        if sites.is_empty() || skipped.contains(&path) {
            continue;
        }
        let krate = crate_of(root, &parts, &mut manifests);
        out.entry(krate).or_default().extend(sites.into_iter().map(|(line, what)| Hit { path: path.clone(), line, what }));
    }
    out
}

/// Whether the file `parts` is test code by its path.
pub fn test_path(parts: &[String]) -> bool {
    let (name, dirs) = parts.split_last().map_or(("", &[][..]), |(name, dirs)| (name.as_str(), dirs));
    dirs.iter().any(|part| TEST_DIRS.contains(&part.as_str())) || TEST_FILES.contains(&name)
}

/// The two files the module `name`, declared out of line in the file `parts`, can be.
pub fn module_files(parts: &[String], name: &str) -> [String; 2] {
    let Some((file, dirs)) = parts.split_last() else { return [String::new(), String::new()] };
    let mut base: Vec<&str> = dirs.iter().map(String::as_str).collect();
    let root = ROOT_FILES.contains(&file.as_str()) || dirs.last().is_some_and(|it| it == "bin");
    if !root {
        base.push(file.strip_suffix(".rs").unwrap_or(file));
    }
    let base = base.join("/");
    [format!("{base}/{name}.rs"), format!("{base}/{name}/mod.rs")]
}

/// Whether a `/`-separated workspace glob `pattern` matches `dir` (both normalized from the
/// checkout root), matching component by component with `fnmatch` (`*`, `?`, `[...]`) so
/// patterns like `crates/*`, `crates/std/*`, `crates/blaze/*/*`, and `crates/*/*/*` work across
/// arbitrary crate nesting depths.
pub fn glob_matches(pattern: &str, dir: &str) -> bool {
    let pat = pattern.trim_matches('/');
    let dir = dir.trim_matches('/');
    if pat.is_empty() || dir.is_empty() {
        return pat == dir;
    }
    let mut p_parts = pat.split('/');
    let mut d_parts = dir.split('/');
    loop {
        match (p_parts.next(), d_parts.next()) {
            (Some(p), Some(d)) => {
                if !crate::pypath::fnmatch(d, p) {
                    return false;
                }
            }
            (None, None) => return true,
            (None, Some(_)) | (Some(_), None) => return false,
        }
    }
}

/// One workspace manifest's `[workspace]` `members` and `exclude` (each normalized to a path
/// from the checkout root; a member may contain `*` globs at any segment depth, e.g. `crates/*`,
/// `crates/std/*`, `crates/blaze/*/*`, `crates/*/*/*`), read from the quoted strings of the two
/// arrays.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Members {
    pub globs: Vec<String>,
    pub exclude: BTreeSet<String>,
}

impl Members {
    /// Parses `[workspace]` `members` and `exclude` from the root `Cargo.toml` text.
    pub fn of(manifest: &str) -> Members {
        Members::of_in("", manifest)
    }

    /// Parses `[workspace]` `members` and `exclude` from a workspace manifest located in
    /// `ws_dir` (from the checkout root: `""` for root `Cargo.toml`, `"apps"` for
    /// `apps/Cargo.toml`), normalizing every path relative to the checkout root.
    pub fn of_in(ws_dir: &str, manifest: &str) -> Members {
        let mut out = Members::default();
        let table = crate::toml::parse(manifest)
            .unwrap_or_else(|e| fail("ratchet", &format!("{ws_dir}/Cargo.toml: {}", e.display(manifest))));
        let Some(workspace) = table.get("workspace") else { return out };
        for key in ["members", "exclude"] {
            let Some(array) = workspace.get(key) else { continue };
            let paths = array.as_list().unwrap_or_else(|| fail("ratchet", &format!("workspace.{key} must be an array")));
            'path: for value in paths {
                let quoted = value.as_str().unwrap_or_else(|| fail("ratchet", &format!("workspace.{key} requires string paths")));
                if quoted.starts_with('/') {
                    continue;
                }
                let mut parts: Vec<&str> = ws_dir.split('/').filter(|s| !s.is_empty()).collect();
                for part in quoted.split('/') {
                    match part {
                        "" | "." => {}
                        ".." => {
                            if parts.pop().is_none() {
                                continue 'path;
                            }
                        }
                        other => parts.push(other),
                    }
                }
                let norm = parts.join("/");
                if key == "members" {
                    out.globs.push(norm);
                } else {
                    out.exclude.insert(norm);
                }
            }
        }
        out
    }

    /// Whether `dir` (a path from the checkout root) is explicitly excluded by `exclude`.
    pub fn is_excluded(&self, dir: &str) -> bool {
        let dir = dir.trim_end_matches('/');
        self.exclude.iter().any(|ex| glob_matches(ex, dir))
    }

    /// The workspace holds the directory `dir` (a path from the root): a member and not excluded.
    pub fn holds(&self, dir: &str) -> bool {
        let dir = dir.trim_end_matches('/');
        !self.is_excluded(dir) && self.globs.iter().any(|glob| glob_matches(glob, dir))
    }

    /// Whether the file `parts` (path components from the checkout root, e.g.
    /// `["crates", "blaze", "front", "blaze-scope", "src", "lib.rs"]`) belongs to a member of
    /// this workspace. Walks ancestor directories deepest-first so a more specific member wins
    /// over an excluded parent while an excluded subdirectory (such as `.../vendor`) is rejected.
    pub fn holds_file(&self, parts: &[String]) -> bool {
        for end in (1..parts.len()).rev() {
            let prefix = parts[..end].join("/");
            if self.is_excluded(&prefix) {
                return false;
            }
            if self.holds(&prefix) {
                return true;
            }
        }
        false
    }

    /// Expands every `members` pattern on disk under `root` to normalized member directories
    /// (supporting arbitrary multi-segment `*` globs such as `crates/*`, `crates/std/*`,
    /// `crates/blaze/*/*`, `crates/*/*/*`), honoring `exclude`. Literal entries are kept when
    /// held; globbed entries keep only directories that contain a `Cargo.toml`.
    pub fn expand_dirs(&self, root: &Path) -> Result<BTreeSet<String>, std::io::Error> {
        let mut out = BTreeSet::new();
        for glob in &self.globs {
            let glob = glob.trim_matches('/');
            let has_magic = glob.contains(['*', '?', '[']);
            if !has_magic {
                if self.holds(glob) {
                    out.insert(glob.to_owned());
                }
                continue;
            }
            let segments: Vec<&str> = glob.split('/').collect();
            let mut current: Vec<String> = vec![String::new()];
            for &seg in &segments {
                let mut next = Vec::new();
                let seg_magic = seg.contains(['*', '?', '[']);
                for base in &current {
                    if !seg_magic {
                        let cand = if base.is_empty() { seg.to_owned() } else { format!("{base}/{seg}") };
                        if root.join(&cand).is_dir() {
                            next.push(cand);
                        }
                    } else {
                        let dir_path = if base.is_empty() { root.to_path_buf() } else { root.join(base) };
                        let entries = match std::fs::read_dir(&dir_path) {
                            Ok(entries) => entries,
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                            Err(e) => return Err(e),
                        };
                        for entry in entries {
                            let entry = entry?;
                            if !entry.file_type()?.is_dir() {
                                continue;
                            }
                            let name = entry.file_name().into_string().map_err(|s| {
                                std::io::Error::new(std::io::ErrorKind::InvalidData, format!("non-UTF-8 filename {s:?}"))
                            })?;
                            if name.starts_with('.') && !seg.starts_with('.') {
                                continue;
                            }
                            if crate::pypath::fnmatch(&name, seg) {
                                let cand = if base.is_empty() { name } else { format!("{base}/{name}") };
                                next.push(cand);
                            }
                        }
                    }
                }
                current = next;
            }
            for dir in current {
                if root.join(&dir).join("Cargo.toml").is_file() && self.holds(&dir) {
                    out.insert(dir);
                }
            }
        }
        Ok(out)
    }
}

/// Workspace 1 (`Cargo.toml`) and, when present, Workspace 2 (`apps/Cargo.toml`) unioned
/// together: a directory is held if either workspace holds it, so an `exclude` in Workspace 1
/// never hides a member of Workspace 2.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Workspaces {
    pub root: Members,
    pub apps: Option<Members>,
}

impl Workspaces {
    /// Parses root `Cargo.toml` and, when present, `apps/Cargo.toml`.
    pub fn of(root_manifest: &str, apps_manifest: Option<&str>) -> Workspaces {
        Workspaces {
            root: Members::of(root_manifest),
            apps: apps_manifest.map(|text| Members::of_in("apps", text)),
        }
    }

    /// Loads root `Cargo.toml` and, when present, `apps/Cargo.toml` from `root`.
    pub fn load(script: &str, root: &Path) -> Workspaces {
        let manifest = root.join("Cargo.toml");
        let Ok(text) = std::fs::read_to_string(&manifest) else {
            fail(script, &format!("{} could not be read", manifest.display()))
        };
        let apps_manifest = root.join(APPS_MANIFEST);
        let apps = match std::fs::read_to_string(&apps_manifest) {
            Ok(text) => Some(text),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => fail(script, &format!("{}: {e}", apps_manifest.display())),
        };
        Workspaces::of(&text, apps.as_deref())
    }

    /// Either workspace holds the directory `dir` (a path from the checkout root).
    pub fn holds(&self, dir: &str) -> bool {
        self.root.holds(dir) || self.apps.as_ref().is_some_and(|apps| apps.holds(dir))
    }

    /// Either workspace holds the file `parts` (path components from the checkout root).
    pub fn holds_file(&self, parts: &[String]) -> bool {
        self.root.holds_file(parts) || self.apps.as_ref().is_some_and(|apps| apps.holds_file(parts))
    }

    /// Expands all member directories across Workspace 1 and (when present) Workspace 2.
    pub fn expand_dirs(&self, root: &Path) -> Result<BTreeSet<String>, std::io::Error> {
        let mut out = self.root.expand_dirs(root)?;
        if let Some(apps) = &self.apps {
            out.extend(apps.expand_dirs(root)?);
        }
        Ok(out)
    }
}

pub fn rust_files(root: &Path) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let mut todo = vec![vec!["crates".to_owned()]];
    // Bounded: each directory is listed once, and links to directories are not followed.
    while let Some(dir) = todo.pop() {
        let full: PathBuf = dir.iter().fold(root.to_path_buf(), |path, part| path.join(part));
        let error = |e: std::io::Error| format!("{}: {e}", full.display());
        let metadata = std::fs::symlink_metadata(&full).unwrap_or_else(|e| fail("ratchet", &error(e)));
        if !metadata.is_dir() {
            fail("ratchet", &format!("{} is not a directory", full.display()));
        }
        let listed = std::fs::read_dir(&full).unwrap_or_else(|e| fail("ratchet", &error(e)));
        for entry in listed {
            let entry = entry.unwrap_or_else(|e| fail("ratchet", &error(e)));
            let name = entry.file_name().into_string()
                .unwrap_or_else(|s| fail("ratchet", &format!("{}: non-UTF-8 filename {s:?}", full.display())));
            let mut parts = dir.clone();
            parts.push(name.clone());
            let kind = entry.file_type().unwrap_or_else(|e| fail("ratchet", &error(e)));
            if kind.is_dir() && name != "target" {
                todo.push(parts);
            } else if !kind.is_dir() && name.ends_with(".rs") {
                if !kind.is_file() {
                    fail("ratchet", &format!("{} is not a regular source file", entry.path().display()));
                }
                out.push(parts);
            }
        }
    }
    out.sort();
    out
}

/// The crate directory of the file `parts` (normalized `/`-separated path from the checkout root,
/// e.g. `"crates/blaze/front/blaze-scope"` or `"crates/a"`): the nearest directory above it with
/// a `Cargo.toml`, or `None` when none has one.
pub fn crate_dir_of(root: &Path, parts: &[String], manifests: &mut BTreeMap<Vec<String>, bool>) -> Option<String> {
    for end in (1..parts.len()).rev() {
        let dir = &parts[..end];
        let has = *manifests.entry(dir.to_vec()).or_insert_with(|| {
            dir.iter().fold(root.to_path_buf(), |path, part| path.join(part)).join("Cargo.toml").is_file()
        });
        if has {
            return Some(dir.join("/"));
        }
    }
    None
}

/// Extracts `[package] name = "..."` from a `Cargo.toml`'s text without full TOML allocation.
pub fn package_name_of_manifest(text: &str) -> Option<String> {
    let mut in_package = false;
    for line in text.split('\n') {
        let code = line.split('#').next().unwrap_or("").trim();
        if code.starts_with('[') {
            in_package = code == "[package]";
            continue;
        }
        if !in_package {
            continue;
        }
        let Some((key, val)) = code.split_once('=') else { continue };
        if key.trim() == "name" {
            let val = val.trim();
            let quote = val.chars().next()?;
            if matches!(quote, '"' | '\'') {
                return val.strip_prefix(quote)?.strip_suffix(quote).filter(|s| !s.is_empty()).map(str::to_owned);
            }
            return None;
        }
    }
    None
}

/// The package name of the file `parts`: walks upward to the nearest directory holding a
/// `Cargo.toml` and returns its `[package] name` (falling back to that directory's leaf name
/// when `[package]` has no `name`), so nested crates (`crates/blaze/front/blaze-scope`,
/// `crates/std/blaze-std`, `crates/apps/harness/harness`) always resolve to their stable crate
/// name regardless of nesting depth.
pub fn package_of(root: &Path, parts: &[String], manifests: &mut BTreeMap<Vec<String>, Option<String>>) -> String {
    for end in (1..parts.len()).rev() {
        let dir = &parts[..end];
        let entry = manifests.entry(dir.to_vec()).or_insert_with(|| {
            let manifest_path = dir.iter().fold(root.to_path_buf(), |path, part| path.join(part)).join("Cargo.toml");
            if !manifest_path.is_file() {
                return None;
            }
            let pkg = crate::read_text(&manifest_path).and_then(|text| package_name_of_manifest(&text));
            Some(pkg.unwrap_or_else(|| dir[end - 1].clone()))
        });
        if let Some(name) = entry {
            return name.clone();
        }
    }
    match parts {
        [.., parent, _] => parent.clone(),
        [only] => only.clone(),
        [] => "crates".to_owned(),
    }
}

/// The crate of the file `parts`: the nearest directory above it, under crates/, with a
/// Cargo.toml, by its path under crates/; the first directory under crates/ when none has one.
pub fn crate_of(root: &Path, parts: &[String], manifests: &mut BTreeMap<Vec<String>, bool>) -> String {
    for end in (2..parts.len()).rev() {
        let dir = &parts[..end];
        let has = *manifests.entry(dir.to_vec()).or_insert_with(|| {
            dir.iter().fold(root.to_path_buf(), |path, part| path.join(part)).join("Cargo.toml").is_file()
        });
        if has {
            return parts[1..end].join("/");
        }
    }
    match parts {
        [_, first, _, ..] => first.clone(),
        _ => "crates".to_owned(),
    }
}
