//! Offline workspace package selectors and git `changed()` detection.
//!
//! Zero-IO fast path: when every `-p` argument satisfies [`is_plain_package_name`] (e.g.
//! `-p blaze-cli`), [`expand_package_specs`] returns [`ExpandedPackages::Plain`] without reading
//! `Cargo.toml` or `.git`. When any `-p` argument uses glob or query syntax (`blaze-*`,
//! `deps(blaze-cli)`, `rdeps(changed()) - blaze-gui`), the workspace graph is loaded once via
//! the virtual source tree or `bstd::fs::Dir` and git status is inspected via `blaze_build_script::git::answer` only when
//! the selector includes `changed()`.

use core::hash::BuildHasherDefault;

use blaze_build_script::git::{self, FileKind, FileStat, GitFiles, LinkUnread, Question, Vcs};
use blaze_build_script::guarded::GuardedString;
use blaze_hash::FixedHasher;
use blaze_hash::cap::Map;
use blaze_ladder::Covariant;
use blaze_own::Alloc;
use blaze_own::cap::{Box, String, Vec};
use blaze_toml::{Document, Item, Limits};
use bstd::Cx;
use bstd::fs::{Dir, EntryKind, FsError, FsKind, ReadWrite};
use bstd::glob::Pattern;
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use crate::CliError;
use crate::guarded::{Guarded, Scratch, dedup_sorted, guard};
use crate::source_tree::{Lookup, SourceTree};

/// Maximum workspace member manifests scanned when building the package graph.
pub(crate) const MAX_WORKSPACE_MEMBERS: usize = 512;

/// Maximum bytes read from any single `Cargo.toml` manifest.
pub(crate) const MAX_MANIFEST_BYTES: usize = 256 * 1024;

#[derive(Clone, Copy)]
enum Ignore {
    ManifestScanIo,
    UnderVirtualRead,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::UnderVirtualRead => "under-virtual-read: a later virtual manifest read failure takes precedence over an invalid manifest",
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

fn invalid_manifest(path: &str, text: &str, error: &blaze_toml::Error) -> CliError {
    CliError::UsageText(crate::format_usage_text(&format_args!(
        "could not read package selectors from {path}: {}",
        error.display(text)
    )))
}

type Text = Covariant<'static, String>;

fn workspace_patterns(
    workspace: Option<Item<'_, '_, '_>>,
    key: &str,
) -> Result<Scratch<'static, Text>, CliError> using alloc: Alloc<'static> {
    let mut patterns = Scratch::new();
    if let Some(list) = workspace.and_then(|table| table.get(key)) {
        let invalid = || CliError::UsageText(crate::format_usage_text(&format_args!(
            "package selector: workspace.{key} must be an array of strings"
        )));
        if list.kind() != blaze_toml::Kind::Array {
            return Err(invalid());
        }
        for entry in list.children() {
            let value = entry.as_str().ok_or_else(invalid)?;
            patterns.push(Covariant::new(String::from_str(value), alloc));
        }
    }
    Ok(patterns)
}

type WorkspacePaths = Scratch<'static, (Text, Text)>;

fn workspace_paths(
    workspace: Option<Item<'_, '_, '_>>,
) -> WorkspacePaths using alloc: Alloc<'static> {
    let mut paths = Scratch::new();
    if let Some(deps) = workspace.and_then(|table| table.get("dependencies")) {
        for dep in deps.children() {
            if let Some(path) = dep.get("path").and_then(|item| item.as_str()) {
                paths.push((
                    Covariant::new(String::from_str(dep.key()), alloc),
                    Covariant::new(String::from_str(path), alloc),
                ));
            }
        }
    }
    paths.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
    paths
}

/// Resolves a manifest path relative to its directory and refuses paths outside the checkout.
fn resolve_dir(base: &str, path: &str) -> Option<Text> using alloc: Alloc<'static> {
    if path.starts_with('/') || path.as_bytes().get(1) == Some(&b':') || path.contains(['\\', '\0']) {
        return None;
    }
    let mut dir = Covariant::new(String::from_str(base), alloc);
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." if dir.is_empty() => return None,
            ".." => {
                let end = dir.rfind('/').unwrap_or(0);
                dir.truncate(end);
            }
            _ => {
                if !dir.is_empty() {
                    dir.push('/');
                }
                dir.push_str(part);
            }
        }
    }
    Some(dir)
}

struct WorkspacePackage {
    name: Text,
    dir: Text,
    // The dependency directories are normalized relative to the workspace root.
    deps: Scratch<'static, Text>,
}

struct WorkspaceGraph {
    // Sorted by name before selector evaluation.
    packages: Scratch<'static, WorkspacePackage>,
    // Use the same Hash implementation for owned keys and borrowed [u8] probes.
    // FixedState specializes only the latter to a raw byte hash.
    by_dir: Guarded<'static, Map<Covariant<'static, Vec<u8>>, usize, BuildHasherDefault<FixedHasher>>>,
    dependents: Scratch<'static, Scratch<'static, usize>>,
}

impl WorkspaceGraph {
    fn add_package(
        &mut self,
        dir: &str,
        root: Item<'_, '_, '_>,
        inherited_paths: &WorkspacePaths,
    ) -> Result<(), CliError> using alloc: Alloc<'static> {
        let Some(package) = root.get("package") else {
            return Ok(());
        };
        let Some(name) = package
            .get("name")
            .and_then(|item| item.as_str())
            .filter(|name| !name.is_empty())
        else {
            return Err(CliError::Usage("package selector: [package] requires a nonempty string name"));
        };
        let mut deps = Scratch::new();
        let mut collect = |parent: Item<'_, '_, '_>| {
            for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
                if let Some(table) = parent.get(section) {
                    for dep in table.children() {
                        let source = if dep.get("workspace").and_then(|item| item.as_bool()) == Some(true) {
                            inherited_paths.binary_search_by(|(alias, _)| alias.as_str().cmp(dep.key()))
                                .ok().map(|index| ("", inherited_paths[index].1.as_str()))
                        } else {
                            dep.get("path").and_then(|item| item.as_str()).map(|path| (dir, path))
                        };
                        // A registry or git dependency with the same name as a workspace
                        // member still belongs to a different source.
                        if let Some((base, path)) = source
                            && let Some(resolved) = resolve_dir(base, path)
                        {
                            deps.push(resolved);
                        }
                    }
                }
            }
        };
        collect(root);
        if let Some(targets) = root.get("target") {
            for target in targets.children() {
                collect(target);
            }
        }
        deps.sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        let mut kept = 0;
        for i in 0..deps.len() {
            if kept == 0 || deps[kept - 1] != deps[i] {
                deps.swap(kept, i);
                kept += 1;
            }
        }
        deps.truncate(kept);
        self.packages.push(WorkspacePackage {
            name: Covariant::new(String::from_str(name), alloc),
            dir: Covariant::new(String::from_str(dir), alloc),
            deps,
        });
        Ok(())
    }

    fn changed_packages(&self, paths: &[Text]) -> PackageSet using alloc: Alloc<'static> {
        let mut changed = self.empty_set();
        for path in paths {
            let mut dir = path.as_str().trim_start_matches("./");
            loop {
                if let Some(&i) = self.by_dir.0.get(dir.as_bytes()) {
                    changed[i] = true;
                    break;
                }
                if dir.is_empty() {
                    break;
                }
                dir = dir.rsplit_once('/').map_or("", |(parent, _)| parent);
            }
        }
        changed
    }

    fn empty_set(&self) -> PackageSet using alloc: Alloc<'static> {
        Covariant::new(Vec::from_elem(false, self.packages.len()), alloc)
    }

    fn traverse(&self, seeds: &[bool], reverse: bool) -> PackageSet using alloc: Alloc<'static> {
        let mut pending = Scratch::new();
        for (i, &selected) in seeds.iter().enumerate() {
            if selected {
                pending.push(i);
            }
        }
        let mut reached = self.empty_set();
        let mut cursor = 0;
        while let Some(&next) = pending.get(cursor) {
            cursor += 1;
            let mut visit = |i: usize| {
                if !core::mem::replace(&mut reached[i], true) && !seeds[i] {
                    pending.push(i);
                }
            };
            if reverse {
                for &i in self.dependents[next].iter() {
                    visit(i);
                }
            } else {
                for dep in self.packages[next].deps.iter() {
                    if let Some(&i) = self.by_dir.0.get(dep.as_bytes()) {
                        visit(i);
                    }
                }
            }
        }
        reached
    }
}

fn is_plain_package_name(spec: &str) -> bool {
    spec.as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
        && !spec.ends_with('-')
        && spec.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
}

/// Matches `*` (zero or more characters) and `?` (one character).
fn glob_match(mut pattern: &str, mut text: &str) -> bool {
    let mut star = None;
    while let Some(ch) = text.chars().next() {
        if let Some(after_star) = pattern.strip_prefix('*') {
            star = Some((after_star, text));
            pattern = after_star;
        } else if pattern.starts_with('?') || pattern.starts_with(ch) {
            let consumed = if pattern.starts_with('?') { 1 } else { ch.len_utf8() };
            pattern = &pattern[consumed..];
            text = &text[ch.len_utf8()..];
        } else if let Some((after_star, last_text)) = star {
            let Some(consumed) = last_text.chars().next() else {
                return false;
            };
            text = &last_text[consumed.len_utf8()..];
            star = Some((after_star, text));
            pattern = after_star;
        } else {
            return false;
        }
    }
    pattern.bytes().all(|b| b == b'*')
}

type PackageSet = Covariant<'static, Vec<bool>>;

#[derive(Clone, Copy)]
enum SetOp {
    Union,
    Intersection,
    Difference,
}

enum Expr<'a> {
    Pattern(&'a str),
    Changed,
    Dependencies {
        reverse: bool,
        input: Covariant<'static, Box<Expr<'a>>>,
    },
    Set(SetOp, Covariant<'static, Box<Expr<'a>>>, Covariant<'static, Box<Expr<'a>>>),
}

impl Expr<'_> {
    fn evaluate(
        &self,
        graph: &WorkspaceGraph,
        changed: &[bool],
    ) -> PackageSet using alloc: Alloc<'static> {
        match self {
            Self::Pattern(pattern) => {
                let mut selected = graph.empty_set();
                for (i, pkg) in graph.packages.iter().enumerate() {
                    selected[i] = glob_match(pattern, pkg.name.as_str());
                }
                selected
            }
            Self::Changed => Covariant::new(Vec::from_slice(changed), alloc),
            Self::Dependencies { reverse, input } => {
                let seeds = input.evaluate(graph, changed);
                graph.traverse(seeds.as_slice(), *reverse)
            }
            Self::Set(op, left, right) => {
                let mut selected = left.evaluate(graph, changed);
                let other = right.evaluate(graph, changed);
                for (a, &b) in selected.iter_mut().zip(other.iter()) {
                    *a = match op {
                        SetOp::Union => *a || b,
                        SetOp::Intersection => *a && b,
                        SetOp::Difference => *a && !b,
                    };
                }
                selected
            }
        }
    }
}

struct SelectorParser<'a> {
    rest: &'a str,
    input_len: usize,
    remaining_nodes: usize,
    uses_changed: bool,
}

impl<'a> SelectorParser<'a> {
    fn parse(spec: &'a str) -> Result<(Expr<'a>, bool), CliError> using alloc: Alloc<'static> {
        let mut parser = Self {
            rest: spec,
            input_len: spec.len(),
            remaining_nodes: 256,
            uses_changed: false,
        };
        let expr = parser.expression(0)?;
        if !parser.rest.trim().is_empty() {
            return Err(parser.error("unexpected trailing tokens"));
        }
        Ok((expr, parser.uses_changed))
    }

    fn error(&self, message: &str) -> CliError {
        let offset = self.input_len - self.rest.len();
        CliError::UsageText(crate::format_usage_text(&format_args!(
            "package selector at byte {offset}: {message}"
        )))
    }

    fn node(&mut self) -> Result<(), CliError> {
        self.remaining_nodes = self
            .remaining_nodes
            .checked_sub(1)
            .ok_or_else(|| self.error("expression is too complex"))?;
        Ok(())
    }

    fn eat(&mut self, token: char) -> bool {
        self.rest = self.rest.trim_start();
        if let Some(rest) = self.rest.strip_prefix(token) {
            self.rest = rest;
            true
        } else {
            false
        }
    }

    fn close(&mut self) -> Result<(), CliError> {
        if self.eat(')') {
            Ok(())
        } else {
            Err(self.error("expected a closing parenthesis"))
        }
    }

    /// Intersection binds more tightly than union and difference. Hyphens inside bare names
    /// are literal, so use spaces or call boundaries to separate a difference.
    fn expression(&mut self, min_precedence: u8) -> Result<Expr<'a>, CliError> using alloc: Alloc<'static> {
        let mut left = self.atom()?;
        loop {
            self.rest = self.rest.trim_start();
            let (op, precedence) = match self.rest.as_bytes().first() {
                Some(b'|') => (SetOp::Union, 1),
                Some(b'-') => (SetOp::Difference, 1),
                Some(b'&') => (SetOp::Intersection, 2),
                _ => break,
            };
            if precedence < min_precedence {
                break;
            }
            self.node()?;
            self.rest = &self.rest[1..];
            let right = self.expression(precedence + 1)?;
            left = Expr::Set(
                op,
                Covariant::new(Box::new(left), alloc),
                Covariant::new(Box::new(right), alloc),
            );
        }
        Ok(left)
    }

    fn atom(&mut self) -> Result<Expr<'a>, CliError> using alloc: Alloc<'static> {
        self.node()?;
        if self.eat('(') {
            let grouped = self.expression(0)?;
            self.close()?;
            return Ok(grouped);
        }

        let len = self
            .rest
            .bytes()
            .take_while(|&b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'*' | b'?'))
            .count();
        let bare = self.rest[..len].trim_end_matches('-');
        if bare.is_empty() || bare.starts_with('-') {
            return Err(self.error("expected a package name, glob, or package function"));
        }
        self.rest = &self.rest[bare.len()..];
        if !self.eat('(') {
            return Ok(Expr::Pattern(bare));
        }
        match bare {
            "pkg" => {
                let Some((pattern, rest)) = self.rest.split_once(')') else {
                    return Err(self.error("expected a closing parenthesis after pkg"));
                };
                let pattern = pattern.trim();
                let pattern = pattern
                    .strip_prefix('"')
                    .and_then(|p| p.strip_suffix('"'))
                    .or_else(|| pattern.strip_prefix('\'').and_then(|p| p.strip_suffix('\'')))
                    .unwrap_or(pattern);
                if pattern.is_empty() || pattern.contains(['(', '"', '\'']) {
                    return Err(self.error("pkg requires a package name or glob"));
                }
                self.rest = rest;
                Ok(Expr::Pattern(pattern))
            }
            "deps" | "rdeps" => {
                let input = self.expression(0)?;
                self.close()?;
                Ok(Expr::Dependencies {
                    reverse: bare == "rdeps",
                    input: Covariant::new(Box::new(input), alloc),
                })
            }
            "changed" => {
                if !self.eat(')') {
                    return Err(self.error("changed() takes no arguments"));
                }
                self.uses_changed = true;
                Ok(Expr::Changed)
            }
            "sigs" | "fields" | "item" | "callers" | "tests" | "search" | "context" | "entropy"
            | "drift" => Err(self.error(
                "source predicates are unavailable in -p; use blaze query for semantic queries",
            )),
            _ => Err(self.error("unknown package function; expected pkg, deps, rdeps, or changed")),
        }
    }
}

fn expand_member_patterns(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    tree: Option<&SourceTree>,
    raw_members: &[Text],
    excludes: &[MemberPattern<'_>],
    indices: &mut Map<Text, usize>,
) -> Result<Scratch<'static, MemberDir>, CliError> using alloc: Alloc<'static> {
    let is_excluded = |dir: &str| excludes.iter().any(|pattern| pattern.excludes(dir));
    let mut member_dirs = Scratch::new();
    for raw in raw_members.iter() {
        let pattern = member_pattern(raw.as_str())?;
        let explicit = !pattern.parts.iter().any(Pattern::has_metachars);
        for dir in pattern.expand(cx, root, tree)?.into_items() {
            if explicit || !is_excluded(dir.as_str()) {
                add_member_dir(&mut member_dirs, indices, dir, explicit)?;
            }
        }
    }
    Ok(member_dirs)
}

/// PACK files are already in memory. Check their length before copying into the task frame.
fn virtual_manifest<'a>(
    tree: &SourceTree, path: &str, buf: &'a mut Bytes<'_>,
) -> Result<Option<&'a str>, CliError> {
    let unreadable = || CliError::UsageText(crate::format_usage_text(&format_args!(
        "package selector: no readable workspace manifest at {path}"
    )));
    match tree.stat(path) {
        Lookup::Hit(None) => return Ok(None),
        Lookup::Hit(Some(meta)) if !meta.dir && meta.len <= MAX_MANIFEST_BYTES as u64 => {}
        _ => return Err(unreadable()),
    }
    let Lookup::Hit(Some(len)) = tree.read_file(path, buf).map_err(|why| {
        CliError::UsageText(crate::format_usage_text(&format_args!("package selector: reading {path}: {why}")))
    })? else {
        return Err(unreadable());
    };
    if len > MAX_MANIFEST_BYTES {
        return Err(unreadable());
    }
    core::str::from_utf8(buf.as_slice()).map(Some).map_err(|_| unreadable())
}

/// Loads the workspace package graph from `Cargo.toml` and all member manifests under `root`.
fn load_workspace_graph(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    read_buf: &mut Bytes<'_>,
) -> Result<WorkspaceGraph, CliError> using alloc: Alloc<'static> {
    let virtual_tree = crate::source_tree::active_source_tree().filter(|tree| !tree.has_disk_backing());
    let tree = virtual_tree.as_deref();
    let root_toml = if let Some(tree) = tree {
        match virtual_manifest(tree, "Cargo.toml", read_buf)? {
            Some(toml) => toml,
            None => return Err(CliError::Usage("package selector: missing root Cargo.toml")),
        }
    } else {
        read_buf.clear();
        root.read_range_confined(cx, &bstd::path!("Cargo.toml"), 0, MAX_MANIFEST_BYTES + 1, read_buf)?;
        if read_buf.as_slice().len() > MAX_MANIFEST_BYTES {
            return Err(CliError::Usage("package selector: root Cargo.toml exceeds the manifest size limit"));
        }
        core::str::from_utf8(read_buf.as_slice())
            .map_err(|_| CliError::Usage("package selector: root Cargo.toml must contain valid UTF-8"))?
    };

    let mut graph = WorkspaceGraph {
        packages: Scratch::new(),
        by_dir: guard(Map::with_hasher(BuildHasherDefault::default()), alloc),
        dependents: Scratch::new(),
    };
    let (has_workspace, raw_members, raw_excludes, inherited_paths) =
        Document::with_parsed(root_toml, Limits::CARGO, alloc, |doc| {
            let workspace = doc.root().get("workspace");
            let inherited_paths = workspace_paths(workspace);
            graph.add_package("", doc.root(), &inherited_paths)?;
            Ok::<_, CliError>((
                workspace.is_some(),
                workspace_patterns(workspace, "members")?,
                workspace_patterns(workspace, "exclude")?,
                inherited_paths,
            ))
        })
        .map_err(|error| invalid_manifest("Cargo.toml", root_toml, &error))??;
    if has_workspace {
        let mut excludes = Scratch::with_capacity(raw_excludes.len());
        for raw in raw_excludes.iter() {
            excludes.push(member_pattern(raw.as_str())?);
        }
        let is_excluded = |dir: &str| excludes.iter().any(|pattern| pattern.excludes(dir));
        let mut indices = guard(Map::new(), alloc);
        let mut member_dirs = expand_member_patterns(
            cx, root, tree, raw_members.as_slice(), excludes.as_slice(), &mut indices.0,
        )?;

        let mut loader = None;
        let mut total_manifest_bytes = 0usize;
        let max_total = MAX_MANIFEST_BYTES * MAX_WORKSPACE_MEMBERS;
        let mut scanned_dirs = 0;
        let mut scanned_packages = 0;
        loop {
            for package in &graph.packages[scanned_packages..] {
                for dir in package.deps.iter() {
                    if !is_excluded(dir.as_str()) {
                        add_member_dir(&mut member_dirs, &mut indices.0, dir.clone(), true)?;
                    }
                }
            }
            scanned_packages = graph.packages.len();
            let pending = &mut member_dirs[scanned_dirs..];
            if pending.is_empty() {
                break;
            }
            let mut manifest_paths = Scratch::with_capacity(pending.len());
            for member in pending.iter() {
                let mut path = member.dir.clone();
                path.push_str("/Cargo.toml");
                manifest_paths.push(path);
            }
            let mut path_refs = Scratch::with_capacity(pending.len());
            path_refs.extend_from_iter(manifest_paths.iter().map(|path| path.as_str()));
            let mut read = Covariant::new(Vec::from_elem(false, pending.len()), alloc);
            let mut on_file = |idx: usize, toml: &str| {
                read[idx] = true;
                match Document::with_parsed(toml, Limits::CARGO, alloc, |doc| {
                    graph.add_package(pending[idx].dir.as_str(), doc.root(), &inherited_paths)
                }) {
                    Ok(result) => result,
                    Err(error) => Err(invalid_manifest(path_refs[idx], toml, &error)),
                }
            };
            let mut invalid = None;
            if let Some(tree) = tree {
                // Keep reading after a parse failure. A read failure takes precedence.
                for (idx, path) in path_refs.iter().enumerate() {
                    match virtual_manifest(tree, path, read_buf) {
                        Ok(Some(toml)) => {
                            if invalid.is_none() && let Err(err) = on_file(idx, toml) {
                                crate::engine_names::keep_first(&mut invalid, err);
                            }
                        }
                        Ok(None) => {}
                        Err(error) => {
                            if let Some(err) = invalid {
                                bstd::error::ignored(err, Ignore::UnderVirtualRead);
                            }
                            return Err(error);
                        }
                    }
                }
            } else {
                let loader = loader.get_or_insert_with(|| crate::source_io::WorkspaceSourceLoader::open(cx, root));
                loader.read_batch_utf8_lenient(
                    cx, path_refs.as_slice(), MAX_MANIFEST_BYTES, max_total,
                    &mut total_manifest_bytes, read_buf, Ignore::ManifestScanIo, |idx, toml| {
                        if invalid.is_none() && let Err(err) = on_file(idx, toml) {
                            crate::engine_names::keep_first(&mut invalid, err);
                        }
                    },
                );
            }
            if let Some(error) = invalid {
                return Err(error);
            }
            // Only an absent manifest may be skipped for a broad glob. The lenient reader
            // also skips unreadable, oversized, and non-UTF-8 files; those are errors even
            // when the member directory was discovered through a glob.
            for (idx, member) in pending.iter_mut().enumerate() {
                if read[idx] {
                    continue;
                }
                if !member.required
                    && (tree.is_some() || root.look(cx, &Path::new(path_refs[idx])?)?.look.kind == EntryKind::Gone)
                {
                    member.missing_manifest = true;
                    continue;
                }
                return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                    "package selector: no readable workspace manifest at {}", path_refs[idx]
                ))));
            }
            scanned_dirs = member_dirs.len();
        }
    }
    graph.packages.sort_unstable_by(|a, b| a.name.as_str().cmp(b.name.as_str()));
    // Build both lookup directions once, after indices are stable. Traversals then visit
    // each reachable edge at most once, including cyclic dependencies.
    for (i, pkg) in graph.packages.iter().enumerate() {
        if i != 0 && graph.packages[i - 1].name == pkg.name {
            return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                "package selector: duplicate workspace package name {}", pkg.name.as_str()
            ))));
        }
        let previous = graph.by_dir.0.insert(Covariant::new(Vec::from_slice(pkg.dir.as_bytes()), alloc), i);
        debug_assert!(previous.is_none());
        graph.dependents.push(Scratch::new());
    }
    for (i, pkg) in graph.packages.iter().enumerate() {
        for dep in pkg.deps.iter() {
            if let Some(&owner) = graph.by_dir.0.get(dep.as_bytes()) {
                graph.dependents[owner].push(i);
            }
        }
    }
    Ok(graph)
}

struct MemberDir {
    dir: Text,
    required: bool,
    missing_manifest: bool,
}

fn member_limit() -> CliError {
    CliError::Usage("package selector: workspace member discovery exceeded 512 directories")
}

fn add_member_dir(
    members: &mut Vec<MemberDir>,
    indices: &mut Map<Text, usize>,
    dir: Text,
    required: bool,
) -> Result<(), CliError> using alloc: Alloc<'static> {
    if dir.is_empty() {
        return Ok(());
    }
    if let Some(&index) = indices.get(&dir) {
        let member = &mut members[index];
        if required && member.missing_manifest {
            return Err(CliError::UsageText(crate::format_usage_text(&format_args!(
                "package selector: no readable workspace manifest at {}/Cargo.toml", dir.as_str()
            ))));
        }
        member.required |= required;
        return Ok(());
    }
    if members.len() >= MAX_WORKSPACE_MEMBERS {
        return Err(member_limit());
    }
    let previous = indices.insert(dir.clone(), members.len());
    debug_assert!(previous.is_none());
    members.push(MemberDir { dir, required, missing_manifest: false });
    Ok(())
}

struct MemberPattern<'a> {
    parts: Scratch<'static, Pattern<'a, Alloc<'static>>>,
}

fn member_pattern<'a>(raw: &'a str) -> Result<MemberPattern<'a>, CliError> using alloc: Alloc<'static> {
    let mut parts = Scratch::new();
    if raw.starts_with('/') || raw.as_bytes().get(1) == Some(&b':') || raw.contains(['\\', '\0']) {
        return Err(CliError::Usage("package selector: workspace member patterns must be checkout-relative"));
    }
    for part in raw.split('/').filter(|part| !matches!(*part, "" | ".")) {
        if matches!(part, ".." | "**") {
            return Err(CliError::Usage("package selector: workspace member patterns cannot contain .. or ** components"));
        }
        parts.push(Pattern::new_in(part, alloc).map_err(|error| {
            CliError::UsageText(crate::format_usage_text(&format_args!(
                "package selector: invalid workspace member pattern {raw:?}: {error}"
            )))
        })?);
    }
    Ok(MemberPattern { parts })
}

impl MemberPattern<'_> {
    fn excludes(&self, dir: &str) -> bool {
        let mut names = dir.split('/');
        !self.parts.is_empty()
            && self.parts.iter().all(|pattern| names.next().is_some_and(|name| pattern.matches(name)))
    }

    fn expand(
        &self,
        cx: &Cx,
        root: &Dir<ReadWrite>,
        tree: Option<&SourceTree>,
    ) -> Result<Covariant<'static, Vec<Text>>, CliError> using alloc: Alloc<'static> {
        let mut dirs = Covariant::new(Vec::new(), alloc);
        dirs.push(Covariant::new(String::new(), alloc));
        for part in self.parts.iter() {
            let mut next = Covariant::new(Vec::new(), alloc);
            for dir in dirs.into_items() {
                if !part.has_metachars() {
                    next.push(join_dir(dir, part.as_str()));
                    continue;
                }
                let mut add_dir = |name: &str| -> Result<(), CliError> {
                    if part.matches(name) {
                        if next.len() >= MAX_WORKSPACE_MEMBERS {
                            return Err(member_limit());
                        }
                        next.push(join_dir(dir.clone(), name));
                    }
                    Ok(())
                };
                if let Some(tree) = tree {
                    let Lookup::Hit(entries) = tree.list_dir(dir.as_str()) else {
                        return Err(CliError::Usage("package selector: virtual workspace listing unavailable"));
                    };
                    for (name, is_dir) in entries.into_iter().flatten() {
                        if is_dir {
                            add_dir(&name)?;
                        }
                    }
                    continue;
                }
                let entries = if dir.is_empty() {
                    root.own_entries(cx)?
                } else {
                    let Some(entries) = root.entries_confined(cx, &Path::new(dir.as_str())?)? else {
                        continue;
                    };
                    entries
                };
                for i in 0..entries.len() {
                    if entries.kind(i) == EntryKind::Dir {
                        add_dir(entries.name(i))?;
                    }
                }
            }
            dirs = next;
        }
        Ok(dirs)
    }
}

fn join_dir(mut base: Text, name: &str) -> Text using alloc: Alloc<'static> {
    if !base.is_empty() {
        base.push('/');
    }
    base.push_str(name);
    base
}

/// Sans-IO [`GitFiles`] adapter over a checkout root [`Dir<ReadWrite>`], using `Dir::look` for
/// symlink-safe metadata (`mtime`, `ctime`, `ino`, `mode`) and `Dir::own_entries` for the root
/// directory so `blaze_build_script::git::answer(Question::Status { .. })` works identically on
/// real checkouts and `SimWorld` tests.
struct CheckoutGitFiles<'a> {
    cx: &'a Cx,
    root: &'a Dir<ReadWrite>,
    bytes: Bytes<'a>,
    io_error: Option<FsError>,
}

impl<'a> CheckoutGitFiles<'a> {
    fn new(cx: &'a Cx, root: &'a Dir<ReadWrite>, frame: &'a Frame) -> Self {
        Self { cx, root, bytes: Bytes::new_in(frame, "package selector git read"), io_error: None }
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
    fn read(&mut self, rel: &str, into: &mut Vec<u8>) -> bool using alloc: Alloc<'_> {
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
        self.bytes.clear();
        match self.root.read_all_confined(self.cx, &path, &mut self.bytes) {
            Ok(_) => {
                into.extend_from_slice(self.bytes.as_slice());
                true
            }
            Err(err) if err.kind == FsKind::NotFound => false,
            Err(err) => {
                self.record_error(err);
                false
            }
        }
    }

    fn read_range(&mut self, rel: &str, at: u64, len: u64, into: &mut Vec<u8>) -> bool using alloc: Alloc<'_> {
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
        self.bytes.clear();
        match self.root.read_range_confined(self.cx, &path, at, count, &mut self.bytes) {
            Ok(read) if read == count => {
                into.extend_from_slice(self.bytes.as_slice());
                true
            }
            Ok(_) => false,
            Err(err) if err.kind == FsKind::NotFound => false,
            Err(err) => {
                self.record_error(err);
                false
            }
        }
    }

    fn read_link(&mut self, rel: &str, into: &mut Vec<u8>) -> Result<(), LinkUnread> using alloc: Alloc<'_> {
        let Some(path) = Self::plain_path(rel) else {
            return Err(LinkUnread::NotALink);
        };
        self.bytes.clear();
        match self.root.read_link(self.cx, &path, &mut self.bytes) {
            Ok(_) => {
                into.extend_from_slice(self.bytes.as_slice());
                Ok(())
            }
            Err(err) if err.kind == FsKind::NotFound => Err(LinkUnread::NotALink),
            Err(err) => {
                self.record_error(err);
                Err(LinkUnread::Unreadable)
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

    fn list<'a>(&mut self, rel: &str, into: &mut Vec<GuardedString<'a>>) using alloc: Alloc<'a> {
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
            match self.root.entries_confined(self.cx, &path) {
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
            into.push(GuardedString::from_str(listed.name(i)));
        }
        into[start..].sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    }

    fn within<'p>(&self, _path: &'p str) -> Option<&'p str> {
        None
    }
}

/// Detects modified, deleted, and untracked checkout-relative file paths using blaze's
/// pure sans-IO git status implementation (`blaze_build_script::git::answer`).
///
/// Fails with a typed [`CliError`] if `root` is not inside a readable git repository or if git
/// status cannot be evaluated, including staged changes the status reader cannot prove.
pub(crate) fn detect_changed_files<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    frame: &Frame,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, Covariant<'a, String>>, CliError> {
    let mut files = CheckoutGitFiles::new(cx, root, frame);
    let answer = with alloc = alloc {
        git::answer(Question::Status { untracked: true, all: true }, "", Vcs::Served, &mut files)
    };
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

    // The served status emits one plain path after a three-byte status prefix. A literal
    // " -> " is valid inside that path. The reader refuses paths that need quoting.
    with alloc = alloc {
        let mut paths = Scratch::new();
        paths.extend_from_iter(answer.stdout.lines().filter_map(|line| line.get(3..)));
        paths.sort_unstable();
        dedup_sorted(&mut paths);
        let mut out = Scratch::with_capacity(paths.len());
        for &path in paths.iter() {
            out.push(Covariant::new(String::from_str(path), alloc));
        }
        Ok(out)
    }
}

/// Expands `-p <SPEC>` package selectors into either [`ExpandedPackages::Plain`] (zero-IO fast
/// path when every spec is a plain package name) or [`ExpandedPackages::Query`] (evaluated
/// against the workspace package graph and, if `changed()` is referenced, git status).
///
/// Multiple `-p` specs are combined via set union (`|`). Source predicates are rejected
/// during parsing, before reading any manifests or git metadata.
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

    with alloc = alloc {
        let mut expressions = Scratch::with_capacity(specs.len());
        let mut uses_changed = false;
        for &spec in specs {
            let (expr, needs_changed) = SelectorParser::parse(spec)?;
            expressions.push(expr);
            uses_changed |= needs_changed;
        }

        let mut read_buf = Bytes::new_in(frame, "pkg_selector manifest read");
        let graph = load_workspace_graph(cx, root, &mut read_buf)?;
        let changed = if uses_changed {
            let paths = detect_changed_files(cx, root, frame, alloc)?;
            graph.changed_packages(paths.as_slice())
        } else {
            graph.empty_set()
        };

        let mut selected = graph.empty_set();
        for expr in expressions.iter() {
            let result = expr.evaluate(&graph, changed.as_slice());
            for (a, &b) in selected.iter_mut().zip(result.iter()) {
                *a |= b;
            }
        }
        let mut names: Scratch<'static, &'f str> = Scratch::new();
        for (pkg, &keep) in graph.packages.iter().zip(selected.iter()) {
            if keep {
                names.push(frame.alloc_str(pkg.name.as_str()));
            }
        }

        Ok(ExpandedPackages::Query {
            packages: frame.alloc_slice_copy(names.as_slice()),
            total_members: graph.packages.len(),
        })
    }
}

#[cfg(test)]
mod tests {
    use blaze_git_fetch::{Kind as GitKind, Oid, oid_of};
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
exclude = ["crates/excluded"]

[workspace.dependencies]
core-alias = { path = "crates/core", package = "blaze-core-pkg" }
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

[target.'cfg(unix)'.dev-dependencies]
core-alias.workspace = true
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
        let empty_tree = oid_of(GitKind::Tree, b"");
        let tree_hex = empty_tree.hex();
        let tree_hex_str = core::str::from_utf8(&tree_hex).expect("hex");
        let commit_body = std::format!(
            "tree {tree_hex_str}\nauthor Test <t@example.com> 1700000000 +0000\ncommitter Test <t@example.com> 1700000000 +0000\n\ninit\n"
        );
        let commit_oid = oid_of(GitKind::Commit, commit_body.as_bytes());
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
            idx.extend_from_slice(&oid_of(GitKind::Blob, tracked_bytes).0);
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

        for predicate in [
            "sigs(Dir)", "fields(Dir)", "item(read)", "callers(read)", "tests()",
            "search(read)", "context(fs)", "entropy()", "drift()",
        ] {
            let err = expand_package_specs(&cx, &root, &[predicate], frame, alloc)
                .expect_err("source predicate must fail before reading manifests");
            let crate::CliError::UsageText(text) = err else {
                panic!("expected a selector usage error");
            };
            assert!(text.as_str().contains("use blaze query"));
        }
    }

    #[test]
    fn remote_github_pack_package_queries_use_virtual_manifests_and_globs() {
        let io = Io::simulated(SimWorld::new(13, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
        let root = io.need_fs().expect("fs").root();
        let heap = blaze_own::testing::heap();
        let tree = std::sync::Arc::new(crate::source_tree::SourceTree::new_virtual(heap));
        for (path, bytes) in [
            ("Cargo.toml", SAMPLE_ROOT_CARGO),
            ("crates/core/Cargo.toml", SAMPLE_CORE_CARGO),
            ("crates/cli/Cargo.toml", SAMPLE_CLI_CARGO),
            ("crates/extra/README", b"no manifest".as_slice()),
        ] {
            tree.apply_workspace_edit(path, bytes, None).expect("virtual file");
        }
        let _guard = crate::source_tree::ActiveSourceTreeGuard::enter(Some(tree.clone()));
        let query = || expand_package_specs(&cx, &root, &["deps(blaze-cli-pkg)"], cx.frame(), heap.alloc());
        assert_eq!(query().expect("virtual deps"), ExpandedPackages::Query {
            packages: &["blaze-core-pkg"], total_members: 2,
        });
        tree.apply_workspace_edit("crates/extra/Cargo.toml", &[0xff], None).expect("invalid UTF-8");
        bstd::test::assert_err(query());
        assert_eq!(tree.stats_snapshot().disk_fallbacks, 0);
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
        write_sim_file(
            &cx,
            &root,
            "crates/excluded/Cargo.toml",
            b"[package]\nname = \"blaze-excluded\"\n",
        );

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

        let ExpandedPackages::Query { packages: composed, .. } = expand_package_specs(
            &cx,
            &root,
            &["(pkg('blaze-???-pkg') & rdeps(blaze-core-pkg)) - blaze-gui-pkg", "blaze-core-pkg"],
            frame,
            alloc,
        )
        .expect("composed query") else {
            panic!("expected Query");
        };
        assert_eq!(composed, &["blaze-cli-pkg", "blaze-core-pkg"]);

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

        assert!(changed.iter().any(|path| path.as_str() == "crates/cli/src/main.rs"));
    }
}
