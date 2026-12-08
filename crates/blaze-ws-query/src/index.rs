//! Sans-IO workspace graph builder and `blaze-lex` syntax/API/test indexer.
//!
//! Zero regex, zero `std`, zero `unsafe`: every Rust source file is tokenized once through
//! `blaze_lex::tokenize`, so comments and string literals can never produce false matches.

use core::alloc::Allocator;

use blaze_lex::{Cpu, DocStyle, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::{String, Vec};

use crate::parser::TestFilter;

/// Maximum nested block depth scanned in a Rust source file (Rule 18 bounded work).
const MAX_BLOCK_DEPTH: usize = 64;

/// Maximum workspace packages traversed in graph BFS (Rule 18 bounded work).
const MAX_GRAPH_NODES: usize = 4096;

// ---------------------------------------------------------------------------
// Workspace graph & Cargo.toml parsing
// ---------------------------------------------------------------------------

/// A single package in a Cargo/Blaze workspace.
#[derive(Debug)]
pub struct WorkspacePkg<A: Allocator> {
    pub name: String<A>,
    pub dir: String<A>,
    pub deps: Vec<String<A>, A>,
}

impl<A: Allocator, B: Allocator> PartialEq<WorkspacePkg<B>> for WorkspacePkg<A> {
    fn eq(&self, other: &WorkspacePkg<B>) -> bool {
        self.name == other.name && self.dir == other.dir && self.deps.as_slice() == other.deps.as_slice()
    }
}

impl<A: Allocator> Eq for WorkspacePkg<A> {}

/// Workspace package dependency graph built purely from parsed `Cargo.toml` text slices.
#[derive(Debug)]
pub struct WorkspaceGraph<A: Allocator> {
    pub packages: Vec<WorkspacePkg<A>, A>,
}

impl<A: Allocator, B: Allocator> PartialEq<WorkspaceGraph<B>> for WorkspaceGraph<A> {
    fn eq(&self, other: &WorkspaceGraph<B>) -> bool {
        self.packages.as_slice() == other.packages.as_slice()
    }
}

impl<A: Allocator> Eq for WorkspaceGraph<A> {}

impl<A: Allocator> WorkspaceGraph<A> {
    pub const fn new_in(alloc: A) -> WorkspaceGraph<A> {
        WorkspaceGraph { packages: Vec::new_in(alloc) }
    }

    pub fn add_pkg(&mut self, pkg: WorkspacePkg<A>) {
        if self.packages.as_slice().iter().any(|p| p.name.as_str() == pkg.name.as_str()) {
            return;
        }
        self.packages.push(pkg);
    }

    /// Parses `toml` at workspace-relative `dir` and registers the package if `[package]` defines
    /// a `name`. Returns `true` when a package was added.
    pub fn add_cargo_toml(&mut self, dir: &str, toml: &str, alloc: A) -> bool
    where
        A: Copy,
    {
        let Some(pkg) = parse_cargo_toml_pkg(dir, toml, alloc) else {
            return false;
        };
        let before = self.packages.len();
        self.add_pkg(pkg);
        self.packages.len() > before
    }

    pub fn find(&self, name: &str) -> Option<&WorkspacePkg<A>> {
        self.packages.as_slice().iter().find(|p| p.name.as_str() == name)
    }

    /// Returns all workspace package names matching `pattern` (`*`, `?`, exact), sorted.
    pub fn matching_globs_in<B: Allocator + Copy>(&self, pattern: &str, alloc: B) -> Vec<String<B>, B> {
        let mut out = Vec::new_in(alloc);
        for pkg in self.packages.as_slice() {
            if glob_match(pattern, pkg.name.as_str()) {
                out.push(String::from_str_in(pkg.name.as_str(), alloc));
            }
        }
        out.as_mut_slice().sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        out
    }

    /// Strict transitive workspace dependencies of `seeds` (workspace members only), sorted.
    pub fn transitive_deps_in<B: Allocator + Copy>(
        &self,
        seeds: &[&str],
        alloc: B,
    ) -> Vec<String<B>, B> {
        let n = self.packages.len().min(MAX_GRAPH_NODES);
        let mut visited = Vec::from_elem_in(false, n, alloc);
        let mut queue = Vec::new_in(alloc);

        for &seed in seeds {
            if let Some(idx) = self.index_of(seed) {
                for dep in self.packages.as_slice()[idx].deps.as_slice() {
                    if let Some(dep_idx) = self.index_of(dep.as_str())
                        && dep_idx < n
                        && !visited.as_slice()[dep_idx]
                    {
                        visited.as_mut_slice()[dep_idx] = true;
                        queue.push(dep_idx);
                    }
                }
            }
        }

        let mut head = 0usize;
        while head < queue.len() {
            let cur = queue.as_slice()[head];
            head += 1;
            for dep in self.packages.as_slice()[cur].deps.as_slice() {
                if let Some(dep_idx) = self.index_of(dep.as_str())
                    && dep_idx < n
                    && !visited.as_slice()[dep_idx]
                {
                    visited.as_mut_slice()[dep_idx] = true;
                    queue.push(dep_idx);
                }
            }
        }

        let mut out = Vec::with_capacity_in(queue.len(), alloc);
        for &idx in queue.as_slice() {
            out.push(String::from_str_in(self.packages.as_slice()[idx].name.as_str(), alloc));
        }
        out.as_mut_slice().sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        out
    }

    /// Strict transitive reverse workspace dependencies of `seeds` (packages depending on `seeds`),
    /// sorted.
    pub fn transitive_rdeps_in<B: Allocator + Copy>(
        &self,
        seeds: &[&str],
        alloc: B,
    ) -> Vec<String<B>, B> {
        let n = self.packages.len().min(MAX_GRAPH_NODES);
        let mut visited = Vec::from_elem_in(false, n, alloc);
        let mut queue = Vec::new_in(alloc);

        // Seed direct reverse dependents of every seed package.
        for (i, pkg) in self.packages.as_slice().iter().take(n).enumerate() {
            let depends_on_seed = pkg
                .deps
                .as_slice()
                .iter()
                .any(|d| seeds.contains(&d.as_str()));
            if depends_on_seed && !visited.as_slice()[i] {
                visited.as_mut_slice()[i] = true;
                queue.push(i);
            }
        }

        let mut head = 0usize;
        while head < queue.len() {
            let cur_name = self.packages.as_slice()[queue.as_slice()[head]].name.as_str();
            head += 1;
            for (i, pkg) in self.packages.as_slice().iter().take(n).enumerate() {
                if visited.as_slice()[i] {
                    continue;
                }
                if pkg.deps.as_slice().iter().any(|d| d.as_str() == cur_name) {
                    visited.as_mut_slice()[i] = true;
                    queue.push(i);
                }
            }
        }

        let mut out = Vec::with_capacity_in(queue.len(), alloc);
        for &idx in queue.as_slice() {
            out.push(String::from_str_in(self.packages.as_slice()[idx].name.as_str(), alloc));
        }
        out.as_mut_slice().sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        out
    }

    /// Maps workspace-relative changed file paths to the deepest owning workspace package, sorted
    /// and deduplicated.
    pub fn packages_for_changed_files_in<B: Allocator + Copy>(
        &self,
        changed_files: &[&str],
        alloc: B,
    ) -> Vec<String<B>, B> {
        let mut out = Vec::new_in(alloc);
        for &raw_file in changed_files {
            let file = raw_file.trim_start_matches("./");
            let mut best: Option<(&str, usize)> = None;
            for pkg in self.packages.as_slice() {
                let dir = pkg.dir.as_str().trim_start_matches("./").trim_end_matches('/');
                let matched_len = if dir.is_empty() || dir == "." {
                    Some(0usize)
                } else if file == dir
                    || (file.starts_with(dir) && file.as_bytes().get(dir.len()) == Some(&b'/'))
                {
                    Some(dir.len())
                } else {
                    None
                };
                if let Some(len) = matched_len
                    && best.is_none_or(|(_, best_len)| len > best_len)
                {
                    best = Some((pkg.name.as_str(), len));
                }
            }
            if let Some((pkg_name, _)) = best
                && !out.as_slice().iter().any(|s: &String<B>| s.as_str() == pkg_name)
            {
                out.push(String::from_str_in(pkg_name, alloc));
            }
        }
        out.as_mut_slice().sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
        out
    }

    fn index_of(&self, name: &str) -> Option<usize> {
        self.packages.as_slice().iter().position(|p| p.name.as_str() == name)
    }
}

/// Iterative glob matcher supporting `*` (zero or more bytes) and `?` (one UTF-8 char).
pub fn glob_match(pattern: &str, text: &str) -> bool {
    let p = pattern.as_bytes();
    let t = text.as_bytes();
    let (mut pi, mut ti) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < t.len() {
        if pi < p.len() && p[pi] == b'*' {
            star_pi = Some(pi);
            pi += 1;
            star_ti = ti;
        } else if pi < p.len() && p[pi] == b'?' && text.is_char_boundary(ti) {
            pi += 1;
            // Advance one full UTF-8 character in `text`.
            let ch_len = text[ti..].chars().next().map_or(1, char::len_utf8);
            ti += ch_len;
        } else if pi < p.len() && p[pi] == t[ti] {
            pi += 1;
            ti += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*' {
        pi += 1;
    }
    pi == p.len()
}

/// Parses a single `Cargo.toml` text slice into a [`WorkspacePkg`] (extracting `[package] name`
/// and all `[dependencies]` / `[dev-dependencies]` / `[build-dependencies]` / target deps).
pub fn parse_cargo_toml_pkg<A: Allocator + Copy>(
    dir: &str,
    toml: &str,
    alloc: A,
) -> Option<WorkspacePkg<A>> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Section {
        Other,
        Package,
        Deps,
        DepSubtable,
    }

    let mut section = Section::Other;
    let mut pkg_name: Option<String<A>> = None;
    let mut deps: Vec<String<A>, A> = Vec::new_in(alloc);
    let mut subtable_default: Option<String<A>> = None;
    let mut subtable_renamed = false;

    for raw_line in toml.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            // Flush any previous `[dependencies.foo]` subtable that had no `package = "..."`.
            if section == Section::DepSubtable
                && !subtable_renamed
                && let Some(dep_name) = subtable_default.take()
            {
                push_unique_str(&mut deps, dep_name.as_str(), alloc);
            }
            subtable_default = None;
            subtable_renamed = false;

            if line.starts_with("[[") {
                section = Section::Other;
                continue;
            }
            let header = line[1..line.len() - 1].trim();
            if header == "package" {
                section = Section::Package;
            } else if is_deps_section(header) {
                section = Section::Deps;
            } else if let Some(dep_key) = parse_dep_subtable_key(header) {
                section = Section::DepSubtable;
                subtable_default = Some(String::from_str_in(dep_key, alloc));
            } else {
                section = Section::Other;
            }
            continue;
        }

        let Some((raw_key, raw_val)) = line.split_once('=') else {
            continue;
        };
        let key = raw_key.trim().trim_matches('"').trim_matches('\'');
        let val = raw_val.trim();

        match section {
            Section::Package => {
                if key == "name"
                    && pkg_name.is_none()
                    && let Some(name) = parse_toml_quoted(val)
                {
                    pkg_name = Some(String::from_str_in(name, alloc));
                }
            }
            Section::Deps => {
                // Handle dotted key `foo.workspace = true` or `foo.package = "real-foo"`.
                let (dep_key, sub_key) = match key.split_once('.') {
                    Some((lhs, rhs)) => (lhs.trim().trim_matches('"').trim_matches('\''), Some(rhs.trim())),
                    None => (key, None),
                };
                if dep_key.is_empty() {
                    continue;
                }
                if sub_key == Some("package")
                    && let Some(real_name) = parse_toml_quoted(val)
                {
                    push_unique_str(&mut deps, real_name, alloc);
                } else if sub_key.is_none()
                    && let Some(real_name) = extract_inline_package_rename(val)
                {
                    push_unique_str(&mut deps, real_name, alloc);
                } else {
                    push_unique_str(&mut deps, dep_key, alloc);
                }
            }
            Section::DepSubtable => {
                if key == "package"
                    && let Some(real_name) = parse_toml_quoted(val)
                {
                    push_unique_str(&mut deps, real_name, alloc);
                    subtable_renamed = true;
                }
            }
            Section::Other => {}
        }
    }

    if section == Section::DepSubtable
        && !subtable_renamed
        && let Some(dep_name) = subtable_default
    {
        push_unique_str(&mut deps, dep_name.as_str(), alloc);
    }

    let name = pkg_name?;
    deps.as_mut_slice().sort_unstable_by(|a, b| a.as_str().cmp(b.as_str()));
    Some(WorkspacePkg {
        name,
        dir: String::from_str_in(dir.trim_start_matches("./").trim_end_matches('/'), alloc),
        deps,
    })
}

/// Extracts `[workspace] members = [...]` string entries from a root `Cargo.toml`.
pub fn parse_workspace_members<A: Allocator + Copy>(
    root_toml: &str,
    alloc: A,
) -> Vec<String<A>, A> {
    parse_workspace_string_array(root_toml, "members", alloc)
}

/// Extracts `[workspace] exclude = [...]` string entries from a root `Cargo.toml`.
pub fn parse_workspace_excludes<A: Allocator + Copy>(
    root_toml: &str,
    alloc: A,
) -> Vec<String<A>, A> {
    parse_workspace_string_array(root_toml, "exclude", alloc)
}

fn parse_workspace_string_array<A: Allocator + Copy>(
    toml: &str,
    array_key: &str,
    alloc: A,
) -> Vec<String<A>, A> {
    let mut out = Vec::new_in(alloc);
    let mut in_workspace = false;
    let mut in_array = false;

    for raw_line in toml.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if !in_array && line.starts_with('[') {
            in_workspace = line == "[workspace]";
            continue;
        }
        if !in_workspace {
            continue;
        }
        let scan = if in_array {
            line
        } else if let Some((k, v)) = line.split_once('=')
            && k.trim() == array_key
        {
            let Some(after) = v.trim().strip_prefix('[') else {
                continue;
            };
            in_array = true;
            after
        } else {
            continue;
        };

        let mut rest = scan;
        while !rest.is_empty() {
            let trimmed = rest.trim_start_matches(|c: char| c.is_ascii_whitespace() || c == ',');
            if trimmed.is_empty() {
                break;
            }
            if trimmed.starts_with(']') {
                in_array = false;
                break;
            }
            if let Some(q) = trimmed.as_bytes().first().copied().filter(|&b| b == b'"' || b == b'\'')
                && let Some(after_q) = trimmed.get(1..)
                && let Some(end) = after_q.find(q as char)
            {
                if let Some(item) = after_q.get(..end)
                    && !item.is_empty()
                {
                    out.push(String::from_str_in(item, alloc));
                }
                rest = after_q.get(end + 1..).unwrap_or("");
            } else {
                break;
            }
        }
    }
    out
}

fn strip_toml_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_double = false;
    let mut in_single = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_double {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_double = false;
            }
        } else if in_single {
            if b == b'\'' {
                in_single = false;
            }
        } else if b == b'"' {
            in_double = true;
        } else if b == b'\'' {
            in_single = true;
        } else if b == b'#' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

fn parse_toml_quoted(raw: &str) -> Option<&str> {
    let trimmed = raw.trim();
    let q = trimmed.as_bytes().first().copied()?;
    if q != b'"' && q != b'\'' {
        return None;
    }
    let rest = trimmed.get(1..)?;
    let end = rest.find(q as char)?;
    rest.get(..end)
}

fn is_deps_section(header: &str) -> bool {
    matches!(header, "dependencies" | "dev-dependencies" | "build-dependencies")
        || (header.starts_with("target.")
            && (header.ends_with(".dependencies")
                || header.ends_with(".dev-dependencies")
                || header.ends_with(".build-dependencies")))
}

fn parse_dep_subtable_key(header: &str) -> Option<&str> {
    for prefix in ["dependencies.", "dev-dependencies.", "build-dependencies."] {
        if let Some(rest) = header.strip_prefix(prefix) {
            let key = rest.split('.').next()?.trim().trim_matches('"').trim_matches('\'');
            if !key.is_empty() {
                return Some(key);
            }
        }
    }
    None
}

fn extract_inline_package_rename(val: &str) -> Option<&str> {
    let trimmed = val.trim();
    let inner = trimmed.strip_prefix('{')?.strip_suffix('}')?;
    for part in inner.split(',') {
        if let Some((k, v)) = part.split_once('=')
            && k.trim() == "package"
        {
            return parse_toml_quoted(v);
        }
    }
    None
}

fn push_unique_str<A: Allocator + Copy>(list: &mut Vec<String<A>, A>, value: &str, alloc: A) {
    if !list.as_slice().iter().any(|existing| existing.as_str() == value) {
        list.push(String::from_str_in(value, alloc));
    }
}

// ---------------------------------------------------------------------------
// Source file input & query hit types
// ---------------------------------------------------------------------------

/// A Rust source file supplied to the sans-IO indexer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceFile<'a> {
    pub krate: &'a str,
    pub path: &'a str,
    pub text: &'a str,
}

/// Result row for `pkg(...)`, `deps(...)`, `rdeps(...)`, `changed()`.
#[derive(Debug)]
pub struct PkgHit<A: Allocator> {
    pub name: String<A>,
    pub dir: String<A>,
    pub dep_count: usize,
}

impl<A: Allocator, B: Allocator> PartialEq<PkgHit<B>> for PkgHit<A> {
    fn eq(&self, other: &PkgHit<B>) -> bool {
        self.name == other.name && self.dir == other.dir && self.dep_count == other.dep_count
    }
}

impl<A: Allocator> Eq for PkgHit<A> {}

impl<A: Allocator> PkgHit<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> PkgHit<B> {
        PkgHit {
            name: String::from_str_in(self.name.as_str(), alloc),
            dir: String::from_str_in(self.dir.as_str(), alloc),
            dep_count: self.dep_count,
        }
    }
}

/// Result row for `sigs(<TypeOrMod>)`.
#[derive(Debug)]
pub struct SigHit<A: Allocator> {
    pub krate: String<A>,
    pub path: String<A>,
    pub line: u32,
    pub owner: String<A>,
    pub name: String<A>,
    pub signature: String<A>,
    pub doc: String<A>,
}

impl<A: Allocator, B: Allocator> PartialEq<SigHit<B>> for SigHit<A> {
    fn eq(&self, other: &SigHit<B>) -> bool {
        self.krate == other.krate
            && self.path == other.path
            && self.line == other.line
            && self.owner == other.owner
            && self.name == other.name
            && self.signature == other.signature
            && self.doc == other.doc
    }
}

impl<A: Allocator> Eq for SigHit<A> {}

impl<A: Allocator> SigHit<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> SigHit<B> {
        SigHit {
            krate: String::from_str_in(self.krate.as_str(), alloc),
            path: String::from_str_in(self.path.as_str(), alloc),
            line: self.line,
            owner: String::from_str_in(self.owner.as_str(), alloc),
            name: String::from_str_in(self.name.as_str(), alloc),
            signature: String::from_str_in(self.signature.as_str(), alloc),
            doc: String::from_str_in(self.doc.as_str(), alloc),
        }
    }
}

/// Result row for `fields(<Type>)` (struct field or enum variant).
#[derive(Debug)]
pub struct FieldHit<A: Allocator> {
    pub krate: String<A>,
    pub path: String<A>,
    pub line: u32,
    pub owner: String<A>,
    pub owner_kind: &'static str,
    pub name: String<A>,
    pub ty: String<A>,
    pub vis: String<A>,
    pub doc: String<A>,
}

impl<A: Allocator, B: Allocator> PartialEq<FieldHit<B>> for FieldHit<A> {
    fn eq(&self, other: &FieldHit<B>) -> bool {
        self.krate == other.krate
            && self.path == other.path
            && self.line == other.line
            && self.owner == other.owner
            && self.owner_kind == other.owner_kind
            && self.name == other.name
            && self.ty == other.ty
            && self.vis == other.vis
            && self.doc == other.doc
    }
}

impl<A: Allocator> Eq for FieldHit<A> {}

impl<A: Allocator> FieldHit<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> FieldHit<B> {
        FieldHit {
            krate: String::from_str_in(self.krate.as_str(), alloc),
            path: String::from_str_in(self.path.as_str(), alloc),
            line: self.line,
            owner: String::from_str_in(self.owner.as_str(), alloc),
            owner_kind: self.owner_kind,
            name: String::from_str_in(self.name.as_str(), alloc),
            ty: String::from_str_in(self.ty.as_str(), alloc),
            vis: String::from_str_in(self.vis.as_str(), alloc),
            doc: String::from_str_in(self.doc.as_str(), alloc),
        }
    }
}

/// Result row for `item(<NameOrPath>)`.
#[derive(Debug)]
pub struct ItemHit<A: Allocator> {
    pub krate: String<A>,
    pub path: String<A>,
    pub kind: &'static str,
    pub owner: String<A>,
    pub name: String<A>,
    pub start_line: u32,
    pub end_line: u32,
    pub source: String<A>,
}

impl<A: Allocator, B: Allocator> PartialEq<ItemHit<B>> for ItemHit<A> {
    fn eq(&self, other: &ItemHit<B>) -> bool {
        self.krate == other.krate
            && self.path == other.path
            && self.kind == other.kind
            && self.owner == other.owner
            && self.name == other.name
            && self.start_line == other.start_line
            && self.end_line == other.end_line
            && self.source == other.source
    }
}

impl<A: Allocator> Eq for ItemHit<A> {}

impl<A: Allocator> ItemHit<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> ItemHit<B> {
        ItemHit {
            krate: String::from_str_in(self.krate.as_str(), alloc),
            path: String::from_str_in(self.path.as_str(), alloc),
            kind: self.kind,
            owner: String::from_str_in(self.owner.as_str(), alloc),
            name: String::from_str_in(self.name.as_str(), alloc),
            start_line: self.start_line,
            end_line: self.end_line,
            source: String::from_str_in(self.source.as_str(), alloc),
        }
    }
}

/// Result row for `callers(<ident>)`.
#[derive(Debug)]
pub struct CallerHit<A: Allocator> {
    pub krate: String<A>,
    pub path: String<A>,
    pub line: u32,
    pub enclosing: String<A>,
    pub snippet: String<A>,
}

impl<A: Allocator, B: Allocator> PartialEq<CallerHit<B>> for CallerHit<A> {
    fn eq(&self, other: &CallerHit<B>) -> bool {
        self.krate == other.krate
            && self.path == other.path
            && self.line == other.line
            && self.enclosing == other.enclosing
            && self.snippet == other.snippet
    }
}

impl<A: Allocator> Eq for CallerHit<A> {}

impl<A: Allocator> CallerHit<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> CallerHit<B> {
        CallerHit {
            krate: String::from_str_in(self.krate.as_str(), alloc),
            path: String::from_str_in(self.path.as_str(), alloc),
            line: self.line,
            enclosing: String::from_str_in(self.enclosing.as_str(), alloc),
            snippet: String::from_str_in(self.snippet.as_str(), alloc),
        }
    }
}

/// Determinism classification of a `#[test]` / `#[bstd::test]` function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TestKind {
    Pure,
    DetSim,
    NonDet,
}

impl TestKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            TestKind::Pure => "pure",
            TestKind::DetSim => "sim",
            TestKind::NonDet => "nondet",
        }
    }

    pub const fn matches(self, filter: TestFilter) -> bool {
        match filter {
            TestFilter::All => true,
            TestFilter::Pure => matches!(self, TestKind::Pure),
            TestFilter::DetSim => matches!(self, TestKind::DetSim),
            TestFilter::NonDet => matches!(self, TestKind::NonDet),
        }
    }
}

/// Result row for `tests(...)`.
#[derive(Debug)]
pub struct TestHit<A: Allocator> {
    pub krate: String<A>,
    pub path: String<A>,
    pub line: u32,
    pub name: String<A>,
    pub kind: TestKind,
    pub reason: String<A>,
}

impl<A: Allocator, B: Allocator> PartialEq<TestHit<B>> for TestHit<A> {
    fn eq(&self, other: &TestHit<B>) -> bool {
        self.krate == other.krate
            && self.path == other.path
            && self.line == other.line
            && self.name == other.name
            && self.kind == other.kind
            && self.reason == other.reason
    }
}

impl<A: Allocator> Eq for TestHit<A> {}

impl<A: Allocator> TestHit<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> TestHit<B> {
        TestHit {
            krate: String::from_str_in(self.krate.as_str(), alloc),
            path: String::from_str_in(self.path.as_str(), alloc),
            line: self.line,
            name: String::from_str_in(self.name.as_str(), alloc),
            kind: self.kind,
            reason: String::from_str_in(self.reason.as_str(), alloc),
        }
    }
}

// ---------------------------------------------------------------------------
// Compact token stream via blaze-lex
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokKind {
    Ident,
    RawIdent,
    OuterDoc,
    Literal,
    Lifetime,
    Semi,
    Comma,
    Dot,
    OpenParen,
    CloseParen,
    OpenBrace,
    CloseBrace,
    OpenBracket,
    CloseBracket,
    Pound,
    Colon,
    Eq,
    Bang,
    Lt,
    Gt,
    Other,
}

#[derive(Clone, Copy, Debug)]
struct Tok {
    kind: TokKind,
    start: u32,
    end: u32,
}

impl Tok {
    #[inline]
    fn text<'a>(self, src: &'a str) -> &'a str {
        &src[self.start as usize..self.end as usize]
    }

    /// Identifier text with leading `r#` stripped for `RawIdent`.
    #[inline]
    fn ident<'a>(self, src: &'a str) -> Option<&'a str> {
        match self.kind {
            TokKind::Ident => Some(self.text(src)),
            TokKind::RawIdent => Some(self.text(src).strip_prefix("r#").unwrap_or(self.text(src))),
            _ => None,
        }
    }

    #[inline]
    fn is_kw(self, src: &str, kw: &str) -> bool {
        self.kind == TokKind::Ident && self.text(src) == kw
    }
}

struct LexedFile<'a, A: Allocator> {
    file: SourceFile<'a>,
    toks: Vec<Tok, A>,
    line_starts: Vec<u32, A>,
}

impl<'a, A: Allocator> LexedFile<'a, A> {
    fn lex(file: SourceFile<'a>, alloc: A) -> LexedFile<'a, A>
    where
        A: Copy,
    {
        let mut line_starts = Vec::new_in(alloc);
        line_starts.push(0);
        for (i, &b) in file.text.as_bytes().iter().enumerate() {
            if b == b'\n' && let Ok(next) = u32::try_from(i + 1) {
                line_starts.push(next);
            }
        }

        let mut toks = Vec::new_in(alloc);
        let mut pos = 0u32;
        for token in tokenize(file.text, FrontmatterAllowed::No, Cpu::BASELINE) {
            let start = pos;
            let end = pos.saturating_add(token.len);
            pos = end;

            let kind = match token.kind {
                TokenKind::Whitespace
                | TokenKind::LineComment { doc_style: None | Some(DocStyle::Inner) }
                | TokenKind::BlockComment { doc_style: None | Some(DocStyle::Inner), .. }
                | TokenKind::Frontmatter { .. }
                | TokenKind::Eof => continue,
                TokenKind::LineComment { doc_style: Some(DocStyle::Outer) }
                | TokenKind::BlockComment { doc_style: Some(DocStyle::Outer), .. } => {
                    TokKind::OuterDoc
                }
                TokenKind::Ident | TokenKind::ForcedKeywordIdent => TokKind::Ident,
                TokenKind::RawIdent => TokKind::RawIdent,
                TokenKind::Literal { .. } => TokKind::Literal,
                TokenKind::Lifetime { .. } | TokenKind::RawLifetime => TokKind::Lifetime,
                TokenKind::Semi => TokKind::Semi,
                TokenKind::Comma => TokKind::Comma,
                TokenKind::Dot => TokKind::Dot,
                TokenKind::OpenParen => TokKind::OpenParen,
                TokenKind::CloseParen => TokKind::CloseParen,
                TokenKind::OpenBrace => TokKind::OpenBrace,
                TokenKind::CloseBrace => TokKind::CloseBrace,
                TokenKind::OpenBracket => TokKind::OpenBracket,
                TokenKind::CloseBracket => TokKind::CloseBracket,
                TokenKind::Pound => TokKind::Pound,
                TokenKind::Colon => TokKind::Colon,
                TokenKind::Eq => TokKind::Eq,
                TokenKind::Bang => TokKind::Bang,
                TokenKind::Lt => TokKind::Lt,
                TokenKind::Gt => TokKind::Gt,
                _ => TokKind::Other,
            };
            toks.push(Tok { kind, start, end });
        }

        LexedFile { file, toks, line_starts }
    }

    #[inline]
    fn line_of(&self, byte_offset: u32) -> u32 {
        let idx = self.line_starts.as_slice().partition_point(|&s| s <= byte_offset);
        u32::try_from(idx.max(1)).unwrap_or(u32::MAX)
    }

    fn line_text(&self, line_1based: u32) -> &'a str {
        let idx = (line_1based as usize).saturating_sub(1);
        let starts = self.line_starts.as_slice();
        let Some(&start) = starts.get(idx) else {
            return "";
        };
        let end = starts
            .get(idx + 1)
            .copied()
            .unwrap_or_else(|| u32::try_from(self.file.text.len()).unwrap_or(u32::MAX));
        let raw = &self.file.text[start as usize..end as usize];
        raw.trim_end_matches(['\r', '\n'])
    }
}

// ---------------------------------------------------------------------------
// Public scan entry points
// ---------------------------------------------------------------------------

/// Extracts all matching function and method signatures for `sigs(<target>)`.
pub fn scan_sigs_in<A: Allocator + Copy>(
    files: &[SourceFile<'_>],
    target: &str,
    alloc: A,
) -> Vec<SigHit<A>, A> {
    let mut out = Vec::new_in(alloc);
    for &file in files {
        let lexed = LexedFile::lex(file, alloc);
        let mut sink = ScanSink::Sigs { target, out: &mut out };
        scan_block(&lexed, 0, lexed.toks.len(), &BlockCtx::root(), 0, &mut sink, alloc);
    }
    out.as_mut_slice().sort_unstable_by(|a, b| {
        a.path
            .as_str()
            .cmp(b.path.as_str())
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.name.as_str().cmp(b.name.as_str()))
    });
    out
}

/// Extracts all struct fields and enum variants for `fields(<target>)`.
pub fn scan_fields_in<A: Allocator + Copy>(
    files: &[SourceFile<'_>],
    target: &str,
    alloc: A,
) -> Vec<FieldHit<A>, A> {
    let mut out = Vec::new_in(alloc);
    for &file in files {
        let lexed = LexedFile::lex(file, alloc);
        let mut sink = ScanSink::Fields { target, out: &mut out };
        scan_block(&lexed, 0, lexed.toks.len(), &BlockCtx::root(), 0, &mut sink, alloc);
    }
    out.as_mut_slice().sort_unstable_by(|a, b| {
        a.path
            .as_str()
            .cmp(b.path.as_str())
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.name.as_str().cmp(b.name.as_str()))
    });
    out
}

/// Extracts exact source slices for `item(<target>)`.
pub fn scan_items_in<A: Allocator + Copy>(
    files: &[SourceFile<'_>],
    target: &str,
    alloc: A,
) -> Vec<ItemHit<A>, A> {
    let mut out = Vec::new_in(alloc);
    for &file in files {
        let lexed = LexedFile::lex(file, alloc);
        let mut sink = ScanSink::Items { target, out: &mut out };
        scan_block(&lexed, 0, lexed.toks.len(), &BlockCtx::root(), 0, &mut sink, alloc);
    }
    out.as_mut_slice().sort_unstable_by(|a, b| {
        a.path
            .as_str()
            .cmp(b.path.as_str())
            .then_with(|| a.start_line.cmp(&b.start_line))
            .then_with(|| a.name.as_str().cmp(b.name.as_str()))
    });
    out
}

/// Extracts all `#[test]` / `#[bstd::test]` functions matching `filter` with determinism reasons.
pub fn scan_tests_in<A: Allocator + Copy>(
    files: &[SourceFile<'_>],
    filter: TestFilter,
    alloc: A,
) -> Vec<TestHit<A>, A> {
    let mut out = Vec::new_in(alloc);
    for &file in files {
        let lexed = LexedFile::lex(file, alloc);
        let mut sink = ScanSink::Tests { filter, out: &mut out };
        scan_block(&lexed, 0, lexed.toks.len(), &BlockCtx::root(), 0, &mut sink, alloc);
    }
    out.as_mut_slice().sort_unstable_by(|a, b| {
        a.path
            .as_str()
            .cmp(b.path.as_str())
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.name.as_str().cmp(b.name.as_str()))
    });
    out
}

/// Finds every call/reference site of `ident` across `files` with enclosing function context.
pub fn scan_callers_in<A: Allocator + Copy>(
    files: &[SourceFile<'_>],
    ident: &str,
    alloc: A,
) -> Vec<CallerHit<A>, A> {
    let mut out = Vec::new_in(alloc);
    for &file in files {
        // Fast pre-filter: if the substring isn't in the raw text at all, skip lexing.
        if !file.text.contains(ident) {
            continue;
        }
        let lexed = LexedFile::lex(file, alloc);
        let mut fn_spans: Vec<FnSpan<'_>, A> = Vec::new_in(alloc);
        let mut sink = ScanSink::FnSpans { out: &mut fn_spans };
        scan_block(&lexed, 0, lexed.toks.len(), &BlockCtx::root(), 0, &mut sink, alloc);
        collect_callers_in_file(&lexed, ident, fn_spans.as_slice(), &mut out, alloc);
    }
    out.as_mut_slice().sort_unstable_by(|a, b| {
        a.path
            .as_str()
            .cmp(b.path.as_str())
            .then_with(|| a.line.cmp(&b.line))
    });
    out
}

// ---------------------------------------------------------------------------
// Single-pass structural block scanner
// ---------------------------------------------------------------------------

struct FnSpan<'a> {
    owner: &'a str,
    name: &'a str,
    name_tok: usize,
    body_start_tok: usize,
    body_end_tok: usize,
}

enum ScanSink<'s, 'src, A: Allocator> {
    Sigs { target: &'s str, out: &'s mut Vec<SigHit<A>, A> },
    Fields { target: &'s str, out: &'s mut Vec<FieldHit<A>, A> },
    Items { target: &'s str, out: &'s mut Vec<ItemHit<A>, A> },
    Tests { filter: TestFilter, out: &'s mut Vec<TestHit<A>, A> },
    FnSpans { out: &'s mut Vec<FnSpan<'src>, A> },
}

struct BlockCtx<'a> {
    owner_type: &'a str,
    impl_trait: &'a str,
    mod_name: &'a str,
}

impl BlockCtx<'static> {
    const fn root() -> BlockCtx<'static> {
        BlockCtx { owner_type: "", impl_trait: "", mod_name: "" }
    }
}

struct LeadingMeta<'a> {
    lead_start: Option<u32>,
    first_doc: Option<&'a str>,
    is_test: bool,
    is_bstd_test: bool,
}

impl LeadingMeta<'_> {
    const fn empty() -> LeadingMeta<'static> {
        LeadingMeta { lead_start: None, first_doc: None, is_test: false, is_bstd_test: false }
    }
}

fn scan_block<'src, A: Allocator + Copy>(
    lexed: &LexedFile<'src, A>,
    start: usize,
    end: usize,
    ctx: &BlockCtx<'src>,
    depth: usize,
    sink: &mut ScanSink<'_, 'src, A>,
    alloc: A,
) {
    if depth >= MAX_BLOCK_DEPTH {
        return;
    }
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let mut i = start;

    while i < end {
        let mut meta = LeadingMeta::empty();

        // 1. Collect leading outer doc comments and `#[...]` outer attributes.
        while i < end {
            if toks[i].kind == TokKind::OuterDoc {
                if meta.lead_start.is_none() {
                    meta.lead_start = Some(toks[i].start);
                }
                if meta.first_doc.is_none() {
                    meta.first_doc = extract_doc_line(toks[i].text(src));
                }
                i += 1;
                continue;
            }
            if toks[i].kind == TokKind::Pound && i + 1 < end {
                // Skip inner attribute `#![...]` without attaching it to the next item.
                if toks[i + 1].kind == TokKind::Bang
                    && i + 2 < end
                    && toks[i + 2].kind == TokKind::OpenBracket
                {
                    if let Some(close) = find_matching(toks, i + 2, end) {
                        i = close + 1;
                        meta = LeadingMeta::empty();
                        continue;
                    }
                    break;
                }
                if toks[i + 1].kind == TokKind::OpenBracket {
                    if meta.lead_start.is_none() {
                        meta.lead_start = Some(toks[i].start);
                    }
                    if let Some(close) = find_matching(toks, i + 1, end) {
                        classify_test_attr(toks, i + 2, close, src, &mut meta);
                        i = close + 1;
                        continue;
                    }
                    break;
                }
            }
            break;
        }
        if i >= end {
            break;
        }

        let item_kw_start = toks[i].start;

        // 2. Optional visibility: `pub` / `pub(...)`.
        if toks[i].is_kw(src, "pub") {
            i += 1;
            if i < end
                && toks[i].kind == TokKind::OpenParen
                && let Some(close) = find_matching(toks, i, end)
            {
                i = close + 1;
            }
        }
        if i >= end {
            break;
        }

        // 3. Optional `default` qualifier (only when followed by an item/fn qualifier).
        if toks[i].is_kw(src, "default")
            && i + 1 < end
            && matches!(
                toks[i + 1].ident(src),
                Some("fn" | "const" | "async" | "unsafe" | "extern" | "type" | "impl")
            )
        {
            i += 1;
        }

        // 4. Optional `const` / `async` / `unsafe` / `extern ["ABI"]` qualifiers.
        let mut is_const_item = false;
        let mut consumed_extern_block = false;
        loop {
            if i >= end {
                break;
            }
            if toks[i].is_kw(src, "const") {
                // Distinguish `const fn` / `const unsafe fn` / `const extern "C" fn` from `const NAME: T = ...;`.
                if i + 1 < end
                    && matches!(toks[i + 1].ident(src), Some("fn" | "unsafe" | "extern"))
                {
                    i += 1;
                    continue;
                }
                is_const_item = true;
                break;
            }
            if toks[i].is_kw(src, "async") && i + 1 < end && matches!(toks[i + 1].ident(src), Some("fn" | "unsafe")) {
                i += 1;
                continue;
            }
            if toks[i].is_kw(src, "unsafe")
                && i + 1 < end
                && matches!(toks[i + 1].ident(src), Some("fn" | "trait" | "impl" | "extern"))
            {
                i += 1;
                continue;
            }
            if toks[i].is_kw(src, "extern") {
                if i + 1 < end && toks[i + 1].is_kw(src, "crate") {
                    i = skip_to_semi(toks, i, end);
                    consumed_extern_block = true;
                    break;
                }
                let mut next = i + 1;
                if next < end && toks[next].kind == TokKind::Literal {
                    next += 1;
                }
                if next < end && toks[next].is_kw(src, "fn") {
                    i = next;
                    continue;
                }
                if next < end && toks[next].kind == TokKind::OpenBrace {
                    if let Some(close) = find_matching(toks, next, end) {
                        scan_block(lexed, next + 1, close, ctx, depth + 1, sink, alloc);
                        i = close + 1;
                    } else {
                        i = end;
                    }
                    consumed_extern_block = true;
                    break;
                }
            }
            break;
        }
        if consumed_extern_block || i >= end {
            continue;
        }

        // 5. Dispatch on the item keyword.
        if toks[i].is_kw(src, "fn") {
            i = handle_fn(lexed, i, end, item_kw_start, &meta, ctx, sink, alloc);
        } else if toks[i].is_kw(src, "struct") {
            i = handle_struct(lexed, i, end, item_kw_start, &meta, ctx, sink, alloc);
        } else if toks[i].is_kw(src, "enum") {
            i = handle_enum(lexed, i, end, item_kw_start, &meta, ctx, sink, alloc);
        } else if toks[i].is_kw(src, "trait") {
            i = handle_trait(lexed, i, end, item_kw_start, &meta, ctx, depth, sink, alloc);
        } else if toks[i].is_kw(src, "impl") {
            i = handle_impl(lexed, i, end, ctx, depth, sink, alloc);
        } else if toks[i].is_kw(src, "mod") {
            i = handle_mod(lexed, i, end, ctx, depth, sink, alloc);
        } else if is_const_item || toks[i].is_kw(src, "const") {
            i = handle_simple_item(lexed, i, end, "const", item_kw_start, &meta, ctx, sink, alloc);
        } else if toks[i].is_kw(src, "static") {
            i = handle_simple_item(lexed, i, end, "static", item_kw_start, &meta, ctx, sink, alloc);
        } else if toks[i].is_kw(src, "type") {
            i = handle_simple_item(lexed, i, end, "type", item_kw_start, &meta, ctx, sink, alloc);
        } else if toks[i].is_kw(src, "macro_rules") && i + 1 < end && toks[i + 1].kind == TokKind::Bang {
            i = skip_macro_item(toks, i, end);
        } else {
            // `use ...;`, macro invocations `foo!(...)`, or stray tokens inside blocks.
            i = skip_to_semi_or_brace_end(toks, i, end);
        }
    }
}

fn handle_fn<'src, A: Allocator + Copy>(
    lexed: &LexedFile<'src, A>,
    fn_kw_idx: usize,
    end: usize,
    sig_start_byte: u32,
    meta: &LeadingMeta<'src>,
    ctx: &BlockCtx<'src>,
    sink: &mut ScanSink<'_, 'src, A>,
    alloc: A,
) -> usize {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let name_idx = fn_kw_idx + 1;
    let Some(fn_name) = toks.get(name_idx).and_then(|t| t.ident(src)) else {
        return skip_to_semi_or_brace_end(toks, fn_kw_idx, end);
    };

    // Locate the signature terminator (`{` or `;`), skipping `<...>` generics and `(...)` params.
    let mut cur = name_idx + 1;
    if cur < end && toks[cur].kind == TokKind::Lt {
        cur = skip_angle_generics(toks, cur, end);
    }
    if cur < end
        && toks[cur].kind == TokKind::OpenParen
        && let Some(close_paren) = find_matching(toks, cur, end)
    {
        cur = close_paren + 1;
    }

    let mut term_idx = None;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    while cur < end {
        match toks[cur].kind {
            TokKind::OpenParen => paren += 1,
            TokKind::CloseParen => paren = paren.saturating_sub(1),
            TokKind::OpenBracket => bracket += 1,
            TokKind::CloseBracket => bracket = bracket.saturating_sub(1),
            TokKind::OpenBrace | TokKind::Semi if paren == 0 && bracket == 0 => {
                term_idx = Some(cur);
                break;
            }
            _ => {}
        }
        cur += 1;
    }

    let Some(term) = term_idx else {
        return end;
    };
    let sig_end_byte = toks[term].start;
    let (body_close_tok, item_end_byte, next_idx) = if toks[term].kind == TokKind::OpenBrace {
        if let Some(close) = find_matching(toks, term, end) {
            (Some(close), toks[close].end, close + 1)
        } else {
            return end;
        }
    } else {
        (None, toks[term].end, term + 1)
    };

    let line = lexed.line_of(sig_start_byte);

    match sink {
        ScanSink::Sigs { target, out } => {
            if sig_matches(target, ctx, lexed.file.path) {
                let raw_sig = &src[sig_start_byte as usize..sig_end_byte as usize];
                out.push(SigHit {
                    krate: String::from_str_in(lexed.file.krate, alloc),
                    path: String::from_str_in(lexed.file.path, alloc),
                    line,
                    owner: String::from_str_in(ctx.owner_type, alloc),
                    name: String::from_str_in(fn_name, alloc),
                    signature: normalize_ws(raw_sig, alloc),
                    doc: String::from_str_in(meta.first_doc.unwrap_or(""), alloc),
                });
            }
        }
        ScanSink::Items { target, out } => {
            if item_matches(target, lexed.file.path, ctx, fn_name) {
                let slice_start = meta.lead_start.unwrap_or(sig_start_byte);
                let start_line = lexed.line_of(slice_start);
                let end_line = lexed.line_of(item_end_byte.saturating_sub(1).max(slice_start));
                out.push(ItemHit {
                    krate: String::from_str_in(lexed.file.krate, alloc),
                    path: String::from_str_in(lexed.file.path, alloc),
                    kind: "fn",
                    owner: String::from_str_in(ctx.owner_type, alloc),
                    name: String::from_str_in(fn_name, alloc),
                    start_line,
                    end_line,
                    source: String::from_str_in(&src[slice_start as usize..item_end_byte as usize], alloc),
                });
            }
        }
        ScanSink::Tests { filter, out } => {
            if meta.is_test
                && let Some(close) = body_close_tok
            {
                let (kind, reason) =
                    classify_test_body(&toks[term + 1..close], src, meta.is_bstd_test);
                if kind.matches(*filter) {
                    out.push(TestHit {
                        krate: String::from_str_in(lexed.file.krate, alloc),
                        path: String::from_str_in(lexed.file.path, alloc),
                        line,
                        name: String::from_str_in(fn_name, alloc),
                        kind,
                        reason: String::from_str_in(reason, alloc),
                    });
                }
            }
        }
        ScanSink::FnSpans { out } => {
            if let Some(close) = body_close_tok {
                out.push(FnSpan {
                    owner: ctx.owner_type,
                    name: fn_name,
                    name_tok: name_idx,
                    body_start_tok: term,
                    body_end_tok: close,
                });
            }
        }
        ScanSink::Fields { .. } => {}
    }

    next_idx
}

fn handle_struct<'src, A: Allocator + Copy>(
    lexed: &LexedFile<'src, A>,
    kw_idx: usize,
    end: usize,
    item_start_byte: u32,
    meta: &LeadingMeta<'src>,
    ctx: &BlockCtx<'src>,
    sink: &mut ScanSink<'_, 'src, A>,
    alloc: A,
) -> usize {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let Some(name) = toks.get(kw_idx + 1).and_then(|t| t.ident(src)) else {
        return skip_to_semi_or_brace_end(toks, kw_idx, end);
    };

    let mut cur = kw_idx + 2;
    if cur < end && toks[cur].kind == TokKind::Lt {
        cur = skip_angle_generics(toks, cur, end);
    }

    // Tuple struct: `struct Foo(pub A, B) where ...;`
    if cur < end && toks[cur].kind == TokKind::OpenParen {
        let Some(close_paren) = find_matching(toks, cur, end) else {
            return end;
        };
        let mut semi = close_paren + 1;
        while semi < end && toks[semi].kind != TokKind::Semi {
            semi += 1;
        }
        let item_end_byte = toks.get(semi).map_or(toks[close_paren].end, |t| t.end);
        let next_idx = if semi < end { semi + 1 } else { end };

        match sink {
            ScanSink::Items { target, out } => {
                if item_matches(target, lexed.file.path, ctx, name) {
                    push_item_hit(lexed, "struct", ctx.owner_type, name, meta.lead_start.unwrap_or(item_start_byte), item_end_byte, out, alloc);
                }
            }
            ScanSink::Fields { target, out } => {
                if field_owner_matches(target, lexed.file.path, name) {
                    extract_tuple_fields(lexed, name, cur + 1, close_paren, out, alloc);
                }
            }
            _ => {}
        }
        return next_idx;
    }

    // Named-field struct or unit struct (`;` or `{ ... }`).
    while cur < end && toks[cur].kind != TokKind::OpenBrace && toks[cur].kind != TokKind::Semi {
        cur += 1;
    }
    if cur >= end {
        return end;
    }
    if toks[cur].kind == TokKind::Semi {
        let item_end_byte = toks[cur].end;
        if let ScanSink::Items { target, out } = sink
            && item_matches(target, lexed.file.path, ctx, name)
        {
            push_item_hit(lexed, "struct", ctx.owner_type, name, meta.lead_start.unwrap_or(item_start_byte), item_end_byte, out, alloc);
        }
        return cur + 1;
    }

    let Some(close_brace) = find_matching(toks, cur, end) else {
        return end;
    };
    let item_end_byte = toks[close_brace].end;

    match sink {
        ScanSink::Items { target, out } => {
            if item_matches(target, lexed.file.path, ctx, name) {
                push_item_hit(lexed, "struct", ctx.owner_type, name, meta.lead_start.unwrap_or(item_start_byte), item_end_byte, out, alloc);
            }
        }
        ScanSink::Fields { target, out } => {
            if field_owner_matches(target, lexed.file.path, name) {
                extract_named_fields(lexed, name, cur + 1, close_brace, out, alloc);
            }
        }
        _ => {}
    }

    close_brace + 1
}

fn handle_enum<'src, A: Allocator + Copy>(
    lexed: &LexedFile<'src, A>,
    kw_idx: usize,
    end: usize,
    item_start_byte: u32,
    meta: &LeadingMeta<'src>,
    ctx: &BlockCtx<'src>,
    sink: &mut ScanSink<'_, 'src, A>,
    alloc: A,
) -> usize {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let Some(name) = toks.get(kw_idx + 1).and_then(|t| t.ident(src)) else {
        return skip_to_semi_or_brace_end(toks, kw_idx, end);
    };

    let mut cur = kw_idx + 2;
    if cur < end && toks[cur].kind == TokKind::Lt {
        cur = skip_angle_generics(toks, cur, end);
    }
    while cur < end && toks[cur].kind != TokKind::OpenBrace && toks[cur].kind != TokKind::Semi {
        cur += 1;
    }
    if cur >= end || toks[cur].kind != TokKind::OpenBrace {
        return (cur + 1).min(end);
    }
    let Some(close_brace) = find_matching(toks, cur, end) else {
        return end;
    };
    let item_end_byte = toks[close_brace].end;

    match sink {
        ScanSink::Items { target, out } => {
            if item_matches(target, lexed.file.path, ctx, name) {
                push_item_hit(lexed, "enum", ctx.owner_type, name, meta.lead_start.unwrap_or(item_start_byte), item_end_byte, out, alloc);
            }
        }
        ScanSink::Fields { target, out } => {
            if field_owner_matches(target, lexed.file.path, name) {
                extract_enum_variants(lexed, name, cur + 1, close_brace, out, alloc);
            }
        }
        _ => {}
    }

    close_brace + 1
}

fn handle_trait<'src, A: Allocator + Copy>(
    lexed: &LexedFile<'src, A>,
    kw_idx: usize,
    end: usize,
    item_start_byte: u32,
    meta: &LeadingMeta<'src>,
    ctx: &BlockCtx<'src>,
    depth: usize,
    sink: &mut ScanSink<'_, 'src, A>,
    alloc: A,
) -> usize {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let Some(name) = toks.get(kw_idx + 1).and_then(|t| t.ident(src)) else {
        return skip_to_semi_or_brace_end(toks, kw_idx, end);
    };

    let mut cur = kw_idx + 2;
    if cur < end && toks[cur].kind == TokKind::Lt {
        cur = skip_angle_generics(toks, cur, end);
    }
    while cur < end && toks[cur].kind != TokKind::OpenBrace && toks[cur].kind != TokKind::Semi {
        cur += 1;
    }
    if cur >= end {
        return end;
    }
    if toks[cur].kind == TokKind::Semi {
        if let ScanSink::Items { target, out } = sink
            && item_matches(target, lexed.file.path, ctx, name)
        {
            push_item_hit(lexed, "trait", ctx.owner_type, name, meta.lead_start.unwrap_or(item_start_byte), toks[cur].end, out, alloc);
        }
        return cur + 1;
    }
    let Some(close_brace) = find_matching(toks, cur, end) else {
        return end;
    };

    if let ScanSink::Items { target, out } = sink
        && item_matches(target, lexed.file.path, ctx, name)
    {
        push_item_hit(
            lexed,
            "trait",
            ctx.owner_type,
            name,
            meta.lead_start.unwrap_or(item_start_byte),
            toks[close_brace].end,
            out,
            alloc,
        );
    }

    let inner_ctx = BlockCtx { owner_type: name, impl_trait: "", mod_name: ctx.mod_name };
    scan_block(lexed, cur + 1, close_brace, &inner_ctx, depth + 1, sink, alloc);
    close_brace + 1
}

fn handle_impl<'src, A: Allocator + Copy>(
    lexed: &LexedFile<'src, A>,
    kw_idx: usize,
    end: usize,
    ctx: &BlockCtx<'src>,
    depth: usize,
    sink: &mut ScanSink<'_, 'src, A>,
    alloc: A,
) -> usize {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let mut cur = kw_idx + 1;
    if cur < end && toks[cur].kind == TokKind::Lt {
        cur = skip_angle_generics(toks, cur, end);
    }
    let header_start = cur;
    let mut brace_idx = None;
    let mut header_end = None;
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut for_idx = None;

    while cur < end {
        match toks[cur].kind {
            TokKind::Lt => angle += 1,
            TokKind::Gt => angle = angle.saturating_sub(1),
            TokKind::OpenParen => paren += 1,
            TokKind::CloseParen => paren = paren.saturating_sub(1),
            TokKind::OpenBracket => bracket += 1,
            TokKind::CloseBracket => bracket = bracket.saturating_sub(1),
            TokKind::OpenBrace if paren == 0 && bracket == 0 => {
                if header_end.is_none() {
                    header_end = Some(cur);
                }
                brace_idx = Some(cur);
                break;
            }
            TokKind::Semi if paren == 0 && bracket == 0 => return cur + 1,
            TokKind::Ident if angle == 0 && paren == 0 && bracket == 0 => {
                if toks[cur].is_kw(src, "where") && header_end.is_none() {
                    header_end = Some(cur);
                } else if toks[cur].is_kw(src, "for") && header_end.is_none() && for_idx.is_none() {
                    for_idx = Some(cur);
                }
            }
            _ => {}
        }
        cur += 1;
    }

    let Some(open_brace) = brace_idx else {
        return end;
    };
    let Some(close_brace) = find_matching(toks, open_brace, end) else {
        return end;
    };
    let h_end = header_end.unwrap_or(open_brace);
    let (impl_trait, owner_type) = if let Some(fi) = for_idx {
        (
            extract_primary_type_ident(&toks[header_start..fi], src),
            extract_primary_type_ident(&toks[fi + 1..h_end], src),
        )
    } else {
        ("", extract_primary_type_ident(&toks[header_start..h_end], src))
    };

    let inner_ctx = BlockCtx { owner_type, impl_trait, mod_name: ctx.mod_name };
    scan_block(lexed, open_brace + 1, close_brace, &inner_ctx, depth + 1, sink, alloc);
    close_brace + 1
}

fn handle_mod<'src, A: Allocator + Copy>(
    lexed: &LexedFile<'src, A>,
    kw_idx: usize,
    end: usize,
    _ctx: &BlockCtx<'src>,
    depth: usize,
    sink: &mut ScanSink<'_, 'src, A>,
    alloc: A,
) -> usize {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let Some(mod_name) = toks.get(kw_idx + 1).and_then(|t| t.ident(src)) else {
        return skip_to_semi_or_brace_end(toks, kw_idx, end);
    };
    let next = kw_idx + 2;
    if next < end && toks[next].kind == TokKind::OpenBrace {
        if let Some(close) = find_matching(toks, next, end) {
            let inner_ctx = BlockCtx { owner_type: "", impl_trait: "", mod_name };
            scan_block(lexed, next + 1, close, &inner_ctx, depth + 1, sink, alloc);
            return close + 1;
        }
        return end;
    }
    skip_to_semi_or_brace_end(toks, kw_idx, end)
}

fn handle_simple_item<'src, A: Allocator + Copy>(
    lexed: &LexedFile<'src, A>,
    kw_idx: usize,
    end: usize,
    kind: &'static str,
    item_start_byte: u32,
    meta: &LeadingMeta<'src>,
    ctx: &BlockCtx<'src>,
    sink: &mut ScanSink<'_, 'src, A>,
    alloc: A,
) -> usize {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let mut name_idx = kw_idx + 1;
    if kind == "static" && name_idx < end && toks[name_idx].is_kw(src, "mut") {
        name_idx += 1;
    }
    let name = toks.get(name_idx).and_then(|t| t.ident(src));
    let next_idx = skip_to_semi(toks, kw_idx, end);
    if let Some(item_name) = name
        && item_name != "_"
        && let ScanSink::Items { target, out } = sink
        && item_matches(target, lexed.file.path, ctx, item_name)
    {
        let item_end_byte = toks[next_idx.saturating_sub(1)].end;
        push_item_hit(
            lexed,
            kind,
            ctx.owner_type,
            item_name,
            meta.lead_start.unwrap_or(item_start_byte),
            item_end_byte,
            out,
            alloc,
        );
    }
    next_idx
}

fn push_item_hit<A: Allocator + Copy>(
    lexed: &LexedFile<'_, A>,
    kind: &'static str,
    owner: &str,
    name: &str,
    start_byte: u32,
    end_byte: u32,
    out: &mut Vec<ItemHit<A>, A>,
    alloc: A,
) {
    let start_line = lexed.line_of(start_byte);
    let end_line = lexed.line_of(end_byte.saturating_sub(1).max(start_byte));
    out.push(ItemHit {
        krate: String::from_str_in(lexed.file.krate, alloc),
        path: String::from_str_in(lexed.file.path, alloc),
        kind,
        owner: String::from_str_in(owner, alloc),
        name: String::from_str_in(name, alloc),
        start_line,
        end_line,
        source: String::from_str_in(&lexed.file.text[start_byte as usize..end_byte as usize], alloc),
    });
}

// ---------------------------------------------------------------------------
// Struct field & enum variant extractors
// ---------------------------------------------------------------------------

fn extract_named_fields<A: Allocator + Copy>(
    lexed: &LexedFile<'_, A>,
    owner: &str,
    start: usize,
    end: usize,
    out: &mut Vec<FieldHit<A>, A>,
    alloc: A,
) {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let mut i = start;

    while i < end {
        let mut first_doc: Option<&str> = None;
        while i < end {
            if toks[i].kind == TokKind::OuterDoc {
                if first_doc.is_none() {
                    first_doc = extract_doc_line(toks[i].text(src));
                }
                i += 1;
                continue;
            }
            if toks[i].kind == TokKind::Pound
                && i + 1 < end
                && toks[i + 1].kind == TokKind::OpenBracket
                && let Some(close) = find_matching(toks, i + 1, end)
            {
                i = close + 1;
                continue;
            }
            break;
        }
        if i >= end {
            break;
        }

        let vis_start = toks[i].start;
        let mut vis_end = vis_start;
        if toks[i].is_kw(src, "pub") {
            vis_end = toks[i].end;
            i += 1;
            if i < end
                && toks[i].kind == TokKind::OpenParen
                && let Some(close) = find_matching(toks, i, end)
            {
                vis_end = toks[close].end;
                i = close + 1;
            }
        }
        if i >= end {
            break;
        }
        let Some(field_name) = toks[i].ident(src) else {
            i = skip_to_comma(toks, i, end);
            continue;
        };
        let field_line = lexed.line_of(toks[i].start);
        i += 1;
        if i >= end || toks[i].kind != TokKind::Colon {
            i = skip_to_comma(toks, i, end);
            continue;
        }
        i += 1; // skip ':'
        if i >= end {
            break;
        }
        let ty_start_tok = i;
        let next_i = skip_to_comma(toks, i, end);
        let ty_end_tok = if next_i > ty_start_tok && toks[next_i - 1].kind == TokKind::Comma {
            next_i - 1
        } else {
            next_i
        };
        let ty_str = if ty_end_tok > ty_start_tok {
            let b0 = toks[ty_start_tok].start as usize;
            let b1 = toks[ty_end_tok - 1].end as usize;
            normalize_ws(&src[b0..b1], alloc)
        } else {
            String::new_in(alloc)
        };
        let vis_str = if vis_end > vis_start {
            normalize_ws(&src[vis_start as usize..vis_end as usize], alloc)
        } else {
            String::new_in(alloc)
        };
        out.push(FieldHit {
            krate: String::from_str_in(lexed.file.krate, alloc),
            path: String::from_str_in(lexed.file.path, alloc),
            line: field_line,
            owner: String::from_str_in(owner, alloc),
            owner_kind: "struct",
            name: String::from_str_in(field_name, alloc),
            ty: ty_str,
            vis: vis_str,
            doc: String::from_str_in(first_doc.unwrap_or(""), alloc),
        });
        i = next_i;
    }
}

fn extract_tuple_fields<A: Allocator + Copy>(
    lexed: &LexedFile<'_, A>,
    owner: &str,
    start: usize,
    end: usize,
    out: &mut Vec<FieldHit<A>, A>,
    alloc: A,
) {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let mut i = start;
    let mut idx = 0usize;

    while i < end {
        let mut first_doc: Option<&str> = None;
        while i < end {
            if toks[i].kind == TokKind::OuterDoc {
                if first_doc.is_none() {
                    first_doc = extract_doc_line(toks[i].text(src));
                }
                i += 1;
                continue;
            }
            if toks[i].kind == TokKind::Pound
                && i + 1 < end
                && toks[i + 1].kind == TokKind::OpenBracket
                && let Some(close) = find_matching(toks, i + 1, end)
            {
                i = close + 1;
                continue;
            }
            break;
        }
        if i >= end {
            break;
        }
        let line = lexed.line_of(toks[i].start);
        let vis_start = toks[i].start;
        let mut vis_end = vis_start;
        if toks[i].is_kw(src, "pub") {
            vis_end = toks[i].end;
            i += 1;
            if i < end
                && toks[i].kind == TokKind::OpenParen
                && let Some(close) = find_matching(toks, i, end)
            {
                vis_end = toks[close].end;
                i = close + 1;
            }
        }
        if i >= end {
            break;
        }
        let ty_start_tok = i;
        let next_i = skip_to_comma(toks, i, end);
        let ty_end_tok = if next_i > ty_start_tok && toks[next_i - 1].kind == TokKind::Comma {
            next_i - 1
        } else {
            next_i
        };
        if ty_end_tok > ty_start_tok {
            let b0 = toks[ty_start_tok].start as usize;
            let b1 = toks[ty_end_tok - 1].end as usize;
            let mut name = String::new_in(alloc);
            push_usize_dec(&mut name, idx);
            let vis_str = if vis_end > vis_start {
                normalize_ws(&src[vis_start as usize..vis_end as usize], alloc)
            } else {
                String::new_in(alloc)
            };
            out.push(FieldHit {
                krate: String::from_str_in(lexed.file.krate, alloc),
                path: String::from_str_in(lexed.file.path, alloc),
                line,
                owner: String::from_str_in(owner, alloc),
                owner_kind: "struct",
                name,
                ty: normalize_ws(&src[b0..b1], alloc),
                vis: vis_str,
                doc: String::from_str_in(first_doc.unwrap_or(""), alloc),
            });
            idx += 1;
        }
        i = next_i;
    }
}

fn extract_enum_variants<A: Allocator + Copy>(
    lexed: &LexedFile<'_, A>,
    owner: &str,
    start: usize,
    end: usize,
    out: &mut Vec<FieldHit<A>, A>,
    alloc: A,
) {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let mut i = start;

    while i < end {
        let mut first_doc: Option<&str> = None;
        while i < end {
            if toks[i].kind == TokKind::OuterDoc {
                if first_doc.is_none() {
                    first_doc = extract_doc_line(toks[i].text(src));
                }
                i += 1;
                continue;
            }
            if toks[i].kind == TokKind::Pound
                && i + 1 < end
                && toks[i + 1].kind == TokKind::OpenBracket
                && let Some(close) = find_matching(toks, i + 1, end)
            {
                i = close + 1;
                continue;
            }
            break;
        }
        if i >= end {
            break;
        }
        let Some(var_name) = toks[i].ident(src) else {
            i = skip_to_comma(toks, i, end);
            continue;
        };
        let line = lexed.line_of(toks[i].start);
        i += 1;

        let payload_start_tok = i;
        let next_i = skip_to_comma(toks, i, end);
        let payload_end_tok = if next_i > payload_start_tok && toks[next_i - 1].kind == TokKind::Comma {
            next_i - 1
        } else {
            next_i
        };
        let ty = if payload_end_tok > payload_start_tok {
            let b0 = toks[payload_start_tok].start as usize;
            let b1 = toks[payload_end_tok - 1].end as usize;
            normalize_ws(&src[b0..b1], alloc)
        } else {
            String::new_in(alloc)
        };

        out.push(FieldHit {
            krate: String::from_str_in(lexed.file.krate, alloc),
            path: String::from_str_in(lexed.file.path, alloc),
            line,
            owner: String::from_str_in(owner, alloc),
            owner_kind: "enum",
            name: String::from_str_in(var_name, alloc),
            ty,
            vis: String::new_in(alloc),
            doc: String::from_str_in(first_doc.unwrap_or(""), alloc),
        });
        i = next_i;
    }
}

// ---------------------------------------------------------------------------
// Test determinism classifier (comment- and string-safe!)
// ---------------------------------------------------------------------------

fn classify_test_attr(
    toks: &[Tok],
    inner_start: usize,
    inner_end: usize,
    src: &str,
    meta: &mut LeadingMeta<'_>,
) {
    if inner_start >= inner_end {
        return;
    }
    // Extract attribute path segments before any `( ... )` or `=`.
    let mut segs: [&str; 6] = [""; 6];
    let mut seg_count = 0usize;
    let mut i = inner_start;
    while i < inner_end {
        if let Some(id) = toks[i].ident(src) {
            if seg_count < segs.len() {
                segs[seg_count] = id;
                seg_count += 1;
            }
            i += 1;
            if i + 1 < inner_end && toks[i].kind == TokKind::Colon && toks[i + 1].kind == TokKind::Colon {
                i += 2;
                continue;
            }
            break;
        }
        break;
    }
    if seg_count == 0 {
        return;
    }
    // `#[cfg(test)]` has path `["cfg"]`, NOT `test`!
    let last = segs[seg_count - 1];
    if last == "test" {
        meta.is_test = true;
        if seg_count >= 2 && matches!(segs[seg_count - 2], "bstd" | "blaze_std") {
            meta.is_bstd_test = true;
        }
    }
}

fn classify_test_body(
    body_toks: &[Tok],
    src: &str,
    is_bstd_test: bool,
) -> (TestKind, &'static str) {
    // Pass 1: Detect host-IO non-determinism indicators (checked first so real host IO is never
    // masked by a test attribute).
    let mut i = 0usize;
    while i < body_toks.len() {
        let Some(first) = body_toks[i].ident(src) else {
            i += 1;
            continue;
        };
        let (path_segs, seg_count, next_i) = read_ident_path(body_toks, i, src);
        i = next_i;

        if let Some(reason) = detect_nondet_path(&path_segs[..seg_count], first) {
            return (TestKind::NonDet, reason);
        }
    }

    // Pass 2: Deterministic simulation / model-checking indicators.
    if is_bstd_test {
        return (TestKind::DetSim, "#[bstd::test]");
    }
    let mut j = 0usize;
    while j < body_toks.len() {
        let Some(first) = body_toks[j].ident(src) else {
            j += 1;
            continue;
        };
        let (path_segs, seg_count, next_j) = read_ident_path(body_toks, j, src);
        j = next_j;

        if let Some(reason) = detect_detsim_path(&path_segs[..seg_count], first) {
            return (TestKind::DetSim, reason);
        }
    }

    (TestKind::Pure, "")
}

fn read_ident_path<'src>(toks: &[Tok], start: usize, src: &'src str) -> ([&'src str; 6], usize, usize) {
    let mut segs = [""; 6];
    let mut count = 0usize;
    let mut i = start;
    while i < toks.len() {
        if let Some(id) = toks[i].ident(src) {
            if count < segs.len() {
                segs[count] = id;
                count += 1;
            }
            i += 1;
            if i + 1 < toks.len()
                && toks[i].kind == TokKind::Colon
                && toks[i + 1].kind == TokKind::Colon
            {
                i += 2;
                continue;
            }
            break;
        }
        break;
    }
    (segs, count, i.max(start + 1))
}

fn detect_nondet_path(segs: &[&str], first: &str) -> Option<&'static str> {
    if segs.len() >= 2 && segs[0] == "std" {
        match segs[1] {
            "fs" => return Some("std::fs"),
            "net" => return Some("std::net"),
            "env" => {
                if segs.get(2) == Some(&"temp_dir") {
                    return Some("std::env::temp_dir");
                }
                return Some("std::env");
            }
            "process" => {
                if segs.get(2) == Some(&"Command") {
                    return Some("std::process::Command");
                }
                return Some("std::process");
            }
            "time" => {
                if segs.get(2) == Some(&"SystemTime") {
                    return Some("std::time::SystemTime");
                }
                if segs.get(2) == Some(&"Instant") {
                    return Some("std::time::Instant");
                }
            }
            "thread" => {
                if segs.get(2) == Some(&"spawn") {
                    return Some("std::thread::spawn");
                }
                if segs.get(2) == Some(&"sleep") {
                    return Some("std::thread::sleep");
                }
            }
            _ => {}
        }
    }

    // Unqualified `fs::*` calls (not `bstd::fs`) that indicate host filesystem IO.
    if segs.len() >= 2
        && segs[0] == "fs"
        && matches!(
            segs[1],
            "read"
                | "read_to_string"
                | "write"
                | "create_dir"
                | "create_dir_all"
                | "remove_file"
                | "remove_dir"
                | "remove_dir_all"
                | "File"
                | "OpenOptions"
        )
    {
        return Some("std::fs");
    }

    for &seg in segs {
        match seg {
            "TempDir" | "tempdir" | "NamedTempFile" => return Some("TempDir"),
            "SystemTime" => return Some("std::time::SystemTime"),
            "TcpListener" | "TcpStream" | "UdpSocket" => return Some("std::net"),
            "OsRng" => return Some("OsRng"),
            _ => {}
        }
    }

    if first == "Command" && segs.get(1) == Some(&"new") {
        return Some("std::process::Command");
    }
    if first == "Instant" && segs.get(1) == Some(&"now") {
        return Some("std::time::Instant");
    }
    if first == "rand" && matches!(segs.get(1), Some(&"thread_rng" | &"rng")) {
        return Some("rand::thread_rng");
    }
    None
}

fn detect_detsim_path(segs: &[&str], first: &str) -> Option<&'static str> {
    for &seg in segs {
        match seg {
            "blaze_sim" => return Some("blaze_sim"),
            "blaze_check" => return Some("blaze_check"),
            "SimWorld" => return Some("SimWorld"),
            "SimDisk" => return Some("SimDisk"),
            "SimNet" => return Some("SimNet"),
            "SimClock" => return Some("SimClock"),
            "SimFs" => return Some("SimFs"),
            "Sim" => return Some("Sim"),
            _ => {}
        }
    }
    if first == "Io" && segs.get(1) == Some(&"simulated") {
        return Some("Io::simulated");
    }
    None
}

// ---------------------------------------------------------------------------
// Scoped caller scanner
// ---------------------------------------------------------------------------

fn collect_callers_in_file<A: Allocator + Copy>(
    lexed: &LexedFile<'_, A>,
    ident: &str,
    fn_spans: &[FnSpan<'_>],
    out: &mut Vec<CallerHit<A>, A>,
    alloc: A,
) {
    let toks = lexed.toks.as_slice();
    let src = lexed.file.text;
    let mut last_hit_line: Option<u32> = None;
    let mut i = 0usize;

    while i < toks.len() {
        // Skip `use ...;` import statements so imports aren't counted as call sites.
        if toks[i].is_kw(src, "use")
            && (i == 0
                || !matches!(
                    toks[i - 1].kind,
                    TokKind::Dot | TokKind::Colon
                ))
        {
            i = skip_to_semi(toks, i, toks.len());
            continue;
        }

        if toks[i].ident(src) == Some(ident) && is_caller_site(toks, i, src, fn_spans) {
            let line = lexed.line_of(toks[i].start);
            if last_hit_line != Some(line) {
                last_hit_line = Some(line);
                let enclosing = format_enclosing_fn(fn_spans, i, alloc);
                let snippet = lexed.line_text(line).trim();
                out.push(CallerHit {
                    krate: String::from_str_in(lexed.file.krate, alloc),
                    path: String::from_str_in(lexed.file.path, alloc),
                    line,
                    enclosing,
                    snippet: String::from_str_in(snippet, alloc),
                });
            }
        }
        i += 1;
    }
}

fn is_caller_site(toks: &[Tok], i: usize, src: &str, fn_spans: &[FnSpan<'_>]) -> bool {
    // Exclude exact `fn <ident>` definition names recorded during structural scan.
    if fn_spans.iter().any(|s| s.name_tok == i) {
        return false;
    }
    // Exclude definitions: `fn`, `struct`, `enum`, `trait`, `mod`, `const`, `static`, `type`, `let [mut]`.
    if i > 0 {
        let prev = toks[i - 1];
        if matches!(
            prev.ident(src),
            Some("fn" | "struct" | "enum" | "trait" | "mod" | "const" | "static" | "type" | "let")
        ) {
            return false;
        }
        if prev.is_kw(src, "mut") && i >= 2 && toks[i - 2].is_kw(src, "let") {
            return false;
        }
    }
    // Exclude typed parameter / struct field declarations (`ident: Type`, not `ident::path`).
    let next_is_single_colon = toks.get(i + 1).is_some_and(|t| t.kind == TokKind::Colon)
        && toks.get(i + 2).is_none_or(|t| t.kind != TokKind::Colon);
    if next_is_single_colon {
        return false;
    }

    // Match direct calls `ident(...)`, turbofish/paths `ident::...`, path targets `...::ident`,
    // method/field accesses `.ident`, or macro calls `ident!(...)`.
    let followed_by_call = toks.get(i + 1).is_some_and(|t| {
        matches!(t.kind, TokKind::OpenParen | TokKind::Bang)
    });
    let followed_by_path = toks.get(i + 1).is_some_and(|t| t.kind == TokKind::Colon)
        && toks.get(i + 2).is_some_and(|t| t.kind == TokKind::Colon);
    let preceded_by_path = i >= 2
        && toks[i - 1].kind == TokKind::Colon
        && toks[i - 2].kind == TokKind::Colon;
    let preceded_by_dot = i >= 1 && toks[i - 1].kind == TokKind::Dot;
    let passed_as_value = i >= 1
        && matches!(toks[i - 1].kind, TokKind::OpenParen | TokKind::Comma | TokKind::Eq)
        && toks.get(i + 1).is_some_and(|t| {
            matches!(t.kind, TokKind::CloseParen | TokKind::Comma | TokKind::Semi)
        });

    followed_by_call || followed_by_path || preceded_by_path || preceded_by_dot || passed_as_value
}

fn format_enclosing_fn<A: Allocator + Copy>(
    fn_spans: &[FnSpan<'_>],
    tok_idx: usize,
    alloc: A,
) -> String<A> {
    let mut best: Option<&FnSpan<'_>> = None;
    for span in fn_spans {
        if tok_idx >= span.body_start_tok && tok_idx <= span.body_end_tok {
            let span_len = span.body_end_tok - span.body_start_tok;
            if best.is_none_or(|b| span_len < b.body_end_tok - b.body_start_tok) {
                best = Some(span);
            }
        }
    }
    let Some(span) = best else {
        return String::from_str_in("<top-level>", alloc);
    };
    if span.owner.is_empty() {
        return String::from_str_in(span.name, alloc);
    }
    let mut out = String::with_capacity_in(span.owner.len() + 2 + span.name.len(), alloc);
    out.push_str(span.owner);
    out.push_str("::");
    out.push_str(span.name);
    out
}

// ---------------------------------------------------------------------------
// Name / target matching helpers
// ---------------------------------------------------------------------------

fn name_matches(pattern: &str, candidate: &str) -> bool {
    if candidate.is_empty() {
        return false;
    }
    if pattern.contains('*') || pattern.contains('?') {
        glob_match(pattern, candidate)
    } else {
        pattern == candidate
    }
}

pub(crate) fn path_matches_filter(filter: &str, path: &str) -> bool {
    if filter.contains('*') || filter.contains('?') {
        return glob_match(filter, path);
    }
    if path == filter {
        return true;
    }
    if path.ends_with(filter) {
        let prefix_len = path.len() - filter.len();
        if prefix_len == 0 || path.as_bytes()[prefix_len - 1] == b'/' {
            return true;
        }
    }
    // Match stem for bare module name (e.g. `fs` matches `crates/blaze-std/src/fs.rs` or `.../fs/mod.rs`).
    let file_name = path.rsplit('/').next().unwrap_or(path);
    if file_name == filter {
        return true;
    }
    if let Some(stem) = file_name.strip_suffix(".rs") {
        if stem == filter {
            return true;
        }
        if stem == "mod" {
            let parent = path.rsplit('/').nth(1).unwrap_or("");
            if parent == filter {
                return true;
            }
        }
    }
    false
}

fn sig_matches(target: &str, ctx: &BlockCtx<'_>, path: &str) -> bool {
    if name_matches(target, ctx.owner_type)
        || name_matches(target, ctx.impl_trait)
        || name_matches(target, ctx.mod_name)
    {
        return true;
    }
    path_matches_filter(target, path)
}

fn field_owner_matches(target: &str, path: &str, owner: &str) -> bool {
    if let Some((lhs, rhs)) = target.split_once("::") {
        path_matches_filter(lhs, path) && name_matches(rhs, owner)
    } else {
        name_matches(target, owner)
    }
}

fn item_matches(target: &str, path: &str, ctx: &BlockCtx<'_>, name: &str) -> bool {
    if let Some((lhs, rhs)) = target.split_once("::") {
        if lhs.ends_with(".rs") || lhs.contains('/') {
            if !path_matches_filter(lhs, path) {
                return false;
            }
            if let Some((owner_pat, item_pat)) = rhs.split_once("::") {
                return (name_matches(owner_pat, ctx.owner_type)
                    || name_matches(owner_pat, ctx.mod_name))
                    && name_matches(item_pat, name);
            }
            return name_matches(rhs, name);
        }
        return (name_matches(lhs, ctx.owner_type)
            || name_matches(lhs, ctx.impl_trait)
            || name_matches(lhs, ctx.mod_name))
            && name_matches(rhs, name);
    }
    name_matches(target, name)
}

// ---------------------------------------------------------------------------
// Token navigation & text normalization helpers
// ---------------------------------------------------------------------------

fn find_matching(toks: &[Tok], open_idx: usize, end: usize) -> Option<usize> {
    let open = toks.get(open_idx)?.kind;
    let close = match open {
        TokKind::OpenBrace => TokKind::CloseBrace,
        TokKind::OpenParen => TokKind::CloseParen,
        TokKind::OpenBracket => TokKind::CloseBracket,
        _ => return None,
    };
    let mut depth = 0usize;
    let mut i = open_idx;
    while i < end {
        let k = toks[i].kind;
        if k == open {
            depth += 1;
        } else if k == close {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

fn skip_angle_generics(toks: &[Tok], open_lt: usize, end: usize) -> usize {
    let mut depth = 0usize;
    let mut brace = 0usize;
    let mut i = open_lt;
    while i < end {
        match toks[i].kind {
            TokKind::OpenBrace => brace += 1,
            TokKind::CloseBrace => brace = brace.saturating_sub(1),
            TokKind::Lt if brace == 0 => depth += 1,
            TokKind::Gt if brace == 0 => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return i + 1;
                }
            }
            TokKind::Semi if brace == 0 => return i,
            _ => {}
        }
        i += 1;
    }
    end
}

fn skip_to_semi(toks: &[Tok], start: usize, end: usize) -> usize {
    let mut i = start;
    while i < end {
        match toks[i].kind {
            TokKind::Semi => return i + 1,
            TokKind::OpenBrace | TokKind::OpenParen | TokKind::OpenBracket => {
                i = find_matching(toks, i, end).map_or(end, |c| c + 1);
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    end
}

fn skip_to_semi_or_brace_end(toks: &[Tok], start: usize, end: usize) -> usize {
    let mut i = start;
    while i < end {
        match toks[i].kind {
            TokKind::Semi => return i + 1,
            TokKind::OpenBrace => {
                return find_matching(toks, i, end).map_or(end, |c| c + 1);
            }
            TokKind::OpenParen | TokKind::OpenBracket => {
                i = find_matching(toks, i, end).map_or(end, |c| c + 1);
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    end
}

fn skip_macro_item(toks: &[Tok], start: usize, end: usize) -> usize {
    let mut i = start + 2; // skip `macro_rules` `!`
    if i < end && toks[i].kind == TokKind::Ident {
        i += 1;
    }
    if i < end && matches!(toks[i].kind, TokKind::OpenBrace | TokKind::OpenParen | TokKind::OpenBracket) {
        let close = find_matching(toks, i, end).map_or(end, |c| c + 1);
        if close < end && toks[close].kind == TokKind::Semi {
            return close + 1;
        }
        return close;
    }
    skip_to_semi_or_brace_end(toks, i, end)
}

fn skip_to_comma(toks: &[Tok], start: usize, end: usize) -> usize {
    let mut i = start;
    let mut angle = 0usize;
    while i < end {
        match toks[i].kind {
            TokKind::Comma if angle == 0 => return i + 1,
            TokKind::Lt => angle += 1,
            TokKind::Gt => angle = angle.saturating_sub(1),
            TokKind::OpenParen | TokKind::OpenBracket | TokKind::OpenBrace => {
                i = find_matching(toks, i, end).map_or(end, |c| c + 1);
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    end
}

fn extract_primary_type_ident<'src>(toks: &[Tok], src: &'src str) -> &'src str {
    let mut angle = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut best = "";
    for &t in toks {
        match t.kind {
            TokKind::Lt => angle += 1,
            TokKind::Gt => angle = angle.saturating_sub(1),
            TokKind::OpenParen => paren += 1,
            TokKind::CloseParen => paren = paren.saturating_sub(1),
            TokKind::OpenBracket => bracket += 1,
            TokKind::CloseBracket => bracket = bracket.saturating_sub(1),
            TokKind::Ident | TokKind::RawIdent if angle == 0 && paren == 0 && bracket == 0 => {
                if let Some(id) = t.ident(src)
                    && !matches!(id, "dyn" | "impl" | "mut" | "const" | "ref" | "for")
                {
                    best = id;
                }
            }
            _ => {}
        }
    }
    best
}

fn extract_doc_line(raw_doc: &str) -> Option<&str> {
    if let Some(rest) = raw_doc.strip_prefix("///") {
        let trimmed = rest.trim();
        return (!trimmed.is_empty()).then_some(trimmed);
    }
    if let Some(inner) = raw_doc.strip_prefix("/**") {
        let body = inner.strip_suffix("*/").unwrap_or(inner);
        for line in body.lines() {
            let trimmed = line.trim().trim_start_matches('*').trim();
            if !trimmed.is_empty() {
                return Some(trimmed);
            }
        }
    }
    None
}

fn push_usize_dec<A: Allocator>(out: &mut String<A>, mut n: usize) {
    if n == 0 {
        out.push('0');
        return;
    }
    let mut digits = [0u8; 20];
    let mut len = 0usize;
    while n > 0 {
        digits[len] = b'0' + (n % 10) as u8;
        n /= 10;
        len += 1;
    }
    while len > 0 {
        len -= 1;
        out.push(digits[len] as char);
    }
}

fn normalize_ws<A: Allocator>(raw: &str, alloc: A) -> String<A> {
    let mut out = String::with_capacity_in(raw.len(), alloc);
    let mut prev_ws = false;
    for ch in raw.trim().chars() {
        if ch.is_whitespace() {
            if !prev_ws {
                out.push(' ');
                prev_ws = true;
            }
        } else {
            out.push(ch);
            prev_ws = false;
        }
    }
    out
}
