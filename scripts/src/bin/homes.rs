//! homes: one concept, one home (AGENTS.md whole-ports, rule 24, and one-concept-one-home, rule
//! 30), held by three lists the gate checks. `DOC` below is what its usage error prints; it says
//! what each list is and what each check refuses.
//!
//!     blaze run -q -p scripts --bin homes -- '{"command": "orphans-check"}'
//!     blaze run -q -p scripts --bin homes -- '{"command": "orphans-write"}'
//!     blaze run -q -p scripts --bin homes -- '{"command": "switches-check", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin homes -- '{"command": "homes-check"}'
//!     blaze run -q -p scripts --bin homes -- selftest
//!
//! Why (2026-11-27): an audit found about twenty library crates nothing depends on, several
//! "new crate replaces old crate" switches never finished (both sides still live), and small
//! utilities written a dozen times because nobody knew their home. The rules forbade each; no
//! check held them. Now a crate nothing uses is listed with why it may stay, a replacement is a
//! row until its old side is deleted, and each concept names its one home.

/// What the usage error prints.
const DOC: &str = r#"homes: one concept, one home (AGENTS.md rules 24 whole-ports and 30 one-concept-one-home).

    blaze run -q -p scripts --bin homes -- '{"command": "all", "base": "<rev>"}'
    blaze run -q -p scripts --bin homes -- '{"command": "orphans-check"}'
    blaze run -q -p scripts --bin homes -- '{"command": "orphans-write"}'
    blaze run -q -p scripts --bin homes -- '{"command": "switches-check", "base": "<rev>"}'
    blaze run -q -p scripts --bin homes -- '{"command": "homes-check"}'
    blaze run -q -p scripts --bin homes -- '{"command": "maker-sites-check"}'
    blaze run -q -p scripts --bin homes -- selftest

    command   all             runs orphans-check, switches-check (with optional `base`), and
                              homes-check in one pass
                              with a reason, and every line there is an orphan of the tree:
                              an orphan not listed, a line with no reason, a line whose crate
                              is gone, is a binary, or has a dependent now, are each refused
              orphans-write   write tools/ratchets/orphans.txt from the tree: each orphan's
                              reason kept from the list, a new one given "(no reason written)",
                              which orphans-check refuses until a person writes why it may stay
              switches-check  tools/switches.txt: each row's old and new path exist; with
                              `base`, a row goes only with its old path, a new row replaces code
                              the base has, and the rows whose new path the base already had are
                              no more than the base's rows
              homes-check     tools/homes.txt: one row a concept, sorted, its crate's directory
                              holding a Cargo.toml; the list must exist; also refuses legacy v2
                              path literals and scattered raw `.blaze/...` path literals in Rust
                              code under crates/ and scripts/ outside crates/blaze-paths/src/lib.rs
              maker-sites-check
                              verifies the 1-site `Maker::of_start` / `Maker::of_roots` invariant
                              in `crates/blaze-cli/src/` (only `crates/blaze-cli/src/code_pool/worker.rs`
                              may construct a `Maker`, and at most once)
    root      the checkout (".")
    base      the commit the change is against, or null (switches-check only)

An orphan is a workspace member under crates/ that is a library (no `[[bin]]`, no src/main.rs,
no src/bin/) and that no other package the workspace reaches names in its `[dependencies]` or
`[build-dependencies]`, plain or under `[target.<cfg>]`. Dev-dependencies do not count: a crate
only tests name is still unused. A dependency is matched by the directory it resolves to: its
`path` from its manifest's directory, or for `workspace = true` the root's
`[workspace.dependencies]` entry's `path`, so a `package = ".."` rename is the crate it names.
The packages reached are the root's `members` less `exclude` (scripts/ and tools/astlog/* among
them), and every package their normal and build dependencies reach by path (a vendored fork the
build reaches counts as a dependent).

The lists' rows are TAB-separated, one a line, `#` lines and blank lines skipped, sorted by
their key, every field non-empty:
    tools/ratchets/orphans.txt  <crate dir>  <why it may stay>             key: the crate dir
    tools/switches.txt          <old path>  <new path>  <decision>  <what deletes the old>
                                                                         key: old and new path
    tools/homes.txt             <concept>  <crate dir>  <path::item or module>   key: concept
"#;

#[path = "thirdparty/atomic.rs"]
mod atomic;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    path::{Path, PathBuf},
};

use blaze_script::{
    TempDir, fail, git,
    input::{self, Fields, Input, InputError},
    ratchet::Members,
    toml, universal_newlines,
};

const SCRIPT: &str = "homes";
/// The root manifest, and the three lists, from the root.
const ROOT: &str = "Cargo.toml";
const ORPHANS: &str = "tools/ratchets/orphans.txt";
const SWITCHES: &str = "tools/switches.txt";
const HOMES: &str = "tools/homes.txt";
/// The reason `orphans-write` gives a new orphan: refused until a person writes one.
const NO_REASON: &str = "(no reason written)";
/// The tables whose entries make a dependent, with the underscore form cargo still reads.
const DEP_TABLES: [&str; 3] = ["dependencies", "build-dependencies", "build_dependencies"];
/// The directory whose library members can be orphans.
const CRATES: &str = "crates/";
const RULE: &str = "AGENTS.md rules 24 (whole-ports) and 30 (one-concept-one-home)";

/// tools/ratchets/orphans.txt's first lines.
const ORPHANS_HEADER: &str = "# The workspace's library crates under crates/ that no other package names in its normal or\n\
                              # build dependencies (dev-dependencies do not count), each with why it may stay (AGENTS.md\n\
                              # rules 24 and 30). Only a person or a deliberate change adds a line, and every line needs a\n\
                              # reason: `orphans-write` gives a new orphan \"(no reason written)\", which the check refuses. A\n\
                              # listed crate that is no longer an orphan, or no longer exists, is refused, so the list only\n\
                              # shrinks unless a reason is written. Checked by scripts/src/bin/homes.rs\n\
                              # (`{\"command\": \"orphans-check\"}`) in the gate. `UNKNOWN:` marks a reason the owner must decide.\n\
                              # crate dir\twhy it may stay\n";

struct Args {
    command: String,
    root: String,
    base: Option<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of(
                "command",
                &["all", "orphans-check", "orphans-write", "switches-check", "homes-check", "maker-sites-check"],
                None,
            )?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Reading: the manifests, a list, the base.

/// A file or the base could not be read as it must be: what and where.
#[derive(Debug, Clone, PartialEq, Eq)]
enum ReadError {
    /// A manifest is not TOML: the file, line and column, and what is wrong there.
    Toml { file: String, line: usize, col: usize, what: toml::What },
    /// A file could not be read: which, and the system's reason.
    Unreadable { path: String, why: String },
    /// A file that must be there is not: which, and what it is.
    Missing { path: String, what: &'static str },
    /// A key whose value is not of the shape it must be.
    Shape { file: String, line: usize, key: String, want: &'static str },
    /// `workspace = true` with no entry of its key in the root's `[workspace.dependencies]`.
    NoWorkspaceDep { file: String, line: usize, key: String },
    /// A `path` that leaves the repository.
    Outside { file: String, line: usize, path: String },
    /// A git command about the base failed: what it was to do, and git's message.
    Base { base: String, what: &'static str, why: String },
    /// The base's list does not read: its first problem.
    BaseList { base: String, problem: ListProblem },
}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReadError::Toml { file, line, col, what } => write!(f, "{file}:{line}:{col}: {what}"),
            ReadError::Unreadable { path, why } => write!(f, "{path} could not be read: {why}"),
            ReadError::Missing { path, what } => write!(f, "{path}, {what}, is not there"),
            ReadError::Shape { file, line, key, want } => write!(f, "{file}:{line}: `{key}` is not {want}"),
            ReadError::NoWorkspaceDep { file, line, key } => {
                write!(f, "{file}:{line}: `{key}` says `workspace = true`, and {ROOT}'s `[workspace.dependencies]` has no `{key}`")
            }
            ReadError::Outside { file, line, path } => write!(f, "{file}:{line}: the path {path:?} leaves the repository"),
            ReadError::Base { base, what, why } => write!(f, "git could not {what} at the base {base}: {why}"),
            ReadError::BaseList { base, problem } => write!(f, "at the base {base}: {problem}"),
        }
    }
}

impl core::error::Error for ReadError {}

/// The text of the file `path` (from the root), or `None` when there is none.
fn read_file(root: &Path, path: &str) -> Result<Option<String>, ReadError> {
    match std::fs::read(root.join(path)) {
        Ok(bytes) => String::from_utf8(bytes)
            .map(|text| Some(universal_newlines(text)))
            .map_err(|_| ReadError::Unreadable { path: path.to_owned(), why: "it is not UTF-8".to_owned() }),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(ReadError::Unreadable { path: path.to_owned(), why: e.to_string() }),
    }
}

/// The TOML text `text` of the file `file` (named in errors), parsed and passed to `f`.
fn with_toml<'t, R>(
    file: &str,
    text: &'t str,
    f: impl for<'id> FnOnce(&toml::Doc<'t, 'id>) -> Result<R, ReadError>,
) -> Result<R, ReadError> {
    toml::with_read(text, f).map_err(|e| {
        let (line, col) = e.line_col(text);
        ReadError::Toml { file: file.to_owned(), line, col, what: e.what }
    })?
}

/// `rel` from the directory `dir` (both from the root; `""` is the root), lexically; `None` when
/// it is absolute or leaves the root.
fn join(dir: &str, rel: &str) -> Option<String> {
    if rel.starts_with('/') {
        return None;
    }
    let mut parts: Vec<&str> = dir.split('/').filter(|it| !it.is_empty()).collect();
    for part in rel.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            _ => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

// ---------------------------------------------------------------------------------------------
// The workspace's packages and who names whom.

/// A package with a manifest that the workspace reaches.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Package {
    /// A member of the root's `[workspace]`, not only reached by a path.
    member: bool,
    /// It builds a binary: a `[[bin]]`, src/main.rs, or src/bin/.
    binary: bool,
    /// Its `[package] description`, when it is a string.
    description: Option<String>,
    /// The directories its normal and build dependencies name by path, less its own.
    uses: BTreeSet<String>,
}

/// Every package the workspace reaches, by directory from the root.
struct Graph {
    packages: BTreeMap<String, Package>,
}

/// Why a crate is not an orphan.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Used {
    /// It builds a binary.
    Binary,
    /// It is no member of the workspace, or not under crates/.
    NotMember,
    /// These packages name it in their normal or build dependencies.
    By(Vec<String>),
}

impl Graph {
    /// The packages that name `dir` in their normal or build dependencies.
    fn dependents(&self, dir: &str) -> Vec<String> {
        self.packages.iter().filter(|(it, package)| it.as_str() != dir && package.uses.contains(dir)).map(|(it, _)| it.clone()).collect()
    }

    /// Why the member `dir` is no orphan, or `None` when it is one.
    fn used(&self, dir: &str) -> Option<Used> {
        let Some(package) = self.packages.get(dir).filter(|it| it.member && dir.starts_with(CRATES)) else { return Some(Used::NotMember) };
        if package.binary {
            return Some(Used::Binary);
        }
        let by = self.dependents(dir);
        if by.is_empty() { None } else { Some(Used::By(by)) }
    }

    /// The orphans, by directory, each with its description.
    fn orphans(&self) -> BTreeMap<String, Option<String>> {
        self.packages.iter().filter(|(dir, _)| self.used(dir).is_none()).map(|(dir, package)| (dir.clone(), package.description.clone())).collect()
    }
}

/// One workspace root's members, as directories normalized from the repo root.
fn member_dirs_of(root: &Path, ws_dir: &str, ws_text: &str) -> Result<BTreeSet<String>, ReadError> {
    let members = Members::of_in(ws_dir, ws_text);
    members.expand_dirs(root).map_err(|e| ReadError::Unreadable {
        path: if ws_dir.is_empty() { "Cargo.toml".to_owned() } else { format!("{ws_dir}/Cargo.toml") },
        why: e.to_string(),
    })
}

/// The directory the dependency `value` (of the manifest `file` in `dir`) names by `path`, or
/// `None` for a registry or git package. Not for `workspace = true`: [`dep_dir`] resolves that.
fn path_dir(dir: &str, file: &str, value: toml::Node<'_, '_, '_>) -> Result<Option<String>, ReadError> {
    let line = value.line_col().0;
    let Some(path) = value.get("path") else { return Ok(None) };
    let Some(path) = path.as_str() else {
        return Err(ReadError::Shape { file: file.to_owned(), line, key: format!("{}.path", value.key()), want: "a string" });
    };
    join(dir, path).map(Some).ok_or_else(|| ReadError::Outside { file: file.to_owned(), line, path: path.to_owned() })
}

/// The directory the dependency `value` resolves to: its own `path`, or for `workspace = true`
/// its workspace root's entry's; `None` for a registry or git package.
fn dep_dir(dir: &str, file: &str, value: toml::Node<'_, '_, '_>, ws_dir: &str, ws_file: &str, ws_deps: Option<toml::Node<'_, '_, '_>>) -> Result<Option<String>, ReadError> {
    if !value.is_table() {
        // A version string: a registry package.
        return Ok(None);
    }
    if value.get("workspace").and_then(|it| it.as_bool()) != Some(true) {
        return path_dir(dir, file, value);
    }
    let Some(entry) = ws_deps.and_then(|it| it.get(value.key())) else {
        return Err(ReadError::NoWorkspaceDep { file: file.to_owned(), line: value.line_col().0, key: value.key().to_owned() });
    };
    if !entry.is_table() {
        return Ok(None);
    }
    path_dir(ws_dir, ws_file, entry)
}

/// The package of the directory `dir`.
fn package_of(root: &Path, dir: &str, member: bool, ws_dir: &str, ws_file: &str, ws_deps: Option<toml::Node<'_, '_, '_>>) -> Result<Package, ReadError> {
    let file = format!("{dir}/Cargo.toml");
    let Some(text) = read_file(root, &file)? else { return Err(ReadError::Missing { path: file, what: "the manifest of a package the workspace reaches" }) };
    with_toml(&file, &text, |doc| {
        let table = doc.root();
        let description = table.get("package").and_then(|it| it.get("description")).and_then(|it| it.as_str()).map(str::to_owned);
        let on_disk = root.join(dir);
        let binary = table.get("bin").is_some() || on_disk.join("src/main.rs").is_file() || on_disk.join("src/bin").is_dir();
        let mut tables = Vec::new();
        for name in DEP_TABLES {
            tables.extend(table.get(name));
        }
        if let Some(targets) = table.get("target") {
            for target in targets.children() {
                for name in DEP_TABLES {
                    tables.extend(target.get(name));
                }
            }
        }
        let mut uses = BTreeSet::new();
        for deps in tables {
            if !deps.is_table() {
                return Err(ReadError::Shape { file: file.clone(), line: deps.line_col().0, key: deps.key().to_owned(), want: "a table" });
            }
            for value in deps.children() {
                if let Some(used) = dep_dir(dir, &file, value, ws_dir, ws_file, ws_deps)? {
                    if used != dir {
                        uses.insert(used);
                    }
                }
            }
        }
        Ok(Package { member, binary, description, uses })
    })
}

fn graph_from(
    root: &Path,
    w1_members: &BTreeSet<String>,
    w2_members: &BTreeSet<String>,
    root_deps: Option<toml::Node<'_, '_, '_>>,
    apps_deps: Option<toml::Node<'_, '_, '_>>,
) -> Result<Graph, ReadError> {
    let mut all_members = w1_members.clone();
    all_members.extend(w2_members.iter().cloned());
    let mut todo: Vec<(String, bool)> = Vec::new();
    for dir in w1_members.iter().rev() {
        todo.push((dir.clone(), false));
    }
    for dir in w2_members.iter().rev() {
        todo.push((dir.clone(), true));
    }
    let mut packages: BTreeMap<String, Package> = BTreeMap::new();
    // Bounded: a directory is read once, and each read adds only the directories it names.
    while let Some((dir, in_w2)) = todo.pop() {
        if packages.contains_key(&dir) {
            continue;
        }
        let is_w2 = in_w2 || w2_members.contains(&dir);
        let package = if is_w2 {
            package_of(root, &dir, all_members.contains(&dir), "apps", "apps/Cargo.toml", apps_deps)?
        } else {
            package_of(root, &dir, all_members.contains(&dir), "", ROOT, root_deps)?
        };
        for used in &package.uses {
            if !packages.contains_key(used) {
                todo.push((used.clone(), w2_members.contains(used)));
            }
        }
        packages.insert(dir, package);
    }
    Ok(Graph { packages })
}

/// Every package the workspaces at `root` reach (W1 `Cargo.toml` + W2 `apps/Cargo.toml` when
/// present): all members, and what their normal and build dependencies reach by path.
fn graph(root: &Path) -> Result<Graph, ReadError> {
    let Some(text) = read_file(root, ROOT)? else { return Err(ReadError::Missing { path: ROOT.to_owned(), what: "the root manifest" }) };
    with_toml(ROOT, &text, |doc| {
        let root_deps = doc.root().get("workspace").and_then(|it| it.get("dependencies"));
        let w1_members = member_dirs_of(root, "", &text)?;

        let apps_text = read_file(root, "apps/Cargo.toml")?;
        let w2_members = match apps_text.as_deref() {
            Some(t) => member_dirs_of(root, "apps", t)?,
            None => BTreeSet::new(),
        };
        match apps_text.as_deref() {
            Some(t) => with_toml("apps/Cargo.toml", t, |apps_doc| {
                let apps_deps = apps_doc.root().get("workspace").and_then(|it| it.get("dependencies"));
                graph_from(root, &w1_members, &w2_members, root_deps, apps_deps)
            }),
            None => graph_from(root, &w1_members, &w2_members, root_deps, None),
        }
    })
}

// ---------------------------------------------------------------------------------------------
// A list: TAB-separated rows, sorted by a key, one row a key.

/// One row of a list: its line (from 1) and its fields.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Row {
    line: usize,
    fields: Vec<String>,
}

/// What a list is: its path, its fields' names, and how many lead fields are its key.
struct Shape {
    list: &'static str,
    fields: &'static [&'static str],
    key: usize,
}

const ORPHANS_SHAPE: Shape = Shape { list: ORPHANS, fields: &["crate dir", "why it may stay"], key: 1 };
const SWITCHES_SHAPE: Shape = Shape { list: SWITCHES, fields: &["old path", "new path", "decision", "what deletes the old"], key: 2 };
const HOMES_SHAPE: Shape = Shape { list: HOMES, fields: &["concept", "crate dir", "path::item or module"], key: 1 };

/// A list read wrong: which list, where, and what is wrong there.
#[derive(Debug, Clone, PartialEq, Eq)]
enum ListProblem {
    /// A line that is not a row of the list's fields.
    NotARow { list: &'static str, line: usize, text: String, want: String },
    /// A row whose key sorts before the one above it.
    Unsorted { list: &'static str, line: usize, key: String, after: String },
    /// A second row of one key.
    TwoRows { list: &'static str, line: usize, key: String, first: usize },
}

impl fmt::Display for ListProblem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ListProblem::NotARow { list, line, text, want } => write!(f, "{list}:{line}: {text:?} is not `{want}`, every field non-empty"),
            ListProblem::Unsorted { list, line, key, after } => write!(f, "{list}:{line}: `{key}` sorts before `{after}` above it: keep the rows sorted"),
            ListProblem::TwoRows { list, line, key, first } => write!(f, "{list}:{line}: `{key}` has a second row (the first at line {first}): one row a key"),
        }
    }
}

/// A path field: from the root, with no leading or trailing `/` and no `.` or `..` part.
fn is_path(it: &str) -> bool {
    !it.starts_with('/') && !it.ends_with('/') && it.split('/').all(|part| !matches!(part, "" | "." | ".."))
}

/// The rows of the list `shape` from its text, and what is wrong with them. `paths` are the
/// indexes of the fields that are paths.
fn read_rows(shape: &Shape, text: &str, paths: &[usize]) -> (Vec<Row>, Vec<ListProblem>) {
    let want = shape.fields.iter().map(|it| format!("<{it}>")).collect::<Vec<String>>().join("<TAB>");
    let mut out = Vec::new();
    let mut problems = Vec::new();
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut last: Option<String> = None;
    for (at, line) in text.split('\n').enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<String> = line.split('\t').map(str::to_owned).collect();
        let shaped = fields.len() == shape.fields.len()
            && fields.iter().all(|it| !it.trim().is_empty() && it.trim() == it)
            && paths.iter().all(|it| is_path(&fields[*it]));
        if !shaped {
            problems.push(ListProblem::NotARow { list: shape.list, line: at + 1, text: line.to_owned(), want: want.clone() });
            continue;
        }
        let key = fields[..shape.key].join("\t");
        if let Some(first) = seen.get(&key) {
            problems.push(ListProblem::TwoRows { list: shape.list, line: at + 1, key: key.replace('\t', " -> "), first: *first });
        } else if let Some(after) = last.as_ref().filter(|it| key < **it) {
            problems.push(ListProblem::Unsorted { list: shape.list, line: at + 1, key: key.replace('\t', " -> "), after: after.replace('\t', " -> ") });
        }
        seen.entry(key.clone()).or_insert(at + 1);
        last = Some(key);
        out.push(Row { line: at + 1, fields });
    }
    (out, problems)
}

// ---------------------------------------------------------------------------------------------
// orphans

/// What is wrong between the tree's orphans and the list.
#[derive(Debug, Clone, PartialEq, Eq)]
enum OrphanProblem {
    /// An orphan with no line: its description, for the reason to write.
    Unlisted { dir: String, description: Option<String> },
    /// A line whose reason is `orphans-write`'s placeholder.
    NoReason { line: usize, dir: String },
    /// A line whose crate has no Cargo.toml.
    Gone { line: usize, dir: String },
    /// A line whose crate is no orphan.
    NotOrphan { line: usize, dir: String, used: Used },
}

impl fmt::Display for OrphanProblem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OrphanProblem::Unlisted { dir, description } => {
                let said = description.as_deref().map_or_else(String::new, |it| format!(" (its description: {it:?})"));
                write!(
                    f,
                    "{dir} is a library no package depends on{said}, and {ORPHANS} has no line for it: delete it, make its user depend on it, or add `{dir}<TAB><why it may stay>` ({RULE})"
                )
            }
            OrphanProblem::NoReason { line, dir } => write!(f, "{ORPHANS}:{line}: {dir} has no reason written: say why it may stay, or delete the crate ({RULE})"),
            OrphanProblem::Gone { line, dir } => write!(f, "{ORPHANS}:{line}: {dir} has no Cargo.toml any more: remove its line"),
            OrphanProblem::NotOrphan { line, dir, used } => {
                let why = match used {
                    Used::Binary => "it builds a binary".to_owned(),
                    Used::NotMember => "it is no workspace member under crates/".to_owned(),
                    Used::By(by) => format!("{} depend on it", by.join(", ")),
                };
                write!(f, "{ORPHANS}:{line}: {dir} is no orphan ({why}): remove its line, the list only shrinks")
            }
        }
    }
}

/// The problems of the list's `rows` against the tree's `graph`; `exists` says whether a
/// directory holds a Cargo.toml.
fn orphan_problems(graph: &Graph, rows: &[Row], exists: &dyn Fn(&str) -> bool) -> Vec<OrphanProblem> {
    let mut out = Vec::new();
    let listed: BTreeSet<&str> = rows.iter().map(|it| it.fields[0].as_str()).collect();
    for (dir, description) in graph.orphans() {
        if !listed.contains(dir.as_str()) {
            out.push(OrphanProblem::Unlisted { dir, description });
        }
    }
    for row in rows {
        let dir = row.fields[0].clone();
        if !exists(&dir) {
            out.push(OrphanProblem::Gone { line: row.line, dir });
        } else if let Some(used) = graph.used(&dir) {
            out.push(OrphanProblem::NotOrphan { line: row.line, dir, used });
        } else if row.fields[1] == NO_REASON {
            out.push(OrphanProblem::NoReason { line: row.line, dir });
        }
    }
    out
}

/// The list as `orphans-write` writes it: each orphan, with its reason from `rows` or
/// [`NO_REASON`].
fn render_orphans(graph: &Graph, rows: &[Row]) -> String {
    let reasons: BTreeMap<&str, &str> = rows.iter().map(|it| (it.fields[0].as_str(), it.fields[1].as_str())).collect();
    let mut out = ORPHANS_HEADER.to_owned();
    for dir in graph.orphans().keys() {
        let why = reasons.get(dir.as_str()).copied().unwrap_or(NO_REASON);
        out.push_str(&format!("{dir}\t{why}\n"));
    }
    out
}

fn orphans(root: &Path, write: bool) {
    let graph = graph(root).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let text = match read_file(root, ORPHANS) {
        Ok(Some(text)) => text,
        Ok(None) if write => String::new(),
        Ok(None) => fail(SCRIPT, &format!("{ORPHANS} is not there: every orphan is listed there with why it may stay (command `orphans-write` makes it)")),
        Err(e) => fail(SCRIPT, &e.to_string()),
    };
    let (rows, list_problems) = read_rows(&ORPHANS_SHAPE, &text, &[0]);
    let count = graph.orphans().len();
    if write {
        if !list_problems.is_empty() {
            let said: Vec<String> = list_problems.iter().map(ToString::to_string).collect();
            fail(SCRIPT, &format!("{ORPHANS} does not read, so its reasons cannot be kept:\n  {}", said.join("\n  ")));
        }
        let text = render_orphans(&graph, &rows);
        if let Err(e) = atomic::write(&root.join(ORPHANS), text.as_bytes()) {
            fail(SCRIPT, &format!("{ORPHANS} is not written: {e}"));
        }
        println!("{SCRIPT}: wrote {ORPHANS}: {count} orphans of {} packages", graph.packages.len());
        return;
    }
    let exists = |dir: &str| root.join(dir).join("Cargo.toml").is_file();
    let mut said: Vec<String> = list_problems.iter().map(ToString::to_string).collect();
    said.extend(orphan_problems(&graph, &rows, &exists).iter().map(ToString::to_string));
    report("orphans", &said, &format!("{count} orphans of {} packages, each listed with why it may stay", graph.packages.len()));
}

/// Print `problems` and exit 1, or print `ok`.
fn report(what: &str, problems: &[String], ok: &str) {
    if problems.is_empty() {
        println!("{SCRIPT} {what}: ok: {ok}");
        return;
    }
    for it in problems {
        eprintln!("{SCRIPT} {what}: {it}");
    }
    eprintln!("{SCRIPT} {what}: {} problems", problems.len());
    std::process::exit(1);
}

// ---------------------------------------------------------------------------------------------
// switches

/// One unfinished replacement: the code being replaced and its replacement, paths from the root.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Switch {
    old: String,
    new: String,
}

impl fmt::Display for Switch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} -> {}", self.old, self.new)
    }
}

/// The base: its name, its list's switches (`None` when it had no list), and every path of its
/// tree, files and directories.
struct Base {
    name: String,
    switches: Option<BTreeSet<Switch>>,
    paths: BTreeSet<String>,
}

/// What is wrong with the ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
enum SwitchProblem {
    /// A row whose old path is gone: the switch is done, and its row goes with it.
    OldGone { line: usize, switch: Switch },
    /// A row whose new path does not exist.
    NewGone { line: usize, switch: Switch },
    /// A row of the base gone while its old path is still there.
    Dropped { switch: Switch, base: String },
    /// A new row whose old path the base does not have: a switch replaces code that exists.
    NothingToReplace { line: usize, switch: Switch, base: String },
    /// More rows whose new path the base already had than the base's rows: a switch opened late.
    Rise { now: usize, then: usize, base: String, added: Vec<Switch> },
}

impl fmt::Display for SwitchProblem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SwitchProblem::OldGone { line, switch } => {
                write!(f, "{SWITCHES}:{line}: {switch}: the old path is gone, so the switch is done: remove its row in this change")
            }
            SwitchProblem::NewGone { line, switch } => write!(f, "{SWITCHES}:{line}: {switch}: the new path does not exist"),
            SwitchProblem::Dropped { switch, base } => write!(
                f,
                "{SWITCHES}: the row {switch} of the base {base} is gone and its old path is still there: a row is removed by the change that deletes the old path ({RULE})"
            ),
            SwitchProblem::NothingToReplace { line, switch, base } => write!(
                f,
                "{SWITCHES}:{line}: {switch}: the old path is not in the base {base}: a switch replaces code that already exists"
            ),
            SwitchProblem::Rise { now, then, base, added } => {
                let added: Vec<String> = added.iter().map(ToString::to_string).collect();
                write!(
                    f,
                    "{SWITCHES}: {now} rows name a new path the base {base} already had, over its {then} rows (new: {}): a switch is opened by the change that adds its new code, and the ledger of older ones only shrinks: finish one, or add the row with its new code ({RULE})",
                    added.join(", ")
                )
            }
        }
    }
}

/// The switches of `rows`, each with its line.
fn switches_of(rows: &[Row]) -> Vec<(usize, Switch)> {
    rows.iter().map(|it| (it.line, Switch { old: it.fields[0].clone(), new: it.fields[1].clone() })).collect()
}

/// The problems of the ledger's `switches`; `exists` says whether a path is in the tree, `base`
/// what the base had.
fn switch_problems(switches: &[(usize, Switch)], exists: &dyn Fn(&str) -> bool, base: Option<&Base>) -> Vec<SwitchProblem> {
    let mut out = Vec::new();
    for (line, switch) in switches {
        if !exists(&switch.old) {
            out.push(SwitchProblem::OldGone { line: *line, switch: switch.clone() });
        }
        if !exists(&switch.new) {
            out.push(SwitchProblem::NewGone { line: *line, switch: switch.clone() });
        }
    }
    let Some(Base { name, switches: Some(then), paths }) = base else { return out };
    let now: BTreeSet<&Switch> = switches.iter().map(|(_, it)| it).collect();
    for switch in then {
        if !now.contains(switch) && exists(&switch.old) {
            out.push(SwitchProblem::Dropped { switch: switch.clone(), base: name.clone() });
        }
    }
    for (line, switch) in switches {
        if !then.contains(switch) && !paths.contains(&switch.old) {
            out.push(SwitchProblem::NothingToReplace { line: *line, switch: switch.clone(), base: name.clone() });
        }
    }
    let older: Vec<&Switch> = switches.iter().map(|(_, it)| it).filter(|it| paths.contains(&it.new)).collect();
    if older.len() > then.len() {
        let added = older.iter().filter(|it| !then.contains(**it)).map(|it| (*it).clone()).collect();
        out.push(SwitchProblem::Rise { now: older.len(), then: then.len(), base: name.clone(), added });
    }
    out
}

/// What the base `base` has: its tree's paths and its ledger.
fn read_base(root: &Path, base: &str) -> Result<Base, ReadError> {
    let dir = root.to_string_lossy().into_owned();
    let failed = |what: &'static str| move |why: String| ReadError::Base { base: base.to_owned(), what, why };
    let commit = format!("{base}^{{commit}}");
    git(root, &["-C", dir.as_str(), "rev-parse", "--verify", "--quiet", commit.as_str()]).map_err(failed("find the commit"))?;
    let listed = git(root, &["-C", dir.as_str(), "ls-tree", "-r", "-t", "--name-only", base]).map_err(failed("list its tree"))?;
    let paths: BTreeSet<String> = listed.lines().map(str::to_owned).collect();
    let switches = if paths.contains(SWITCHES) {
        let spec = format!("{base}:{SWITCHES}");
        let text = git(root, &["-C", dir.as_str(), "show", spec.as_str()]).map_err(failed("show the ledger"))?;
        let (rows, problems) = read_rows(&SWITCHES_SHAPE, &universal_newlines(text), &[0, 1]);
        if let Some(problem) = problems.into_iter().next() {
            return Err(ReadError::BaseList { base: base.to_owned(), problem });
        }
        Some(switches_of(&rows).into_iter().map(|(_, it)| it).collect())
    } else {
        None
    };
    Ok(Base { name: base.to_owned(), switches, paths })
}

fn switches(root: &Path, base: Option<&str>) {
    let text = match read_file(root, SWITCHES) {
        Ok(Some(text)) => text,
        Ok(None) => fail(SCRIPT, &format!("{SWITCHES} is not there: the ledger of unfinished replacements ({RULE})")),
        Err(e) => fail(SCRIPT, &e.to_string()),
    };
    let (rows, list_problems) = read_rows(&SWITCHES_SHAPE, &text, &[0, 1]);
    let base = base.map(|it| read_base(root, it).unwrap_or_else(|e| fail(SCRIPT, &e.to_string())));
    if let Some(Base { name, switches: None, .. }) = &base {
        println!("{SCRIPT} switches: {name} has no {SWITCHES}: the ledger begins with this change, so no row is compared with the base");
    }
    let exists = |path: &str| root.join(path).exists();
    let switches = switches_of(&rows);
    let mut said: Vec<String> = list_problems.iter().map(ToString::to_string).collect();
    said.extend(switch_problems(&switches, &exists, base.as_ref()).iter().map(ToString::to_string));
    report("switches", &said, &format!("{} unfinished replacements, each side in the tree", switches.len()));
}

// ---------------------------------------------------------------------------------------------
// homes

/// A row of tools/homes.txt whose crate's directory has no Cargo.toml.
#[derive(Debug, Clone, PartialEq, Eq)]
struct NoCrate {
    line: usize,
    concept: String,
    dir: String,
}

impl fmt::Display for NoCrate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{HOMES}:{}: the concept `{}` names {}, which holds no Cargo.toml: name the crate's directory from the root", self.line, self.concept, self.dir)
    }
}

/// The rows of tools/homes.txt whose crate is not there; `exists` says whether a directory
/// holds a Cargo.toml.
fn home_problems(rows: &[Row], exists: &dyn Fn(&str) -> bool) -> Vec<NoCrate> {
    rows.iter().filter(|it| !exists(&it.fields[1])).map(|it| NoCrate { line: it.line, concept: it.fields[0].clone(), dir: it.fields[1].clone() }).collect()
}

/// The one canonical home of `.blaze/` checkout and home-shelf paths (`tools/homes.txt`, rule 30).
const BLAZE_PATHS_HOME: &str = "crates/blaze-paths/src/lib.rs";
/// Maximum directory depth walked when scanning Rust sources under `crates/` and `scripts/` (rule 18).
const MAX_SCAN_DEPTH: usize = 32;

/// Canonical subpaths under `.blaze/` whose one home is `crates/blaze-paths` (`blaze_paths`).
const CANONICAL_BLAZE_SUBPATHS: &[&str] = &[
    blaze_paths::checkout::names::AT,
    blaze_paths::checkout::names::ANSWER,
    blaze_paths::checkout::names::FSEVENTS,
    blaze_paths::checkout::names::LAST,
    blaze_paths::checkout::names::LEAVES,
    blaze_paths::checkout::names::PACKS,
    blaze_paths::checkout::names::PROFILE,
    blaze_paths::checkout::names::RECORDS,
    blaze_paths::checkout::names::START,
    blaze_paths::home::names::BINS,
    blaze_paths::home::names::BUILD_SCRIPT,
    blaze_paths::home::names::C_CACHE,
    blaze_paths::home::names::JOURNAL,
    blaze_paths::home::names::NATIVE_SYSROOT,
    blaze_paths::home::names::NATIVE_WORK,
    blaze_paths::home::names::PROC_MACRO,
    blaze_paths::home::names::REMOTE_CHECKOUTS,
    blaze_paths::home::names::RUN,
    blaze_paths::home::names::SDK_ANSWERS,
    blaze_paths::home::names::SOURCES,
    blaze_paths::home::names::STORE,
    blaze_paths::home::names::TOOLCHAIN,
];

/// Placeholders preceding `.blaze/...` in help/usage prose (not runtime path literals).
const PROSE_PREFIXES: &[&str] = &[
    "<home>/",
    "<HOME>/",
    "<cwd>/",
    "<checkout>/",
    "<root>/",
    "$HOME/",
    "$BLAZE_HOME/",
    "<the command's home>/",
];

/// A forbidden raw `.blaze/` path literal found in a Rust string literal under `crates/` or `scripts/`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum PathLiteralProblem {
    /// A legacy `/v2` path literal under `.blaze/` (removed in whole-port to `.blaze`).
    LegacyV2 { file: String, line: usize },
    /// A raw `.blaze/<canonical>` path literal outside `crates/blaze-paths/src/lib.rs`.
    Scattered { file: String, line: usize, segment: String },
}

impl fmt::Display for PathLiteralProblem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PathLiteralProblem::LegacyV2 { file, line } => write!(
                f,
                "{file}:{line}: legacy `{}/v2` path literal in Rust source; remove `/v2` and import from `blaze_paths` ({BLAZE_PATHS_HOME}, {RULE})",
                blaze_paths::ROOT,
            ),
            PathLiteralProblem::Scattered { file, line, segment } => write!(
                f,
                "{file}:{line}: raw `{}/{segment}` path literal outside `{BLAZE_PATHS_HOME}`; import from `blaze_paths` (AGENTS.md rules 30 and 73)",
                blaze_paths::ROOT,
            ),
        }
    }
}

/// Visits every Rust string literal `(start_line_1_based, raw_content)` in `text`, skipping
/// line comments (`//`, `///`, `//!`), nested block comments (`/* ... */`), char literals
/// (`'"'`, `'\\'`, ...), and lifetimes (`'a`).
fn visit_rust_string_literals(text: &str, mut visit: impl FnMut(usize, &str)) {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    while i < len {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        // Line comment (`//`, `///`, `//!`).
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment (`/* ... /* ... */ ... */`).
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let mut depth = 1usize;
            i += 2;
            while i < len && depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Character literal vs lifetime: skip char literals so `'"'` and `'\''` never open a string.
        if b == b'\'' {
            if bytes.get(i + 1) == Some(&b'\\') {
                // Skip both `\` and the escaped byte (`'\''`, `'\\'`, `'\"'`, `'\n'`, `'\x7f'`, `'\u{..}'`).
                let mut j = i + 3;
                while j < len && j < i + 16 && bytes[j] != b'\n' {
                    if bytes[j] == b'\'' {
                        i = j + 1;
                        break;
                    }
                    j += 1;
                }
                if i < j {
                    i += 1;
                }
                continue;
            }
            if let Some(rest) = text.get(i + 1..) {
                let mut chars = rest.chars();
                if let Some(ch) = chars.next() {
                    if ch != '\'' && ch != '\n' && chars.next() == Some('\'') {
                        i += 1 + ch.len_utf8() + 1;
                        continue;
                    }
                }
            }
            i += 1;
            continue;
        }
        // Raw string literal: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`.
        let raw_r_pos = if b == b'r' {
            Some(i)
        } else if (b == b'b' || b == b'c') && bytes.get(i + 1) == Some(&b'r') {
            Some(i + 1)
        } else {
            None
        };
        if let Some(r_pos) = raw_r_pos {
            let prev_is_ident = i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if !prev_is_ident {
                let mut j = r_pos + 1;
                while bytes.get(j) == Some(&b'#') {
                    j += 1;
                }
                if bytes.get(j) == Some(&b'"') {
                    let hashes = j - (r_pos + 1);
                    let start_line = line;
                    let content_start = j + 1;
                    i = content_start;
                    let mut end = len;
                    while i < len {
                        if bytes[i] == b'\n' {
                            line += 1;
                            i += 1;
                            continue;
                        }
                        if bytes[i] == b'"'
                            && i + 1 + hashes <= len
                            && bytes[i + 1..i + 1 + hashes].iter().all(|&h| h == b'#')
                        {
                            end = i;
                            i += 1 + hashes;
                            break;
                        }
                        i += 1;
                    }
                    visit(start_line, &text[content_start..end]);
                    continue;
                }
            }
        }
        // Normal / byte / C string literal (`"..."`, `b"..."`, `c"..."`).
        if b == b'"' {
            let start_line = line;
            let content_start = i + 1;
            i = content_start;
            let mut end = len;
            while i < len {
                if bytes[i] == b'\\' {
                    if bytes.get(i + 1) == Some(&b'\n') {
                        line += 1;
                    }
                    i = (i + 2).min(len);
                    continue;
                }
                if bytes[i] == b'"' {
                    end = i;
                    i += 1;
                    break;
                }
                if bytes[i] == b'\n' {
                    line += 1;
                }
                i += 1;
            }
            visit(start_line, &text[content_start..end]);
            continue;
        }
        i += 1;
    }
}

/// Scans one Rust source file `text` (at repo-relative path `rel_path`) for legacy v2 path
/// literals and scattered raw canonical `.blaze/<subpath>` literals outside `crates/blaze-paths`.
fn path_literal_problems_in_source(rel_path: &str, text: &str) -> Vec<PathLiteralProblem> {
    let root_slash = format!("{}/", blaze_paths::ROOT);
    let mut out = Vec::new();
    visit_rust_string_literals(text, |start_line, lit| {
        let mut search_from = 0usize;
        while let Some(rel_idx) = lit[search_from..].find(&root_slash) {
            let at = search_from + rel_idx;
            search_from = at + root_slash.len();
            if at > 0 {
                let prev = lit.as_bytes()[at - 1];
                if prev.is_ascii_alphanumeric() || prev == b'_' || prev == b'.' {
                    continue;
                }
            }
            let after = &lit[at + root_slash.len()..];
            let seg_end = after
                .find(|c: char| {
                    matches!(
                        c,
                        '/' | '"' | '\'' | '`' | ',' | ')' | '}' | ']' | ':' | ';' | '>' | ' ' | '\t' | '\n' | '\r'
                    )
                })
                .unwrap_or(after.len());
            let seg = &after[..seg_end];
            let line = start_line + lit[..at].bytes().filter(|&b| b == b'\n').count();
            if seg == "v2" {
                out.push(PathLiteralProblem::LegacyV2 { file: rel_path.to_owned(), line });
                continue;
            }
            if rel_path == BLAZE_PATHS_HOME {
                continue;
            }
            if !CANONICAL_BLAZE_SUBPATHS.contains(&seg) {
                continue;
            }
            // Skip inline backtick code spans (e.g. `` `.blaze/profile.txt` `` in prose) and
            // help/usage placeholder strings (`<home>/.blaze/...`, `$HOME/.blaze/...`).
            let line_start = lit[..at].rfind('\n').map_or(0, |pos| pos + 1);
            let before_on_line = &lit[line_start..at];
            let in_backticks = before_on_line.bytes().filter(|&b| b == b'`').count() % 2 == 1;
            let has_prose_prefix = PROSE_PREFIXES.iter().any(|prefix| before_on_line.ends_with(prefix));
            if in_backticks || has_prose_prefix {
                continue;
            }
            out.push(PathLiteralProblem::Scattered {
                file: rel_path.to_owned(),
                line,
                segment: seg.to_owned(),
            });
        }
    });
    out
}

/// Walks `.rs` files under `crates/` and `scripts/` (up to [`MAX_SCAN_DEPTH`]) in sorted path order
/// and reports every [`PathLiteralProblem`].
fn path_literal_problems(root: &Path) -> Result<Vec<PathLiteralProblem>, ReadError> {
    let mut stack: Vec<(String, usize)> = Vec::new();
    for top in ["scripts", "scripts-release", "crates"] {
        if root.join(top).is_dir() {
            stack.push((top.to_owned(), 0));
        }
    }
    let mut files: Vec<String> = Vec::new();
    while let Some((dir, depth)) = stack.pop() {
        if depth >= MAX_SCAN_DEPTH {
            return Err(ReadError::Unreadable { path: dir, why: format!("scan depth reached {MAX_SCAN_DEPTH}") });
        }
        let unreadable = |e: std::io::Error| ReadError::Unreadable { path: dir.clone(), why: e.to_string() };
        let mut entries: Vec<(String, bool, bool)> = Vec::new();
        for entry in std::fs::read_dir(root.join(&dir)).map_err(unreadable)? {
            let entry = entry.map_err(unreadable)?;
            let name = entry.file_name().into_string().map_err(|bad| ReadError::Unreadable {
                path: dir.clone(), why: format!("non-UTF-8 entry {bad:?}"),
            })?;
            if matches!(name.as_str(), "target" | ".git") {
                continue;
            }
            let ft = entry.file_type().map_err(unreadable)?;
            let rel = format!("{dir}/{name}");
            entries.push((rel, ft.is_dir(), ft.is_file() && name.ends_with(".rs")));
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        for (rel, is_dir, is_rs) in entries {
            if is_dir {
                stack.push((rel, depth + 1));
            } else if is_rs {
                files.push(rel);
            }
        }
    }
    files.sort();
    let mut out = Vec::new();
    for rel in files {
        let text = read_file(root, &rel)?.ok_or_else(|| ReadError::Unreadable {
            path: rel.clone(), why: "file disappeared during scan".to_owned(),
        })?;
        out.extend(path_literal_problems_in_source(&rel, &text));
    }
    Ok(out)
}

/// The one canonical production home for `Maker::of_start` / `Maker::of_roots` in `blaze-cli`
/// (AGENTS.md rule 30, Wave 3 Lane D1).
const CODE_POOL_WORKER_HOME: &str = "crates/blaze-cli/src/code_pool/worker.rs";
const BLAZE_CLI_SRC: &str = "crates/blaze-cli/src";
const MAKER_CONSTRUCTORS: [&str; 2] = ["Maker::of_start", "Maker::of_roots"];
/// Gate for `homes-check`: flip to `true` once Batch 2 finishes porting the remaining callers
/// (`build/`, `own_process.rs`, `run_parent.rs`, `test_drive.rs`, `test_suite_cache.rs`,
/// `native_module_compile.rs`) into `crates/blaze-cli/src/code_pool/`.
const ENFORCE_SINGLE_MAKER_SITE: bool = true;

/// A violation of the 1-site `Maker::of_start` / `Maker::of_roots` invariant in `blaze-cli`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum MakerSiteProblem {
    /// A `Maker::of_start` or `Maker::of_roots` call outside [`CODE_POOL_WORKER_HOME`].
    OutsideHome { file: String, line: usize, ctor: &'static str },
    /// More than one `Maker::of_start` / `Maker::of_roots` call inside [`CODE_POOL_WORKER_HOME`].
    MultipleInHome { file: String, line: usize, first_line: usize, ctor: &'static str },
}

impl fmt::Display for MakerSiteProblem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MakerSiteProblem::OutsideHome { file, line, ctor } => write!(
                f,
                "{file}:{line}: `{ctor}` outside `{CODE_POOL_WORKER_HOME}`; route through `crate::code_pool::CodePool` ({RULE})"
            ),
            MakerSiteProblem::MultipleInHome { file, line, first_line, ctor } => write!(
                f,
                "{file}:{line}: second `{ctor}` in `{CODE_POOL_WORKER_HOME}` (first at line {first_line}); keep exactly ONE `Maker` construction site ({RULE})"
            ),
        }
    }
}

/// Visits every non-comment, non-string Rust code slice `(start_line_1_based, slice)` in `text`,
/// skipping line comments (`//`, `///`, `//!`), nested block comments (`/* ... */`), char
/// literals, normal/byte/C string literals, and raw string literals (`r"..."`, `r#"..."#`).
fn visit_rust_code_segments(text: &str, mut visit: impl FnMut(usize, &str)) {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut seg_start = 0usize;
    let mut seg_line = 1usize;

    let flush = |seg_start: &mut usize, seg_line: usize, end: usize, visit: &mut dyn FnMut(usize, &str)| {
        if *seg_start < end {
            visit(seg_line, &text[*seg_start..end]);
        }
        *seg_start = end;
    };

    while i < len {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        // Line comment (`//`, `///`, `//!`).
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            flush(&mut seg_start, seg_line, i, &mut visit);
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            seg_start = i;
            seg_line = line;
            continue;
        }
        // Nested block comment (`/* ... /* ... */ ... */`).
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            flush(&mut seg_start, seg_line, i, &mut visit);
            let mut depth = 1usize;
            i += 2;
            while i < len && depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            seg_start = i;
            seg_line = line;
            continue;
        }
        // Character literal vs lifetime.
        if b == b'\'' {
            if bytes.get(i + 1) == Some(&b'\\') {
                flush(&mut seg_start, seg_line, i, &mut visit);
                let mut j = i + 3;
                while j < len && j < i + 16 && bytes[j] != b'\n' {
                    if bytes[j] == b'\'' {
                        i = j + 1;
                        break;
                    }
                    j += 1;
                }
                if i < j {
                    i += 1;
                }
                seg_start = i;
                seg_line = line;
                continue;
            }
            if let Some(rest) = text.get(i + 1..) {
                let mut chars = rest.chars();
                if let Some(ch) = chars.next() {
                    if ch != '\'' && ch != '\n' && chars.next() == Some('\'') {
                        flush(&mut seg_start, seg_line, i, &mut visit);
                        i += 1 + ch.len_utf8() + 1;
                        seg_start = i;
                        seg_line = line;
                        continue;
                    }
                }
            }
            i += 1;
            continue;
        }
        // Raw string literal: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`.
        let raw_r_pos = if b == b'r' {
            Some(i)
        } else if (b == b'b' || b == b'c') && bytes.get(i + 1) == Some(&b'r') {
            Some(i + 1)
        } else {
            None
        };
        if let Some(r_pos) = raw_r_pos {
            let prev_is_ident = i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if !prev_is_ident {
                let mut j = r_pos + 1;
                while bytes.get(j) == Some(&b'#') {
                    j += 1;
                }
                if bytes.get(j) == Some(&b'"') {
                    let hashes = j - (r_pos + 1);
                    flush(&mut seg_start, seg_line, i, &mut visit);
                    i = j + 1;
                    while i < len {
                        if bytes[i] == b'\n' {
                            line += 1;
                            i += 1;
                            continue;
                        }
                        if bytes[i] == b'"'
                            && i + 1 + hashes <= len
                            && bytes[i + 1..i + 1 + hashes].iter().all(|&h| h == b'#')
                        {
                            i += 1 + hashes;
                            break;
                        }
                        i += 1;
                    }
                    seg_start = i;
                    seg_line = line;
                    continue;
                }
            }
        }
        // Normal / byte / C string literal (`"..."`, `b"..."`, `c"..."`).
        if b == b'"' {
            flush(&mut seg_start, seg_line, i, &mut visit);
            i += 1;
            while i < len {
                if bytes[i] == b'\\' {
                    if bytes.get(i + 1) == Some(&b'\n') {
                        line += 1;
                    }
                    i = (i + 2).min(len);
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                if bytes[i] == b'\n' {
                    line += 1;
                }
                i += 1;
            }
            seg_start = i;
            seg_line = line;
            continue;
        }
        i += 1;
    }
    flush(&mut seg_start, seg_line, len, &mut visit);
}

#[inline]
fn is_rust_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Scans one Rust source file `text` (at repo-relative path `rel_path`) for violations of the
/// 1-site `Maker::of_start` / `Maker::of_roots` invariant under `crates/blaze-cli/src/`.
fn maker_site_problems_in_source(rel_path: &str, text: &str) -> Vec<MakerSiteProblem> {
    if !rel_path.starts_with("crates/blaze-cli/src/") {
        return Vec::new();
    }
    let mut hits: Vec<(usize, &'static str)> = Vec::new();
    visit_rust_code_segments(text, |start_line, seg| {
        for ctor in MAKER_CONSTRUCTORS {
            let mut from = 0usize;
            while let Some(rel_idx) = seg[from..].find(ctor) {
                let at = from + rel_idx;
                let end = at + ctor.len();
                from = end;
                let prev_ident = at > 0 && is_rust_ident_byte(seg.as_bytes()[at - 1]);
                let next_ident = seg.as_bytes().get(end).is_some_and(|&b| is_rust_ident_byte(b));
                if prev_ident || next_ident {
                    continue;
                }
                let line = start_line + seg[..at].bytes().filter(|&b| b == b'\n').count();
                hits.push((line, ctor));
            }
        }
    });
    hits.sort_by_key(|&(line, _)| line);

    let mut out = Vec::new();
    if rel_path == CODE_POOL_WORKER_HOME {
        if let Some(&(first_line, _)) = hits.first() {
            for &(line, ctor) in hits.iter().skip(1) {
                out.push(MakerSiteProblem::MultipleInHome {
                    file: rel_path.to_owned(),
                    line,
                    first_line,
                    ctor,
                });
            }
        }
    } else {
        for (line, ctor) in hits {
            out.push(MakerSiteProblem::OutsideHome { file: rel_path.to_owned(), line, ctor });
        }
    }
    out
}

/// Walks `.rs` files under `crates/blaze-cli/src/` (up to [`MAX_SCAN_DEPTH`]) in sorted path order
/// and reports every [`MakerSiteProblem`].
fn maker_site_problems(root: &Path) -> Result<Vec<MakerSiteProblem>, ReadError> {
    if !root.join(BLAZE_CLI_SRC).is_dir() {
        return Ok(Vec::new());
    }
    let mut stack: Vec<(String, usize)> = vec![(BLAZE_CLI_SRC.to_owned(), 0)];
    let mut files: Vec<String> = Vec::new();
    while let Some((dir, depth)) = stack.pop() {
        if depth >= MAX_SCAN_DEPTH {
            return Err(ReadError::Unreadable { path: dir, why: format!("scan depth reached {MAX_SCAN_DEPTH}") });
        }
        let unreadable = |e: std::io::Error| ReadError::Unreadable { path: dir.clone(), why: e.to_string() };
        let mut entries: Vec<(String, bool, bool)> = Vec::new();
        for entry in std::fs::read_dir(root.join(&dir)).map_err(unreadable)? {
            let entry = entry.map_err(unreadable)?;
            let name = entry.file_name().into_string().map_err(|bad| ReadError::Unreadable {
                path: dir.clone(), why: format!("non-UTF-8 entry {bad:?}"),
            })?;
            if matches!(name.as_str(), "target" | ".git") {
                continue;
            }
            let ft = entry.file_type().map_err(unreadable)?;
            let rel = format!("{dir}/{name}");
            entries.push((rel, ft.is_dir(), ft.is_file() && name.ends_with(".rs")));
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        for (rel, is_dir, is_rs) in entries {
            if is_dir {
                stack.push((rel, depth + 1));
            } else if is_rs {
                files.push(rel);
            }
        }
    }
    files.sort();
    let mut out = Vec::new();
    for rel in files {
        let text = read_file(root, &rel)?.ok_or_else(|| ReadError::Unreadable {
            path: rel.clone(), why: "file disappeared during scan".to_owned(),
        })?;
        out.extend(maker_site_problems_in_source(&rel, &text));
    }
    Ok(out)
}

fn maker_sites(root: &Path) {
    let problems = maker_site_problems(root).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let said: Vec<String> = problems.iter().map(ToString::to_string).collect();
    report("maker-sites", &said, &format!("exactly 1 `Maker` construction site, in `{CODE_POOL_WORKER_HOME}`"));
}

fn homes(root: &Path) {
    let text = match read_file(root, HOMES) {
        Ok(Some(text)) => text,
        Ok(None) => fail(SCRIPT, &format!("{HOMES} is not there: it names each concept's one home ({RULE})")),
        Err(e) => fail(SCRIPT, &e.to_string()),
    };
    let (rows, list_problems) = read_rows(&HOMES_SHAPE, &text, &[1]);
    let exists = |dir: &str| root.join(dir).join("Cargo.toml").is_file();
    let mut said: Vec<String> = list_problems.iter().map(ToString::to_string).collect();
    said.extend(home_problems(&rows, &exists).iter().map(ToString::to_string));
    let path_problems = path_literal_problems(root).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    said.extend(path_problems.iter().map(ToString::to_string));
    if ENFORCE_SINGLE_MAKER_SITE {
        let maker_problems = maker_site_problems(root).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
        said.extend(maker_problems.iter().map(ToString::to_string));
    }
    report("homes", &said, &format!("{} concepts, each with one home; zero legacy v2 or scattered `.blaze/` literals", rows.len()));
}

// ---------------------------------------------------------------------------------------------

fn main_with(it: &Args) {
    let root: PathBuf =
        std::fs::canonicalize(&it.root).unwrap_or_else(|_| std::env::current_dir().unwrap_or_default().join(&it.root));
    if it.base.is_some() && !matches!(it.command.as_str(), "all" | "switches-check") {
        fail(SCRIPT, &format!("`base` is for `all` or `switches-check` only, not {}", it.command));
    }
    match it.command.as_str() {
        "all" => {
            orphans(&root, false);
            switches(&root, it.base.as_deref());
            homes(&root);
        }
        "orphans-check" => orphans(&root, false),
        "orphans-write" => orphans(&root, true),
        "switches-check" => switches(&root, it.base.as_deref()),
        "homes-check" => homes(&root),
        "maker-sites-check" => maker_sites(&root),
        other => fail(SCRIPT, &format!("no command {other:?}")),
    }
}

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

/// The selftest's workspace. `a` and `d` are its orphans: nothing names `a`, and only `a`'s
/// dev-dependencies name `d`. `b` is named by `a`, `c` by `b`'s build-dependencies through a
/// renamed root entry, `e` by scripts/ under a target table, `f` only by vendor/v, which `c`
/// reaches by path; `tool` is a binary and `out` is excluded.
const FIXTURE: [(&str, &str); 11] = [
    (
        "Cargo.toml",
        "[workspace]\nmembers = [\"crates/*\", \"scripts\"]\nexclude = [\"crates/out\"]\n\n[workspace.dependencies]\na = { path = \"crates/a\" }\nb = { path = \"crates/b\" }\nrenamed = { path = \"crates/c\", package = \"c\" }\nserde = \"1\"\n",
    ),
    ("crates/a/Cargo.toml", "[package]\nname = \"a\"\ndescription = \"the a\"\n\n[dependencies]\nb.workspace = true\nserde = { workspace = true }\n\n[dev-dependencies]\nd = { path = \"../d\" }\n"),
    ("crates/b/Cargo.toml", "[package]\nname = \"b\"\n\n[build-dependencies]\nrenamed = { workspace = true }\n"),
    ("crates/c/Cargo.toml", "[package]\nname = \"c\"\n\n[dependencies]\nv = { path = \"../../vendor/v\" }\n"),
    ("crates/d/Cargo.toml", "[package]\nname = \"d\"\n"),
    ("crates/e/Cargo.toml", "[package]\nname = \"e\"\n"),
    ("crates/f/Cargo.toml", "[package]\nname = \"f\"\n"),
    ("crates/tool/Cargo.toml", "[package]\nname = \"tool\"\n"),
    ("crates/tool/src/main.rs", "fn main() {}\n"),
    ("crates/out/Cargo.toml", "[package]\nname = \"out\"\n"),
    ("scripts/Cargo.toml", "[package]\nname = \"scripts\"\n\n[target.'cfg(unix)'.dependencies]\ne = { path = \"../crates/e\" }\n"),
];
const FIXTURE_VENDOR: (&str, &str) = ("vendor/v/Cargo.toml", "[package]\nname = \"v\"\n\n[dependencies]\nf = { path = \"../../crates/f\" }\n");

fn selftest() {
    let tmp = TempDir::new("homes-selftest-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    let put = |path: &str, text: &str| {
        let full = tmp.path().join(path);
        let made = full.parent().map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(&full, text));
        made.unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &format!("{path} is not written: {e}")));
    };
    for (path, text) in FIXTURE.iter().chain([&FIXTURE_VENDOR]) {
        put(path, text);
    }
    let read = || graph(tmp.path()).unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &format!("the fixture reads: {e}")));
    let exists = |dir: &str| tmp.path().join(dir).join("Cargo.toml").is_file();

    // The orphans: dev-dependencies do not count, a rename, a target table, a vendored fork
    // reached by path and scripts/ do; a binary and an excluded crate are none.
    let tree = read();
    let found: Vec<String> = tree.orphans().into_keys().collect();
    expect(found == ["crates/a", "crates/d"], &format!("the fixture's orphans: {found:?}"));
    expect(tree.used("crates/c") == Some(Used::By(vec!["crates/b".to_owned()])), "a renamed workspace entry names its crate");
    expect(tree.used("crates/f") == Some(Used::By(vec!["vendor/v".to_owned()])), "a vendored fork the workspace reaches is a dependent");
    expect(tree.used("crates/tool") == Some(Used::Binary) && tree.used("crates/out") == Some(Used::NotMember), "a binary and an excluded crate");
    // Planted: the cause removed, its effect goes: without `a`'s dependency, `b` is an orphan.
    put("crates/a/Cargo.toml", &FIXTURE[1].1.replace("b.workspace = true\n", ""));
    let cut = read();
    expect(cut.orphans().contains_key("crates/b"), "`b` with its one dependent's entry removed is an orphan");
    put("crates/a/Cargo.toml", FIXTURE[1].1);

    // The list: the pass case, then one planted violation per refusal.
    let check = |text: &str| -> (Vec<ListProblem>, Vec<OrphanProblem>) {
        let (rows, list) = read_rows(&ORPHANS_SHAPE, text, &[0]);
        (list, orphan_problems(&tree, &rows, &exists))
    };
    let good = "# header\ncrates/a\tthe a, a product\ncrates/d\ttest data\n";
    expect(check(good) == (vec![], vec![]), &format!("the good list holds: {:?}", check(good)));
    let (_, said) = check("crates/a\twhy\n");
    expect(said == [OrphanProblem::Unlisted { dir: "crates/d".to_owned(), description: None }], &format!("an orphan with no line: {said:?}"));
    let (_, said) = check(&format!("{good}crates/gone\twhy\n"));
    expect(said == [OrphanProblem::Gone { line: 4, dir: "crates/gone".to_owned() }], &format!("a crate gone: {said:?}"));
    let (_, said) = check("crates/a\twhy\ncrates/c\twhy\ncrates/d\twhy\n");
    expect(
        said == [OrphanProblem::NotOrphan { line: 2, dir: "crates/c".to_owned(), used: Used::By(vec!["crates/b".to_owned()]) }],
        &format!("a crate with a dependent: {said:?}"),
    );
    let (_, said) = check(&format!("{good}crates/tool\twhy\n"));
    expect(said == [OrphanProblem::NotOrphan { line: 4, dir: "crates/tool".to_owned(), used: Used::Binary }], &format!("a binary: {said:?}"));
    let (_, said) = check(&format!("crates/a\twhy\ncrates/d\t{NO_REASON}\n"));
    expect(said == [OrphanProblem::NoReason { line: 2, dir: "crates/d".to_owned() }], &format!("the placeholder reason: {said:?}"));
    let (list, _) = check("crates/d\twhy\ncrates/a\twhy\n");
    expect(matches!(list.as_slice(), [ListProblem::Unsorted { line: 2, .. }]), &format!("unsorted: {list:?}"));
    let (list, _) = check("crates/a\twhy\ncrates/a\tagain\ncrates/d\twhy\n");
    expect(matches!(list.as_slice(), [ListProblem::TwoRows { line: 2, first: 1, .. }]), &format!("two rows: {list:?}"));
    let (list, _) = check("crates/a\ncrates/d\t\n");
    expect(list.len() == 2 && list.iter().all(|it| matches!(it, ListProblem::NotARow { .. })), &format!("no reason field, an empty one: {list:?}"));
    let (rows_a, _) = read_rows(&ORPHANS_SHAPE, "crates/a\tkept\ncrates/gone\tdropped\n", &[0]);
    let written = render_orphans(&tree, &rows_a);
    expect(written == format!("{ORPHANS_HEADER}crates/a\tkept\ncrates/d\t{NO_REASON}\n"), &format!("write keeps reasons, drops stale lines: {written:?}"));

    // switches: the pass case, then each refusal.
    for path in ["crates/old.rs", "crates/new.rs", "crates/new2.rs", "crates/new3.rs"] {
        put(path, "");
    }
    let there = |path: &str| tmp.path().join(path).exists();
    let ledger = |text: &str, base: Option<&Base>| -> (Vec<ListProblem>, Vec<SwitchProblem>) {
        let (rows, list) = read_rows(&SWITCHES_SHAPE, text, &[0, 1]);
        (list, switch_problems(&switches_of(&rows), &there, base))
    };
    let one = "crates/old.rs\tcrates/new.rs\tD1\tP7 deletes it\n";
    let switch = |old: &str, new: &str| Switch { old: old.to_owned(), new: new.to_owned() };
    let at_base = |paths: &[&str], then: &[Switch]| Base {
        name: "base".to_owned(),
        switches: Some(then.iter().cloned().collect()),
        paths: paths.iter().map(|it| (*it).to_owned()).collect(),
    };
    let base = at_base(&["crates", "crates/old.rs", "crates/new.rs", "crates/new2.rs"], &[switch("crates/old.rs", "crates/new.rs")]);
    expect(ledger(one, None) == (vec![], vec![]) && ledger(one, Some(&base)) == (vec![], vec![]), "the good ledger holds, with and without a base");
    let (_, said) = ledger("crates/gone.rs\tcrates/new.rs\tD1\tx\n", None);
    expect(said == [SwitchProblem::OldGone { line: 1, switch: switch("crates/gone.rs", "crates/new.rs") }], &format!("an old path gone: {said:?}"));
    let (_, said) = ledger("crates/old.rs\tcrates/none.rs\tD1\tx\n", None);
    expect(said == [SwitchProblem::NewGone { line: 1, switch: switch("crates/old.rs", "crates/none.rs") }], &format!("a new path missing: {said:?}"));
    let (_, said) = ledger("", Some(&base));
    expect(said == [SwitchProblem::Dropped { switch: switch("crates/old.rs", "crates/new.rs"), base: "base".to_owned() }], &format!("a row dropped: {said:?}"));
    let opened = format!("{one}crates/old.rs\tcrates/new3.rs\tD2\tx\n");
    expect(ledger(&opened, Some(&base)) == (vec![], vec![]), "a switch opened beside its new code holds");
    let (_, said) = ledger(&format!("{one}crates/old.rs\tcrates/new2.rs\tD2\tx\n"), Some(&base));
    expect(
        said == [SwitchProblem::Rise { now: 2, then: 1, base: "base".to_owned(), added: vec![switch("crates/old.rs", "crates/new2.rs")] }],
        &format!("a switch opened late: {said:?}"),
    );
    let fresh = at_base(&["crates", "crates/old.rs", "crates/new.rs"], &[switch("crates/old.rs", "crates/new.rs")]);
    let (_, said) = ledger(&format!("crates/new3.rs\tcrates/new2.rs\tD3\tx\n{one}"), Some(&fresh));
    expect(
        said == [SwitchProblem::NothingToReplace { line: 1, switch: switch("crates/new3.rs", "crates/new2.rs"), base: "base".to_owned() }],
        &format!("a switch whose old code is new: {said:?}"),
    );
    let none = Base { name: "base".to_owned(), switches: None, paths: BTreeSet::new() };
    expect(ledger(one, Some(&none)) == (vec![], vec![]), "a base with no ledger compares no row");
    let (list, _) = ledger(&format!("crates/old.rs\tcrates/new.rs\tD1\n{one}{one}crates/a.rs/\tcrates/new.rs\tD1\tx\n"), None);
    expect(
        matches!(list.as_slice(), [ListProblem::NotARow { line: 1, .. }, ListProblem::TwoRows { line: 3, first: 2, .. }, ListProblem::NotARow { line: 4, .. }]),
        &format!("three fields, two rows, a path ending in `/`: {list:?}"),
    );
    let (list, _) = ledger(&format!("crates/z.rs\tcrates/new.rs\tD1\tx\n{one}"), None);
    expect(matches!(list.as_slice(), [ListProblem::Unsorted { line: 2, .. }]), &format!("an unsorted ledger: {list:?}"));

    // homes: the pass case, then each refusal.
    let home = |text: &str| -> (Vec<ListProblem>, Vec<NoCrate>) {
        let (rows, list) = read_rows(&HOMES_SHAPE, text, &[1]);
        (list, home_problems(&rows, &exists))
    };
    let good = "# concept\tcrate dir\titem\nhex\tcrates/a\ta::hex\nleb128\tcrates/b\tb::leb\n";
    expect(home(good) == (vec![], vec![]), &format!("the good homes hold: {:?}", home(good)));
    let (list, _) = home(&format!("{good}hex\tcrates/b\tb::hex\n"));
    expect(matches!(list.as_slice(), [ListProblem::TwoRows { line: 4, first: 2, .. }]), &format!("a concept twice: {list:?}"));
    let (_, said) = home("hex\tcrates/none\tnone::hex\n");
    expect(said == [NoCrate { line: 1, concept: "hex".to_owned(), dir: "crates/none".to_owned() }], &format!("a crate not there: {said:?}"));
    let (list, _) = home("leb128\tcrates/b\tb::leb\nhex\tcrates/a\ta::hex\n");
    expect(matches!(list.as_slice(), [ListProblem::Unsorted { line: 2, .. }]), &format!("unsorted homes: {list:?}"));
    let (list, _) = home("hex\tcrates/a\n");
    expect(matches!(list.as_slice(), [ListProblem::NotARow { line: 1, .. }]), &format!("a row with no item: {list:?}"));

    expect(join("crates/a", "../../vendor/v").as_deref() == Some("vendor/v") && join("crates", "../..").is_none(), "a path joined, one leaving the root");

    // blaze_paths DRY gate: ignores comments/docstrings/char literals/prose/non-canonical fixtures,
    // refuses legacy v2 literals everywhere, and refuses scattered canonical literals outside
    // crates/blaze-paths/src/lib.rs.
    let v2_seg = format!("{}/v2", blaze_paths::ROOT);
    let profile_path = blaze_paths::checkout::PROFILE;
    let toolchain_path = blaze_paths::home::TOOLCHAIN;
    let clean_src = format!(
        "//! doc comment mentioning `{v2_seg}/profile.txt` and \"{profile_path}\"\n\
         /// another doc comment `{toolchain_path}`\n\
         // line comment \"{v2_seg}/store\"\n\
         /* nested /* \"{v2_seg}/at\" */ comment \"{profile_path}\" */\n\
         const Q: char = '\"';\n\
         const SQ: char = '\\'';\n\
         const OK_IGNORE: &str = \"{}/.gitignore\";\n\
         const OK_FIXTURE: &str = \"src/{}/kept.txt\";\n\
         const OK_PROSE: &str = \"see `{profile_path}` or <home>/{toolchain_path}\";\n",
        blaze_paths::ROOT,
        blaze_paths::ROOT,
    );
    let clean_found = path_literal_problems_in_source("crates/a/src/lib.rs", &clean_src);
    expect(clean_found.is_empty(), &format!("comments, char literals, and prose have zero false positives: {clean_found:?}"));

    let bad_v2 = format!(
        "const A: &str = \"{v2_seg}/store\";\n\
         const B: &str = r#\"/h/{v2_seg}/toolchain\"#;\n\
         const C: &[u8] = b\"{v2_seg}\";\n"
    );
    let v2_found = path_literal_problems_in_source("crates/a/src/lib.rs", &bad_v2);
    expect(
        v2_found
            == [
                PathLiteralProblem::LegacyV2 { file: "crates/a/src/lib.rs".to_owned(), line: 1 },
                PathLiteralProblem::LegacyV2 { file: "crates/a/src/lib.rs".to_owned(), line: 2 },
                PathLiteralProblem::LegacyV2 { file: "crates/a/src/lib.rs".to_owned(), line: 3 },
            ],
        &format!("legacy v2 literals refused across normal, raw, and byte strings: {v2_found:?}"),
    );

    let scattered = format!(
        "const P: &str = \"{profile_path}\";\n\
         fn f(home: &str) -> String {{ format!(\"{{home}}/{toolchain_path}\") }}\n"
    );
    let scattered_found = path_literal_problems_in_source("crates/a/src/lib.rs", &scattered);
    expect(
        scattered_found
            == [
                PathLiteralProblem::Scattered {
                    file: "crates/a/src/lib.rs".to_owned(),
                    line: 1,
                    segment: blaze_paths::checkout::names::PROFILE.to_owned(),
                },
                PathLiteralProblem::Scattered {
                    file: "crates/a/src/lib.rs".to_owned(),
                    line: 2,
                    segment: blaze_paths::home::names::TOOLCHAIN.to_owned(),
                },
            ],
        &format!("scattered canonical `.blaze/` literals refused: {scattered_found:?}"),
    );
    expect(
        path_literal_problems_in_source(BLAZE_PATHS_HOME, &scattered).is_empty(),
        "crates/blaze-paths/src/lib.rs is allowed to define canonical paths",
    );
    expect(
        path_literal_problems_in_source(BLAZE_PATHS_HOME, &bad_v2).len() == 3,
        "legacy v2 is still refused even in crates/blaze-paths/src/lib.rs",
    );
    put("crates/a/src/bad.rs", &scattered);
    let walked = path_literal_problems(tmp.path()).unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    let want_walked = PathLiteralProblem::Scattered {
        file: "crates/a/src/bad.rs".to_owned(),
        line: 1,
        segment: blaze_paths::checkout::names::PROFILE.to_owned(),
    };
    expect(walked.len() == 2 && walked[0] == want_walked, &format!("tree walk catches violations: {walked:?}"));

    // 1-site Maker::of_start / Maker::of_roots gate: ignores comments/strings, permits 1 site in
    // CODE_POOL_WORKER_HOME, refuses extra sites in home and any site outside home.
    let maker_comments_only = "\
        //! doc mentioning Maker::of_start and Maker::of_roots\n\
        // line comment Maker::of_start()\n\
        /* nested /* Maker::of_roots() */ comment */\n\
        const S: &str = \"Maker::of_start\";\n\
        const R: &str = r#\"Maker::of_roots\"#;\n\
        fn NotMaker_of_start() {}\n";
    expect(
        maker_site_problems_in_source("crates/blaze-cli/src/own_process.rs", maker_comments_only).is_empty(),
        "comments, strings, and unrelated identifiers have zero false positives for maker-sites gate",
    );
    let one_in_home = "fn build() { let _ = Maker::of_start(a, b); }\n";
    expect(
        maker_site_problems_in_source(CODE_POOL_WORKER_HOME, one_in_home).is_empty(),
        "single Maker::of_start inside code_pool/worker.rs is allowed",
    );
    let two_in_home = "fn a() { Maker::of_start(); }\nfn b() { Maker::of_roots(); }\n";
    expect(
        maker_site_problems_in_source(CODE_POOL_WORKER_HOME, two_in_home)
            == [MakerSiteProblem::MultipleInHome {
                file: CODE_POOL_WORKER_HOME.to_owned(),
                line: 2,
                first_line: 1,
                ctor: "Maker::of_roots",
            }],
        "second Maker constructor inside code_pool/worker.rs is refused",
    );
    let outside_home = "fn bad() { blaze_ladder::run::make_one::Maker::of_start(); }\nfn bad2() { Maker::of_roots(); }\n";
    expect(
        maker_site_problems_in_source("crates/blaze-cli/src/own_process.rs", outside_home)
            == [
                MakerSiteProblem::OutsideHome {
                    file: "crates/blaze-cli/src/own_process.rs".to_owned(),
                    line: 1,
                    ctor: "Maker::of_start",
                },
                MakerSiteProblem::OutsideHome {
                    file: "crates/blaze-cli/src/own_process.rs".to_owned(),
                    line: 2,
                    ctor: "Maker::of_roots",
                },
            ],
        "Maker::of_start and Maker::of_roots outside code_pool/worker.rs are refused",
    );
    put(CODE_POOL_WORKER_HOME, one_in_home);
    put("crates/blaze-cli/src/rogue.rs", outside_home);
    let walked_makers = maker_site_problems(tmp.path())
        .unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    expect(
        walked_makers.len() == 2
            && walked_makers[0]
                == MakerSiteProblem::OutsideHome {
                    file: "crates/blaze-cli/src/rogue.rs".to_owned(),
                    line: 1,
                    ctor: "Maker::of_start",
                },
        &format!("tree walk catches rogue Maker constructors: {walked_makers:?}"),
    );

    // Multi-segment `*` glob expansion (`crates/blaze/*/*`, `crates/std/*`, `../crates/apps/*/*`).
    let nested_tmp = TempDir::new("homes-nested-selftest-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    for (rel, body) in [
        ("Cargo.toml", "[workspace]\nmembers = [\"crates/blaze/*/*\", \"crates/std/*\"]\n[workspace.dependencies]\nblaze-scope = { path = \"crates/blaze/front/blaze-scope\" }\nblaze-std = { path = \"crates/std/blaze-std\" }\n"),
        ("apps/Cargo.toml", "[workspace]\nmembers = [\"../crates/apps/*/*\"]\n[workspace.dependencies]\nblaze-std = { path = \"../crates/std/blaze-std\" }\nharness = { path = \"../crates/apps/harness/harness\" }\n"),
        ("crates/blaze/front/blaze-scope/Cargo.toml", "[package]\nname = \"blaze-scope\"\n[dependencies]\nblaze-std.workspace = true\n"),
        ("crates/std/blaze-std/Cargo.toml", "[package]\nname = \"blaze-std\"\n"),
        ("crates/apps/harness/harness/Cargo.toml", "[package]\nname = \"harness\"\n[dependencies]\nblaze-std.workspace = true\n"),
        ("crates/apps/harness/harness/src/main.rs", "fn main() {}\n"),
    ] {
        let full = nested_tmp.path().join(rel);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(&full, body).unwrap();
    }
    let nested_graph = graph(nested_tmp.path()).unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &format!("nested fixture reads: {e}")));
    let nested_orphans: Vec<String> = nested_graph.orphans().into_keys().collect();
    expect(
        nested_orphans == ["crates/blaze/front/blaze-scope"]
            && nested_graph.used("crates/std/blaze-std").is_some()
            && nested_graph.used("crates/apps/harness/harness") == Some(Used::Binary),
        &format!("nested 3- and 4-level workspace members resolve cleanly: {nested_orphans:?}"),
    );

    println!("{SCRIPT} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    match args {
        [one] if one == "selftest" => selftest(),
        [one] => main_with(&input::parse::<Args>(one, SCRIPT)),
        _ => {
            eprintln!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
            std::process::exit(1);
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}"))))
        .collect();
    run_cli(&args);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The script's own cases run under `blaze test` too.
    #[test]
    fn the_selftest_holds() {
        selftest();
    }
}
