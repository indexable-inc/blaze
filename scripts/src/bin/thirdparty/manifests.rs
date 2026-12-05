//! The manifests' shape (`manifests-check`, `manifests-report`): every member names each
//! dependency through its workspace root's `[workspace.dependencies]` (Workspace 1 `Cargo.toml`
//! or, when present, Workspace 2 `apps/Cargo.toml`), and each workspace root names every member
//! there once, by its path. A hard check, not a ratchet: the tree holds it today.

use std::collections::{BTreeMap, BTreeSet};
use core::fmt;

use super::{
    DEP_TABLES, DepsError, Fixture, Place, ROOT, Tree, expand_member_pattern, expect, get_bool, get_str, get_strs, get_table, join, line_of,
    manifest_path, toml, with_toml,
};

/// Workspace 2 (apps / everything else) directory and manifest path, from the checkout root.
const APPS_DIR: &str = "apps";
const APPS_ROOT: &str = "apps/Cargo.toml";

pub(super) const MANIFESTS_DOC: &str = r#"
    command   manifests-check   every member's manifest names each dependency, in every table
                                (`[dependencies]`, `[dev-dependencies]`, `[build-dependencies]`,
                                each `[target.<cfg>.*]` form; inline, dotted or a sub-table) as
                                `name.workspace = true` or `name = { workspace = true, .. }` with
                                no key but `features`, `optional` and `default-features`; a
                                `path`, `version`, `git`, `branch`, `rev`, `tag`, `registry` or
                                `package` is refused naming the manifest, the table, the entry
                                and the line to write. The workspace roots (`Cargo.toml` for W1
                                and, when present, `apps/Cargo.toml` for W2): every directory
                                with a Cargo.toml under crates/, crates/harness/, tools/astlog/,
                                and (when W2 exists) apps/, plus scripts/ and the site's four
                                wasm and renderer crates, is a member of exactly one workspace
                                (less `NOT_MEMBERS`, which must stay out; `apps/Cargo.toml` is
                                W2's workspace root), and has exactly one `[workspace.dependencies]`
                                entry `name = { path = "<rel>" }` in its workspace whose name is
                                its package's; an entry whose path has no manifest, or a second
                                entry for one package, is refused; each table's keys go down in
                                byte order (descents held at `DESCENTS`: only goes down).
                                `[package]` keys the workspace's `[workspace.package]` defines
                                and `[lints] workspace = true` that a member does not inherit
                                are counted, not refused
              manifests-report  per member: the entries not on `workspace = true`, the keys
                                not inherited
"#;

/// Directories with a Cargo.toml that are not members, and must stay out, each with why.
const NOT_MEMBERS: [(&str, &str); 1] = [
    ("crates/blaze-hvbox", "a Hypervisor.framework sandbox kept out of git and out of the workspace until its owner says (it panicked the Mac's kernel, 2026-11-16)"),
];

/// The directories whose every child with a Cargo.toml is a member of Workspace 1 (`Cargo.toml`)
/// or Workspace 2 (`apps/Cargo.toml`, when present, superseding D223), and the single members.
const MEMBER_PARENTS: [&str; 3] = ["crates", "crates/harness", "tools/astlog"];
const MEMBER_DIRS: [&str; 6] = ["scripts", "scripts-release", "site/renderer/core", "site/renderer/wasm", "site/renderer/snapshot", "site/explore/wasm"];

/// The keys an entry may hold beside `workspace = true`.
const ALLOWED: [&str; 4] = ["workspace", "features", "optional", "default-features"];

/// A member's entries that name a package the root cannot carry under the entry's key, each
/// with why: `(member dir, key, why)`. Their form is `key = { package = "..", path = ".." }`.
const RENAMED: [(&str, &str, &str); 1] = [
    (
        "crates/rustc_lexer",
        "memchr",
        "the code says `memchr::`, and the root's `memchr` is the third-party package vendor forks resolve; it goes when the code names `blaze_memchr`",
    ),
];

/// The descents of `[workspace.dependencies]`'s keys in byte order on 2026-11-20 (none sorted
/// it yet: it grew in the order crates were added). Only goes down; a sort of the table, when
/// no writer is in the root manifest, makes it 0 and then this is 0 for good.
const DESCENTS: usize = 81;

/// The `[package]` keys a member inherits when the root's `[workspace.package]` defines them.
const PACKAGE_KEYS: [&str; 6] = ["edition", "version", "license", "rust-version", "authors", "repository"];

/// What is wrong with a manifest: the file, line, table and entry, and what to write.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum ManifestProblem {
    /// A member's entry not on `workspace = true`.
    NotInherited { at: Place, table: String, key: String, keys: Vec<String>, write: String },
    /// An entry on `workspace = true` with a key beside it that cargo does not take there.
    ExtraKey { at: Place, table: String, key: String, extra: String, write: String },
    /// A member's entry with no entry of its key in its workspace root's `[workspace.dependencies]`.
    NoRootEntry { at: Place, key: String, ws: &'static str },
    /// A directory with a manifest that no workspace's `members` pattern covers.
    NotAMember { dir: String, dual: bool },
    /// A directory that must stay out is a member.
    MustStayOut { dir: String, why: &'static str, ws: &'static str },
    /// A directory listed as a member in both Workspace 1 and Workspace 2.
    InBothWorkspaces { dir: String },
    /// A member with no workspace entry by its path.
    NoEntry { dir: String, package: String, ws: &'static str, rel_path: String },
    /// A workspace entry whose path has no manifest.
    DeadPath { at: Place, key: String, path: String },
    /// A workspace entry whose package is not its directory's.
    WrongName { at: Place, key: String, package: String, found: String },
    /// Two workspace entries for one package.
    TwoEntries { at: Place, package: String, first: usize },
    /// More descents in a workspace's table than `DESCENTS`.
    Unsorted { descents: usize, first: Place, key: String, after: String },
}

impl fmt::Display for ManifestProblem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ManifestProblem::NotInherited { at, table, key, keys, write } => {
                write!(f, "{at}: [{table}] `{key}` has {}, not `workspace = true`: write `{write}`", keys.join(", "))
            }
            ManifestProblem::ExtraKey { at, table, key, extra, write } => {
                write!(f, "{at}: [{table}] `{key}` has `{extra}` beside `workspace = true` (only features, optional, default-features): write `{write}`")
            }
            ManifestProblem::NoRootEntry { at, key, ws } => {
                write!(f, "{at}: `{key}` is in no entry of {ws}'s [workspace.dependencies]: add one there")
            }
            ManifestProblem::NotAMember { dir, dual } => {
                if *dual {
                    write!(f, "{dir}/Cargo.toml is no member of {ROOT}'s or {APPS_ROOT}'s [workspace] (add it to `members`, or to NOT_MEMBERS in scripts/src/bin/thirdparty/manifests.rs with why)")
                } else {
                    write!(f, "{dir}/Cargo.toml is no member of {ROOT}'s [workspace] (add it to `members`, or to NOT_MEMBERS in scripts/src/bin/thirdparty/manifests.rs with why)")
                }
            }
            ManifestProblem::MustStayOut { dir, why, ws } => write!(f, "{dir} is a member of {ws}'s [workspace], and must stay out: {why}"),
            ManifestProblem::InBothWorkspaces { dir } => {
                write!(f, "{dir} is a member of both {ROOT}'s and {APPS_ROOT}'s [workspace]: keep it in exactly one")
            }
            ManifestProblem::NoEntry { dir, package, ws, rel_path } => {
                write!(f, "the member {dir} has no entry in {ws}'s [workspace.dependencies]: add `{package} = {{ path = \"{rel_path}\" }}`")
            }
            ManifestProblem::DeadPath { at, key, path } => write!(f, "{at}: [workspace.dependencies] `{key}`'s path {path:?} has no Cargo.toml"),
            ManifestProblem::WrongName { at, key, package, found } => {
                write!(f, "{at}: [workspace.dependencies] `{key}` names the package `{package}`, and its path's manifest is `{found}`")
            }
            ManifestProblem::TwoEntries { at, package, first } => {
                write!(f, "{at}: a second [workspace.dependencies] entry for the package `{package}` (the first at line {first})")
            }
            ManifestProblem::Unsorted { descents, first, key, after } => write!(
                f,
                "{first}: [workspace.dependencies] has {descents} keys that sort before the one above them, over the {DESCENTS} held (the first new one: `{key}` after `{after}`): put an entry where its name sorts"
            ),
        }
    }
}

/// What the check read: the problems, and per member its counts.
pub(super) struct Shape {
    pub(super) problems: Vec<ManifestProblem>,
    /// Per member's package name: (entries not on `workspace = true`, `[package]` keys and
    /// `[lints]` not inherited).
    pub(super) per_crate: BTreeMap<String, (usize, usize)>,
    pub(super) entries: usize,
    pub(super) root_entries: usize,
    pub(super) descents: usize,
}

/// The line to write for an entry `key` that keeps `features`, `optional` and
/// `default-features`.
fn replacement(key: &str, features: Option<&[String]>, optional: bool, default_features: Option<bool>) -> String {
    let mut parts = vec!["workspace = true".to_owned()];
    if let Some(features) = features {
        let quoted: Vec<String> = features.iter().map(|it| format!("{it:?}")).collect();
        parts.push(format!("features = [{}]", quoted.join(", ")));
    }
    if optional {
        parts.push("optional = true".to_owned());
    }
    if let Some(on) = default_features {
        parts.push(format!("default-features = {on}"));
    }
    match parts.len() {
        1 => format!("{key}.workspace = true"),
        _ => format!("{key} = {{ {} }}", parts.join(", ")),
    }
}

/// The dependency tables of a manifest's `table`, each with its name as written.
fn dep_tables<'d, 't, 'id>(file: &str, table: toml::Node<'d, 't, 'id>) -> Result<Vec<(String, toml::Node<'d, 't, 'id>)>, DepsError> {
    let mut out = Vec::new();
    for (name, _) in DEP_TABLES {
        if let Some(it) = get_table(table, name, file)? {
            out.push((name.to_owned(), it));
        }
    }
    if let Some(targets) = get_table(table, "target", file)? {
        for target in targets.children() {
            for (name, _) in DEP_TABLES {
                if let Some(it) = get_table(target, name, file)? {
                    out.push((format!("target.'{}'.{name}", target.key()), it));
                }
            }
        }
    }
    Ok(out)
}

/// The problems of one member's dependency `value` (key `key`, in `table` of the member `dir`).
fn entry_problems(
    dir: &str,
    file: &str,
    table: &str,
    value: toml::Node<'_, '_, '_>,
    root_keys: &BTreeSet<String>,
    ws_file: &'static str,
    out: &mut Vec<ManifestProblem>,
) -> Result<bool, DepsError> {
    let key = value.key();
    let at = Place { file: file.to_owned(), line: line_of(value) };
    if !value.is_table() {
        let write = replacement(key, None, false, None);
        out.push(ManifestProblem::NotInherited { at, table: table.to_owned(), key: key.to_owned(), keys: vec!["a version".to_owned()], write });
        return Ok(false);
    }
    let features = get_strs(value, "features", file)?.map(|(_, them)| them);
    let optional = get_bool(value, "optional", file)?.unwrap_or(false);
    let default_features = match get_bool(value, "default-features", file)? {
        Some(it) => Some(it),
        None => get_bool(value, "default_features", file)?,
    };
    let write = replacement(key, features.as_deref(), optional, default_features);
    let keys: Vec<String> = value.children().map(|it| it.key().to_owned()).collect();
    if get_bool(value, "workspace", file)? == Some(true) {
        if let Some(extra) = keys.iter().find(|it| !ALLOWED.contains(&it.as_str()) && it.as_str() != "default_features") {
            out.push(ManifestProblem::ExtraKey { at, table: table.to_owned(), key: key.to_owned(), extra: extra.clone(), write });
            return Ok(false);
        }
        if !root_keys.contains(key) {
            out.push(ManifestProblem::NoRootEntry { at, key: key.to_owned(), ws: ws_file });
            return Ok(false);
        }
        return Ok(true);
    }
    let renamed = RENAMED.iter().any(|(d, k, _)| *d == dir && *k == key);
    if renamed && keys.iter().all(|it| it == "package" || it == "path") {
        return Ok(false);
    }
    let named: Vec<String> = keys.iter().filter(|it| !ALLOWED.contains(&it.as_str())).map(|it| format!("`{it}`")).collect();
    out.push(ManifestProblem::NotInherited { at, table: table.to_owned(), key: key.to_owned(), keys: named, write });
    Ok(false)
}

/// The path of `dir` (from the checkout root) written relative to `ws_dir` (`""` or `"apps"`).
fn rel_from_ws(ws_dir: &str, dir: &str) -> String {
    if ws_dir.is_empty() {
        return dir.to_owned();
    }
    let prefix = format!("{ws_dir}/");
    if let Some(sub) = dir.strip_prefix(&prefix) {
        return sub.to_owned();
    }
    let depth = ws_dir.split('/').filter(|it| !it.is_empty()).count();
    let mut out = "../".repeat(depth);
    out.push_str(dir);
    out
}

/// The members' directories of the workspace at `ws_dir`/`ws_file`, normalized from the checkout
/// root (`""` for a root package): `[workspace] members`, each a path or multi-segment `*` glob
/// (every matching directory with a Cargo.toml), less `exclude`.
fn ws_members_of(
    tree: &dyn Tree,
    ws_dir: &str,
    ws_file: &str,
    root: toml::Node<'_, '_, '_>,
    ws: toml::Node<'_, '_, '_>,
) -> Result<BTreeSet<String>, DepsError> {
    let mut excluded: BTreeSet<String> = BTreeSet::new();
    if let Some((line, raw_excluded)) = get_strs(ws, "exclude", ws_file)? {
        let at = Place { file: ws_file.to_owned(), line };
        for entry in raw_excluded {
            let entry = entry.trim_end_matches('/');
            let Some(dir) = join(ws_dir, entry) else {
                return Err(DepsError::Outside { at, path: entry.to_owned() });
            };
            excluded.insert(dir);
        }
    }
    let mut members: BTreeSet<String> = BTreeSet::new();
    if root.get("package").is_some() {
        members.insert(ws_dir.to_owned());
    }
    if let Some((line, patterns)) = get_strs(ws, "members", ws_file)? {
        let at = Place { file: ws_file.to_owned(), line };
        for pattern in patterns {
            let is_glob = pattern.contains(|c: char| matches!(c, '*' | '?' | '[' | ']'));
            for dir in expand_member_pattern(tree, ws_dir, &pattern, &at)? {
                if !is_glob || !excluded.iter().any(|ex| blaze_script::ratchet::glob_matches(ex, &dir)) {
                    members.insert(dir);
                }
            }
        }
    }
    Ok(members)
}

/// Discovers crate directories under `top` (flat or nested grouping directories such as
/// `crates/{blaze,std,apps,poc}/<group>/<name>`). Stops descending once a directory holds a
/// `Cargo.toml` (so embedded test/rung fixtures inside a crate are not treated as workspace
/// members) and skips `vendor`, `target`, `tests`, `benches`, and `examples`.
fn discover_crate_dirs(tree: &dyn Tree, top: &str) -> Result<Vec<String>, DepsError> {
    const SKIP: [&str; 5] = ["vendor", "target", "tests", "benches", "examples"];
    const MAX_DEPTH: usize = 6;
    let mut out = Vec::new();
    let mut stack: Vec<(String, usize)> = vec![(top.to_owned(), 0)];
    while let Some((dir, depth)) = stack.pop() {
        if depth > MAX_DEPTH {
            continue;
        }
        for name in tree.child_dirs(&dir)? {
            if name.starts_with('.') || SKIP.contains(&name.as_str()) {
                continue;
            }
            let child = if dir.is_empty() { name } else { format!("{dir}/{name}") };
            if tree.read(&manifest_path(&child))?.is_some() {
                out.push(child);
            } else {
                stack.push((child, depth + 1));
            }
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

struct WorkspaceShape {
    members: BTreeSet<String>,
    root_entries: usize,
    descents: usize,
}

/// Validates one workspace root (`Cargo.toml` or `apps/Cargo.toml`) and every member it owns.
fn check_workspace(
    tree: &dyn Tree,
    ws_dir: &str,
    ws_file: &'static str,
    text: &str,
    problems: &mut Vec<ManifestProblem>,
    per_crate: &mut BTreeMap<String, (usize, usize)>,
    entries: &mut usize,
) -> Result<WorkspaceShape, DepsError> {
    with_toml(ws_file, text, |doc| {
        let root = doc.root();
        let Some(ws) = get_table(root, "workspace", ws_file)? else {
            let want = if ws_file == ROOT { "a table: the root is no workspace" } else { "a table: apps/Cargo.toml is no workspace" };
            return Err(DepsError::Shape { at: Place { file: ws_file.to_owned(), line: 1 }, key: "workspace".to_owned(), want });
        };
        let members = ws_members_of(tree, ws_dir, ws_file, root, ws)?;
        // The workspace's entries: by key, by normalized path, by package.
        let mut root_keys: BTreeSet<String> = BTreeSet::new();
        let mut by_path: BTreeMap<String, String> = BTreeMap::new();
        let mut by_package: BTreeMap<String, usize> = BTreeMap::new();
        let mut ordered: Vec<(String, usize)> = Vec::new();
        if let Some(deps) = get_table(ws, "dependencies", ws_file)? {
            for value in deps.children() {
                let key = value.key().to_owned();
                let line = line_of(value);
                ordered.push((key.clone(), line));
                root_keys.insert(key.clone());
                let at = Place { file: ws_file.to_owned(), line };
                let package = if value.is_table() { get_str(value, "package", ws_file)?.unwrap_or_else(|| key.clone()) } else { key.clone() };
                if let Some(first) = by_package.get(&package) {
                    problems.push(ManifestProblem::TwoEntries { at: at.clone(), package: package.clone(), first: *first });
                } else {
                    by_package.insert(package.clone(), line);
                }
                let Some(raw_path) = (if value.is_table() { get_str(value, "path", ws_file)? } else { None }) else { continue };
                let raw_path = raw_path.trim_end_matches('/').to_owned();
                let Some(resolved) = join(ws_dir, &raw_path) else {
                    return Err(DepsError::Outside { at, path: raw_path });
                };
                let target_manifest = manifest_path(&resolved);
                let Some(manifest) = tree.read(&target_manifest)? else {
                    problems.push(ManifestProblem::DeadPath { at, key, path: raw_path });
                    continue;
                };
                let name = with_toml(&target_manifest, &manifest, |found| {
                    get_table(found.root(), "package", &target_manifest)?
                        .map(|it| get_str(it, "name", &target_manifest))
                        .transpose()
                        .map(|opt| opt.flatten())
                })?;
                match name {
                    Some(name) if name == package => {}
                    Some(name) => problems.push(ManifestProblem::WrongName { at, key: key.clone(), package: package.clone(), found: name }),
                    None => problems.push(ManifestProblem::WrongName { at, key: key.clone(), package: package.clone(), found: "no package".to_owned() }),
                }
                by_path.insert(resolved, key);
            }
        }
        let descents: Vec<usize> = (1..ordered.len()).filter(|at| ordered[*at].0 < ordered[*at - 1].0).collect();
        if descents.len() > DESCENTS {
            let at = descents[DESCENTS];
            problems.push(ManifestProblem::Unsorted {
                descents: descents.len(),
                first: Place { file: ws_file.to_owned(), line: ordered[at].1 },
                key: ordered[at].0.clone(),
                after: ordered[at - 1].0.clone(),
            });
        }
        // Each member: its workspace entry, its dependency entries, its inherited keys.
        let package_keys: Vec<&str> = match get_table(ws, "package", ws_file)? {
            Some(it) => PACKAGE_KEYS.iter().copied().filter(|key| it.get(key).is_some()).collect(),
            None => Vec::new(),
        };
        for dir in &members {
            let file = manifest_path(dir);
            let Some(text) = tree.read(&file)? else { return Err(DepsError::Missing { path: file, what: "a member's manifest".to_owned() }) };
            with_toml(&file, &text, |doc| {
                let table = doc.root();
                let package = get_table(table, "package", &file)?;
                let name = match package {
                    Some(it) => get_str(it, "name", &file)?.unwrap_or_default(),
                    None => String::new(),
                };
                if dir != ws_dir && !by_path.contains_key(dir) {
                    problems.push(ManifestProblem::NoEntry {
                        dir: dir.clone(),
                        package: name.clone(),
                        ws: ws_file,
                        rel_path: rel_from_ws(ws_dir, dir),
                    });
                }
                let mut off = 0;
                for (table_name, deps) in dep_tables(&file, table)? {
                    for value in deps.children() {
                        *entries += 1;
                        if !entry_problems(dir, &file, &table_name, value, &root_keys, ws_file, problems)? {
                            off += 1;
                        }
                    }
                }
                let mut not_inherited = 0;
                if let Some(package) = package {
                    for key in &package_keys {
                        let inherits = package.get(key).is_some_and(|it| it.is_table() && it.get("workspace").and_then(|w| w.as_bool()) == Some(true));
                        if !inherits {
                            not_inherited += 1;
                        }
                    }
                }
                let lints = get_table(table, "lints", &file)?.and_then(|it| it.get("workspace")).and_then(|it| it.as_bool()) == Some(true);
                if !lints {
                    not_inherited += 1;
                }
                per_crate.insert(name, (off, not_inherited));
                Ok(())
            })?;
        }
        Ok(WorkspaceShape { members, root_entries: ordered.len(), descents: descents.len() })
    })
}

/// The manifests of `tree` checked: Workspace 1 (`Cargo.toml`), Workspace 2 (`apps/Cargo.toml`,
/// when present), and membership coverage across the tree.
pub(super) fn shape(tree: &dyn Tree) -> Result<Shape, DepsError> {
    let Some(root_text) = tree.read(ROOT)? else {
        return Err(DepsError::Missing { path: ROOT.to_owned(), what: "the root manifest".to_owned() });
    };
    let mut problems = Vec::new();
    let mut per_crate = BTreeMap::new();
    let mut entries = 0;
    let w1 = check_workspace(tree, "", ROOT, &root_text, &mut problems, &mut per_crate, &mut entries)?;
    let w2 = match tree.read(APPS_ROOT)? {
        Some(apps_text) => Some(check_workspace(tree, APPS_DIR, APPS_ROOT, &apps_text, &mut problems, &mut per_crate, &mut entries)?),
        None => None,
    };
    if let Some(ref w2) = w2 {
        for dir in w1.members.intersection(&w2.members) {
            problems.push(ManifestProblem::InBothWorkspaces { dir: dir.clone() });
        }
    }
    // The directories that must be members of W1 or W2, and the ones that must stay out.
    // `apps/Cargo.toml` itself is W2's workspace root (never checked as `NotAMember`); child
    // crates under `apps/*` are checked when W2 exists.
    let mut dirs: Vec<String> = Vec::new();
    dirs.extend(discover_crate_dirs(tree, "crates")?);
    for parent in MEMBER_PARENTS {
        if parent == "crates" || parent.starts_with("crates/") {
            continue;
        }
        dirs.extend(tree.manifest_dirs(parent)?);
    }
    if w2.is_some() {
        dirs.extend(tree.manifest_dirs(APPS_DIR)?);
    }
    for dir in MEMBER_DIRS {
        if tree.read(&manifest_path(dir))?.is_some() {
            dirs.push(dir.to_owned());
        }
    }
    dirs.sort();
    dirs.dedup();
    let dual = w2.is_some();
    for dir in &dirs {
        let in_w1 = w1.members.contains(dir);
        let in_w2 = w2.as_ref().is_some_and(|ws| ws.members.contains(dir));
        if let Some((_, why)) = NOT_MEMBERS.iter().find(|(it, _)| *it == dir.as_str()) {
            if in_w1 {
                problems.push(ManifestProblem::MustStayOut { dir: dir.clone(), why: *why, ws: ROOT });
            }
            if in_w2 {
                problems.push(ManifestProblem::MustStayOut { dir: dir.clone(), why: *why, ws: APPS_ROOT });
            }
        } else if !in_w1 && !in_w2 {
            problems.push(ManifestProblem::NotAMember { dir: dir.clone(), dual });
        }
    }
    let root_entries = w1.root_entries + w2.as_ref().map_or(0, |ws| ws.root_entries);
    let descents = w1.descents + w2.as_ref().map_or(0, |ws| ws.descents);
    Ok(Shape { problems, per_crate, entries, root_entries, descents })
}

/// The report: a row a member, then the totals.
pub(super) fn report(shape: &Shape) -> String {
    let mut out = String::from("crate\tnot-workspace\tnot-inherited\n");
    for (name, (off, not_inherited)) in &shape.per_crate {
        out.push_str(&format!("{name}\t{off}\t{not_inherited}\n"));
    }
    let off: usize = shape.per_crate.values().map(|it| it.0).sum();
    let not: usize = shape.per_crate.values().map(|it| it.1).sum();
    let crates_not = shape.per_crate.values().filter(|it| it.1 > 0).count();
    out.push_str(&format!(
        "(all)\t{off}\t{not}\n{} members, {} dependency entries ({off} not on `workspace = true`; {} renames allowed by name); [workspace.dependencies]: {} entries, {} descents; [package] and [lints] not inherited: {not} keys in {crates_not} members (counted, not refused)\n",
        shape.per_crate.len(),
        shape.entries,
        RENAMED.len(),
        shape.root_entries,
        shape.descents
    ));
    out
}

/// The selftest's cases: each form read, each failure refused.
pub(super) fn selftest() {
    let fixture = |files: &[(&str, &str)]| Fixture { files: files.iter().map(|(path, text)| ((*path).to_owned(), (*text).to_owned())).collect() };
    let read = |files: &[(&str, &str)]| shape(&fixture(files)).unwrap_or_else(|e| blaze_script::fail("thirdparty selftest", &format!("the fixture reads: {e}")));
    let root = "[workspace]\nmembers = [\"crates/*\", \"scripts\"]\nexclude = [\"crates/blaze-hvbox\"]\n\n[workspace.package]\nedition = \"2024\"\n\n[workspace.dependencies]\na = { path = \"crates/a\" }\nb = { path = \"crates/b\" }\nscripts = { path = \"scripts\" }\nserde = \"1\"\n";
    let a = "[package]\nname = \"a\"\nedition.workspace = true\n\n[lints]\nworkspace = true\n\n[dependencies]\nb.workspace = true\nserde = { workspace = true, features = [\"derive\"], optional = true }\n\n[dependencies.x]\nworkspace = true\n\n[target.'cfg(unix)'.dev-dependencies]\nb = { workspace = true, default-features = false }\n";
    let b = "[package]\nname = \"b\"\nedition = \"2021\"\n";
    let scripts = "[package]\nname = \"scripts\"\n[lints]\nworkspace = true\n";
    let hv = "[package]\nname = \"blaze-hvbox\"\n";
    let base: Vec<(&str, &str)> = vec![("Cargo.toml", root), ("crates/a/Cargo.toml", a), ("crates/b/Cargo.toml", b), ("scripts/Cargo.toml", scripts), ("crates/blaze-hvbox/Cargo.toml", hv)];
    let with = |path: &str, text: &str| -> Shape {
        let mut files: Vec<(&str, &str)> = base.iter().copied().filter(|(it, _)| *it != path).collect();
        files.push((path, text));
        read(&files)
    };
    let first = |shape: &Shape| shape.problems.first().cloned();
    // `x` has no root entry; with one, the three forms and a target table hold.
    let missing_x = with("Cargo.toml", root);
    expect(matches!(first(&missing_x), Some(ManifestProblem::NoRootEntry { ref key, .. }) if key == "x"), "an entry with no root entry is refused");
    let root_x = root.replace("serde = \"1\"\n", "serde = \"1\"\nx = { path = \"crates/x\" }\n");
    let mut files: Vec<(&str, &str)> = base.iter().copied().filter(|(it, _)| *it != "Cargo.toml").collect();
    files.push(("Cargo.toml", root_x.as_str()));
    files.push(("crates/x/Cargo.toml", "[package]\nname = \"x\"\n"));
    let good = read(&files);
    expect(good.problems.is_empty(), "inline, dotted, sub-table and target forms on `workspace = true` hold");
    expect(good.per_crate.get("b") == Some(&(0, 2)) && good.per_crate.get("a") == Some(&(0, 0)), "a member not inheriting `edition` nor `[lints]` is counted twice, not refused");
    // A path entry: refused with the line to write, features and default-features kept.
    let path = with("crates/a/Cargo.toml", &a.replace("b.workspace = true", "b = { path = \"../b\", features = [\"f\"], default-features = false }"));
    expect(
        path.problems.iter().any(|it| matches!(it, ManifestProblem::NotInherited { at, table, key, write, .. }
            if at.line == 9 && table == "dependencies" && key == "b" && write == "b = { workspace = true, features = [\"f\"], default-features = false }")),
        "a path entry is refused with its replacement",
    );
    let version = with("crates/a/Cargo.toml", &a.replace("b.workspace = true", "b = \"1.0\""));
    expect(version.problems.iter().any(|it| matches!(it, ManifestProblem::NotInherited { write, .. } if write == "b.workspace = true")), "a version string is refused");
    for key in ["git = \"u\"", "branch = \"m\"", "rev = \"r\"", "tag = \"t\"", "registry = \"r\"", "version = \"1\""] {
        let one = with("crates/a/Cargo.toml", &a.replace("b.workspace = true", &format!("b = {{ {key} }}")));
        expect(one.problems.iter().any(|it| matches!(it, ManifestProblem::NotInherited { key, .. } if key == "b")), "each source key is refused");
    }
    let extra = with("crates/a/Cargo.toml", &a.replace("b.workspace = true", "b = { workspace = true, package = \"c\" }"));
    expect(extra.problems.iter().any(|it| matches!(it, ManifestProblem::ExtraKey { extra, .. } if extra == "package")), "`package` beside `workspace = true` is refused");
    let target = with("crates/a/Cargo.toml", &a.replace("b = { workspace = true, default-features = false }", "b = { path = \"../b\" }"));
    expect(target.problems.iter().any(|it| matches!(it, ManifestProblem::NotInherited { table, .. } if table == "target.'cfg(unix)'.dev-dependencies")), "a target table is read");
    // The root: a member with no entry, a dead path, a wrong name, two entries, hvbox in.
    let no_entry = with("Cargo.toml", &root.replace("b = { path = \"crates/b\" }\n", ""));
    expect(no_entry.problems.iter().any(|it| matches!(it, ManifestProblem::NoEntry { dir, .. } if dir == "crates/b")), "a member with no root entry is refused");
    let dead = with("Cargo.toml", &root.replace("serde = \"1\"\n", "serde = \"1\"\nz = { path = \"crates/z\" }\n"));
    expect(dead.problems.iter().any(|it| matches!(it, ManifestProblem::DeadPath { key, .. } if key == "z")), "an entry whose path has no manifest is refused");
    let wrong = with("Cargo.toml", &root.replace("b = { path = \"crates/b\" }", "bee = { path = \"crates/b\" }"));
    expect(wrong.problems.iter().any(|it| matches!(it, ManifestProblem::WrongName { key, .. } if key == "bee")), "an entry not named as its package is refused");
    let two = with("Cargo.toml", &root.replace("serde = \"1\"\n", "serde = \"1\"\nb2 = { package = \"b\", path = \"crates/b\" }\n"));
    expect(two.problems.iter().any(|it| matches!(it, ManifestProblem::TwoEntries { package, .. } if package == "b")), "two entries for one package are refused");
    let hv_in = with("Cargo.toml", &root.replace("exclude = [\"crates/blaze-hvbox\"]", "exclude = []"));
    expect(hv_in.problems.iter().any(|it| matches!(it, ManifestProblem::MustStayOut { dir, .. } if dir == "crates/blaze-hvbox")), "hvbox in the workspace is refused");
    let not_member = with("Cargo.toml", &root.replace("\"crates/*\", ", "\"crates/a\", \"crates/b\", "));
    expect(!not_member.problems.iter().any(|it| matches!(it, ManifestProblem::NotAMember { .. })), "members by name cover their directories");
    let tools = with("tools/astlog/t/Cargo.toml", "[package]\nname = \"t\"\n");
    expect(tools.problems.iter().any(|it| matches!(it, ManifestProblem::NotAMember { dir, dual: false } if dir == "tools/astlog/t")), "a tools/astlog crate outside `members` is refused");
    expect(replacement("k", None, true, None) == "k = { workspace = true, optional = true }", "optional is kept");

    // Dual-workspace (`Cargo.toml` W1 + `apps/Cargo.toml` W2): W1 and W2 each validate their own
    // members against their own `[workspace.dependencies]`, `apps/Cargo.toml` is accepted as W2's
    // workspace root (not `NotAMember`), and W2 crates must stay on `.workspace = true`.
    let w1 = "[workspace]\nmembers = [\"crates/*\", \"scripts\"]\nexclude = [\"crates/blaze-hvbox\", \"crates/ui\", \"crates/harness\", \"apps\"]\n\n[workspace.package]\nedition = \"2024\"\n\n[workspace.dependencies]\na = { path = \"crates/a\" }\nb = { path = \"crates/b\" }\nscripts = { path = \"scripts\" }\nserde = \"1\"\n";
    let w2 = "[workspace]\nmembers = [\"../crates/ui\", \"../crates/harness/h-app\", \"demo\"]\nexclude = [\"../crates/harness\"]\n\n[workspace.package]\nedition = \"2024\"\n\n[workspace.dependencies]\na = { path = \"../crates/a\" }\ndemo = { path = \"demo\" }\nh-app = { path = \"../crates/harness/h-app\" }\nserde = \"1\"\nui = { path = \"../crates/ui\" }\n";
    let w1_a = "[package]\nname = \"a\"\nedition.workspace = true\n\n[lints]\nworkspace = true\n\n[dependencies]\nb.workspace = true\n";
    let w2_ui = "[package]\nname = \"ui\"\nedition.workspace = true\n\n[lints]\nworkspace = true\n\n[dependencies]\na.workspace = true\nserde.workspace = true\n";
    let w2_h = "[package]\nname = \"h-app\"\nedition.workspace = true\n\n[lints]\nworkspace = true\n\n[dependencies]\nui.workspace = true\n";
    let w2_demo = "[package]\nname = \"demo\"\nedition.workspace = true\n\n[lints]\nworkspace = true\n\n[dependencies]\nh-app.workspace = true\n";
    let dual_base: Vec<(&str, &str)> = vec![
        ("Cargo.toml", w1),
        ("apps/Cargo.toml", w2),
        ("crates/a/Cargo.toml", w1_a),
        ("crates/b/Cargo.toml", b),
        ("crates/ui/Cargo.toml", w2_ui),
        ("crates/harness/h-app/Cargo.toml", w2_h),
        ("apps/demo/Cargo.toml", w2_demo),
        ("scripts/Cargo.toml", scripts),
        ("crates/blaze-hvbox/Cargo.toml", hv),
    ];
    let dual_with = |path: &str, text: &str| -> Shape {
        let mut files: Vec<(&str, &str)> = dual_base.iter().copied().filter(|(it, _)| *it != path).collect();
        files.push((path, text));
        read(&files)
    };
    let dual_good = read(&dual_base);
    expect(
        dual_good.problems.is_empty() && dual_good.per_crate.contains_key("ui") && dual_good.per_crate.contains_key("h-app") && dual_good.per_crate.contains_key("demo"),
        &format!("clean dual-workspace passes with W1 + W2 members: {:?}", dual_good.problems),
    );
    // W2 crate using a raw path dep instead of `workspace = true` is refused.
    let w2_raw_path = dual_with("crates/ui/Cargo.toml", &w2_ui.replace("a.workspace = true", "a = { path = \"../a\" }"));
    expect(
        w2_raw_path.problems.iter().any(|it| matches!(it, ManifestProblem::NotInherited { key, write, .. } if key == "a" && write == "a.workspace = true")),
        "W2 crate raw path dep is refused",
    );
    // W2 crate referencing a key only in W1 (`b`) and missing from `apps/Cargo.toml` is refused naming `apps/Cargo.toml`.
    let w2_no_root = dual_with("crates/ui/Cargo.toml", &format!("{w2_ui}b.workspace = true\n"));
    expect(
        w2_no_root.problems.iter().any(|it| matches!(it, ManifestProblem::NoRootEntry { key, ws, .. } if key == "b" && *ws == APPS_ROOT)),
        "W2 crate dep absent from apps/Cargo.toml is refused naming apps/Cargo.toml",
    );
    // W2 member missing from `apps/Cargo.toml` `[workspace.dependencies]` suggests its W2-relative path.
    let w2_no_entry = dual_with("apps/Cargo.toml", &w2.replace("h-app = { path = \"../crates/harness/h-app\" }\n", ""));
    expect(
        w2_no_entry.problems.iter().any(|it| matches!(it, ManifestProblem::NoEntry { dir, ws, rel_path, .. } if dir == "crates/harness/h-app" && *ws == APPS_ROOT && rel_path == "../crates/harness/h-app")),
        "W2 member with no apps/Cargo.toml entry is refused with relative path",
    );
    // Unlisted crate under `apps/` is refused as NotAMember (dual = true).
    let unlisted_app = dual_with("apps/rogue/Cargo.toml", "[package]\nname = \"rogue\"\n");
    expect(
        unlisted_app.problems.iter().any(|it| matches!(it, ManifestProblem::NotAMember { dir, dual: true } if dir == "apps/rogue")),
        "unlisted apps/ child crate is refused",
    );
    // `crates/blaze-hvbox` added to W2 is refused as MustStayOut naming `apps/Cargo.toml`.
    let w2_hv = dual_with("apps/Cargo.toml", &w2.replace("\"demo\"]", "\"demo\", \"../crates/blaze-hvbox\"]"));
    expect(
        w2_hv.problems.iter().any(|it| matches!(it, ManifestProblem::MustStayOut { dir, ws, .. } if dir == "crates/blaze-hvbox" && *ws == APPS_ROOT)),
        "hvbox in W2 is refused",
    );
    // Crate listed in both W1 and W2 is refused as InBothWorkspaces.
    let overlap = dual_with("apps/Cargo.toml", &w2.replace("\"demo\"]", "\"demo\", \"../crates/a\"]"));
    expect(
        overlap.problems.iter().any(|it| matches!(it, ManifestProblem::InBothWorkspaces { dir } if dir == "crates/a")),
        "crate in both W1 and W2 is refused",
    );

    // Multi-segment `*` globs (`crates/blaze/*/*`, `crates/std/*`, `../crates/apps/*/*`) and
    // nested crate discovery work across 3- and 4-level directories.
    let nested_w1 = "[workspace]\nmembers = [\"crates/blaze/*/*\", \"crates/std/*\", \"scripts\"]\n\n[workspace.package]\nedition = \"2024\"\n\n[workspace.dependencies]\nblaze-scope = { path = \"crates/blaze/front/blaze-scope\" }\nblaze-std = { path = \"crates/std/blaze-std\" }\nscripts = { path = \"scripts\" }\n";
    let nested_w2 = "[workspace]\nmembers = [\"../crates/apps/*/*\", \"../crates/poc/*\"]\nexclude = [\"../crates/apps/harness/vendor\"]\n\n[workspace.package]\nedition = \"2024\"\n\n[workspace.dependencies]\nblaze-cad = { path = \"../crates/poc/blaze-cad\" }\nblaze-std = { path = \"../crates/std/blaze-std\" }\nharness = { path = \"../crates/apps/harness/harness\" }\n";
    let nested_files: Vec<(&str, &str)> = vec![
        ("Cargo.toml", nested_w1),
        ("apps/Cargo.toml", nested_w2),
        ("crates/blaze/front/blaze-scope/Cargo.toml", "[package]\nname = \"blaze-scope\"\nedition.workspace = true\n[lints]\nworkspace = true\n[dependencies]\nblaze-std.workspace = true\n"),
        ("crates/std/blaze-std/Cargo.toml", "[package]\nname = \"blaze-std\"\nedition.workspace = true\n[lints]\nworkspace = true\n"),
        ("crates/apps/harness/harness/Cargo.toml", "[package]\nname = \"harness\"\nedition.workspace = true\n[lints]\nworkspace = true\n[dependencies]\nblaze-std.workspace = true\n"),
        ("crates/apps/harness/vendor/ext/Cargo.toml", "[package]\nname = \"ext\"\n"),
        ("crates/poc/blaze-cad/Cargo.toml", "[package]\nname = \"blaze-cad\"\nedition.workspace = true\n[lints]\nworkspace = true\n"),
        ("scripts/Cargo.toml", scripts),
    ];
    let nested_ok = read(&nested_files);
    expect(
        nested_ok.problems.is_empty()
            && nested_ok.per_crate.contains_key("blaze-scope")
            && nested_ok.per_crate.contains_key("blaze-std")
            && nested_ok.per_crate.contains_key("harness")
            && nested_ok.per_crate.contains_key("blaze-cad")
            && !nested_ok.per_crate.contains_key("ext"),
        &format!("nested hierarchical layout with multi-segment globs passes: {:?}", nested_ok.problems),
    );
}
