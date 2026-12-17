//! changed: the packages a change touches and the packages that depend on them, in the order to
//! check them. The port of `harness/v2/changed.py`, deleted once both were run on the same tree
//! and agreed (docs/plan/design/scripts.md, "Ports and their parity"). `DOC` below is what its
//! usage error prints.
//!
//!     blaze run -q -p scripts --bin changed -- '{"base": "origin/main"}'
//!     blaze run -q -p scripts --bin changed -- '{"command":"route","base":"origin/main"}'
//!     blaze run -q -p scripts --bin changed -- selftest
//!
//! Where this differed from the Python: a manifest that is not TOML is refused in blaze-toml's
//! words (its path, line, column and what), not tomllib's.

#![forbid(unsafe_code)]

/// What the usage error prints: harness/v2/changed.py's docstring, with this script's commands.
const DOC: &str = r#"changed: the packages a change touches and the packages that depend on them, in the order
to check them: what `blaze check -p ...` takes to check a change in minutes, not the workspace
in an hour.

    blaze run -q -p scripts --bin changed -- '{"base": "origin/main"}'
    blaze run -q -p scripts --bin changed -- '{"base": "HEAD~3", "print": "args", "dependents": false}'
    blaze run -q -p scripts --bin changed -- '{"files_stdin": true, "print": "github-output", "threshold_pct": 50}'
    blaze run -q -p scripts --bin changed -- selftest

The rule it serves: code is checked as it is written, a commit at a time, on the packages it
touched (docs/contributing.md, "Checking a change fast"); thousands of lines nobody compiled are
found out by an hour-long build, one error at a time (2026-11-10: a shadowed binding, then a
struct named like its crate).

The input is one JSON object:

    command      `affected` (default) or `route` to print a verification plan as JSON
    run          execute the route in parallel groups, logging to stderr (false)
    stage1_exe   absolute path to a pinned Stage-1 compiler for the route (empty)
    base         the ref the change is measured from: every file that differs between its merge
                 base with HEAD and the working tree (committed or not, untracked too) is the change
                 (empty; provide base, files_stdin, or force_full)
    direct       measure from `base` itself, not from its merge base with HEAD: for a shallow
                 checkout, which has no merge base to find (false)
    root         the checkout (".")
    dependents   also the workspace packages that depend on a changed one, through any number of
                 normal, build or dev dependencies (true)
    print        `json` (the default): one object, `{"changed", "dependents", "order", "all",
                 "why_all", "args", "elsewhere"}`; `packages`: `order`, a name a line; `args`:
                 `-p <name>` for each of `order` on one line, or `--workspace` when `all`;
                 `github-output`: CI selection as seven key=value lines, in order: mode, reason,
                 args, packages, direct, affected_count, total_count
    files_stdin  read sorted, unique changed paths from stdin instead of git (false);
                 accepts NUL-delimited paths or trimmed newline-delimited paths
    threshold_pct  CI promotes to full above this percentage, an integer in 0..=100 (25)
    force_full   CI full-selection reason; when nonempty, read neither git nor stdin (empty)

`changed` is the packages a changed file is in (the member directory that holds it), `dependents`
those that depend on one, and `order` both with every package after the packages it depends on
(normal and build dependencies; a dev-dependency orders nothing, as cargo lets those cycle), so
the first error is the earliest cause. A file that every package's build reads (`EVERYTHING`: the
root manifest, the lock file, the lints' and the formatter's configuration, the pinned toolchain)
makes it all of them: `all` is true and `why_all` names the file. `elsewhere` counts the changed
files in no package (docs, harness scripts, workflows).

The root manifest's package is a member at `.` unless excluded; a deeper member owns its files.
Only CI filters root-owned documentation and repository metadata (keeping documentation whose
basename occurs in a Rust file under root src/). CI triggers on Cargo.toml, Cargo.lock,
.rustfmt.toml, rust-toolchain, rust-toolchain.toml, .github/blaze-cli-version,
.github/workflows/blaze.yaml, scripts/src/bin/{changed.rs,thirdparty/checkout.rs}, and paths under pins/, .cargo/,
library/, vendor/, or .github/actions/blaze/. An override or trigger selects full; otherwise
all members or more than threshold_pct selects full, a positive count at or below it selects
scoped, and zero selects none. CI packages are in dependency order and direct lists the owners;
counts and packages describe the measured change even for full mode. Only scoped emits -p
arguments; full and none emit empty args. An override measures an empty file list. CR and LF
in the reason become spaces so the output always has exactly seven lines.

A `print` of `args` that would name no package prints nothing and exits 0: there is nothing to
check. A base that is no ref, or a checkout that is no workspace, stops naming it.
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    io::Read,
    path::Path,
};

use blaze_own::Int;
use blaze_script::{
    TempDir, fail,
    input::{self, Fields, Input, InputError},
    json,
    os_error,
    pyfmt::{repr_str, repr_strs},
    pyjson::dumps_indent,
    pypath::{fnmatch, glob, join, normpath, relpath},
    run,
    toml::{Table, Value as Toml},
};

#[path = "thirdparty/checkout.rs"]
mod checkout;
use checkout::git;

const SCRIPT: &str = "changed";
const SELECTOR: [&str; 2] = ["scripts/src/bin/changed.rs", "scripts/src/bin/thirdparty/checkout.rs"];
/// What every package's check reads besides its own files.
const EVERYTHING: [&str; 5] = ["Cargo.toml", "Cargo.lock", ".rustfmt.toml", "pins/", ".cargo/"];
const TABLES: [&str; 3] = ["dependencies", "build-dependencies", "dev-dependencies"];

struct Args {
    command: String,
    run: bool,
    stage1_exe: String,
    base: String,
    direct: bool,
    root: String,
    dependents: bool,
    print: String,
    files_stdin: bool,
    threshold_pct: i64,
    force_full: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &[
        "base", "direct", "root", "dependents", "print", "files_stdin", "threshold_pct", "force_full",
        "command", "run", "stage1_exe",
    ];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        let args = Args {
            command: f.one_of("command", &["affected", "route"], Some("affected"))?,
            run: f.bool("run", Some(false))?,
            stage1_exe: f.str("stage1_exe", Some(""))?,
            base: f.str("base", Some(""))?,
            direct: f.bool("direct", Some(false))?,
            root: f.str("root", Some("."))?,
            dependents: f.bool("dependents", Some(true))?,
            print: f.one_of("print", &["json", "packages", "args", "github-output"], Some("json"))?,
            files_stdin: f.bool("files_stdin", Some(false))?,
            threshold_pct: f.int("threshold_pct", Some(25))?,
            force_full: f.str("force_full", Some(""))?,
        };
        if !(0..=100).contains(&args.threshold_pct) {
            return Err(InputError(format!("{} must be in 0..=100", f.at("threshold_pct"))));
        }
        Ok(args)
    }
}

/// A workspace member: its name, its directory from the root (`/` between parts), and the
/// members it depends on, the dev-dependencies apart.
#[derive(Debug, Clone)]
struct Package {
    name: String,
    dir: String,
    needs: BTreeSet<String>,
    dev_needs: BTreeSet<String>,
}

/// Every dependency table of a manifest with its kind: its own and each `[target.*]`'s.
fn tables(manifest: &Table) -> Vec<(&'static str, &Table)> {
    let mut holders = vec![manifest];
    if let Some(Toml::Map(targets)) = manifest.get("target") {
        holders.extend(targets.iter().map(|(_, it)| it).filter_map(Toml::as_map));
    }
    let mut out = Vec::new();
    for holder in holders {
        for kind in TABLES {
            if let Some(Toml::Map(table)) = holder.get(kind) {
                out.push((kind, table));
            }
        }
    }
    out
}

fn read_toml(path: &Path) -> Result<Table, String> {
    let shown = path.display().to_string();
    let text = std::fs::read_to_string(path).map_err(|e| os_error(&e, &shown))?;
    blaze_script::toml::parse(&text).map_err(|e| format!("{shown}: {}", e.display(&text)))
}

fn strs<'a>(ws: &'a Table, key: &str) -> Result<Vec<&'a str>, String> {
    let Some(value) = ws.get(key) else { return Ok(Vec::new()) };
    let invalid = || format!("Cargo.toml workspace.{key} must be an array of strings");
    value.as_list().ok_or_else(invalid)?.iter().map(|item| item.as_str().ok_or_else(invalid)).collect()
}

/// The member the dependency `key = spec` of the member in `directory` is, if it is one.
fn member<'f>(
    found: &'f BTreeMap<String, (String, Table)>,
    shared: Option<&Table>,
    directory: &str,
    key: &str,
    spec: Option<&Toml>,
) -> Option<&'f str> {
    let spec = spec?.as_map()?;
    let (spec, directory) = if spec.get("workspace").and_then(Toml::as_bool) == Some(true) {
        (shared?.get(key)?.as_map()?, "")
    } else {
        (spec, directory)
    };
    let path = spec.get("path")?.as_str()?;
    let rel = normpath(&join(directory, path));
    found.get(&rel).map(|(name, _)| name.as_str())
}

/// The workspace's members (the root manifest's `members` less its `exclude`), each with the
/// members it depends on: by a `path`, or by `workspace = true` through the root's
/// `[workspace.dependencies]` entry of that name.
fn workspace(root: &Path) -> Result<Vec<Package>, String> {
    let canonical_root = root.canonicalize().map_err(|e| format!("{}: {e}", root.display()))?;
    let top = read_toml(&root.join("Cargo.toml"))?;
    let root_name = top.get("package").and_then(|it| it.get("name")).and_then(Toml::as_str);
    let ws = top.get("workspace").and_then(Toml::as_map)
        .filter(|ws| !ws.is_empty() || root_name.is_some())
        .ok_or_else(|| format!("{} has no [workspace]", root.join("Cargo.toml").display()))?;
    let root_s = root.to_str().ok_or_else(|| format!("workspace path is not UTF-8: {root:?}"))?;
    let excluded: BTreeSet<String> = strs(ws, "exclude")?.into_iter().map(normpath).collect();
    let mut found = BTreeMap::new();
    if let Some(name) = root_name.filter(|_| !excluded.contains(".")) {
        found.insert(".".to_owned(), (name.to_owned(), top.clone()));
    }
    for pattern in strs(ws, "members")? {
        if Path::new(&normpath(pattern)).components().any(|part| !matches!(part, std::path::Component::Normal(_) | std::path::Component::CurDir)) {
            return Err(format!("workspace member pattern {pattern:?} must stay under {root_s}"));
        }
        let mut paths = glob(&join(&root_s, pattern));
        if paths.is_empty() {
            return Err(format!("no visible workspace members matching {pattern:?} under {root_s}"));
        }
        paths.sort();
        for path in paths {
            let rel = normpath(&relpath(&path, &root_s));
            let manifest = Path::new(&path).join("Cargo.toml");
            if excluded.contains(&rel) {
                continue;
            }
            if pattern.contains(['*', '?', '[']) {
                match manifest.metadata() {
                    Err(e) if matches!(e.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory) => continue,
                    Err(e) => return Err(format!("{}: {e}", manifest.display())),
                    Ok(_) => {}
                }
            }
            let resolved = manifest.canonicalize().map_err(|e| format!("{}: {e}", manifest.display()))?;
            if !resolved.starts_with(&canonical_root) {
                return Err(format!("{} resolves outside the workspace to {}", manifest.display(), resolved.display()));
            }
            let toml = read_toml(&resolved)?;
            let name = toml.get("package").and_then(|it| it.get("name")).and_then(Toml::as_str).map(str::to_owned);
            if let Some(name) = name {
                found.insert(rel, (name, toml));
            }
        }
    }
    let shared = ws.get("dependencies").and_then(Toml::as_map);
    let mut out: Vec<Package> = Vec::new();
    let mut names = BTreeSet::new();
    for (directory, (name, toml)) in &found {
        if name.is_empty() || name.starts_with('-') || name.chars().any(|c| !c.is_alphanumeric() && c != '-' && c != '_') {
            return Err(format!("invalid package name {name:?} in {directory}/Cargo.toml"));
        }
        if !names.insert(name.as_str()) {
            return Err(format!("duplicate workspace package {name:?} in {directory}/Cargo.toml"));
        }
        let (mut needs, mut dev) = (BTreeSet::new(), BTreeSet::new());
        for (kind, table) in tables(toml) {
            for (key, spec) in table.iter() {
                if let Some(it) = member(&found, shared, directory, key, Some(spec)).filter(|it| *it != name.as_str())
                {
                    let into = if kind == "dev-dependencies" { &mut dev } else { &mut needs };
                    into.insert(it.to_owned());
                }
            }
        }
        let dev_needs = dev.difference(&needs).cloned().collect();
        out.push(Package { name: name.clone(), dir: directory.clone(), needs, dev_needs });
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(out)
}

/// The package whose directory holds `file` (the deepest, where one is inside another).
fn owner<'p>(packages: &'p [Package], file: &str) -> Option<&'p str> {
    owning_package(packages, file).map(|it| it.name.as_str())
}

fn owning_package<'p>(packages: &'p [Package], file: &str) -> Option<&'p Package> {
    let mut best: Option<&Package> = None;
    for it in packages {
        if (it.dir == "." || file == it.dir || file.strip_prefix(it.dir.as_str()).is_some_and(|tail| tail.starts_with('/')))
            && best.map_or(true, |b| b.dir == "." || (it.dir != "." && it.dir.len() > b.dir.len()))
        {
            best = Some(it);
        }
    }
    best
}

fn everything(file: &str) -> bool {
    EVERYTHING.iter().any(|it| if it.ends_with('/') { file.starts_with(it) } else { file == *it })
}

/// `chosen` with each package after those of `chosen` it needs (dev-dependencies order
/// nothing); among packages free to go, by name. A cycle of normal dependencies is refused.
fn ordered(packages: &[Package], chosen: &BTreeSet<String>) -> Result<Vec<String>, String> {
    let mut remaining = BTreeMap::new();
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut free = BTreeSet::new();
    for package in packages.iter().filter(|p| chosen.contains(&p.name)) {
        let name = package.name.as_str();
        let mut count = 0usize;
        for dep in package.needs.iter().filter(|dep| chosen.contains(*dep)) {
            users.entry(dep.as_str()).or_default().push(name);
            count += 1;
        }
        if count == 0 {
            free.insert(name);
        } else {
            remaining.insert(name, count);
        }
    }
    let mut out = Vec::new();
    while !free.is_empty() {
        for name in std::mem::take(&mut free) {
            out.push(name.to_owned());
            for user in users.remove(name).unwrap_or_default() {
                let count = remaining.get_mut(user).ok_or_else(|| format!("invalid dependency count for {user}"))?;
                *count = count.checked_sub(1).ok_or_else(|| format!("dependency count underflow for {user}"))?;
                if *count == 0 {
                    remaining.remove(user);
                    free.insert(user);
                }
            }
        }
    }
    if !remaining.is_empty() {
        let names: Vec<&str> = remaining.keys().copied().collect();
        return Err(format!("the packages {} depend on each other in a cycle", names.join(", ")));
    }
    Ok(out)
}

#[derive(Debug, Clone)]
struct Found {
    changed: Vec<String>,
    dependents: Vec<String>,
    order: Vec<String>,
    all: bool,
    why_all: String,
    elsewhere: usize,
}

impl Found {
    fn args(&self) -> Vec<String> {
        if self.all {
            vec!["--workspace".to_owned()]
        } else {
            self.order.iter().flat_map(|name| ["-p".to_owned(), name.clone()]).collect()
        }
    }

    /// The dataclass's `repr`, as the selftest's messages print it.
    fn repr(&self) -> String {
        format!(
            "Found(changed={}, dependents={}, order={}, all={}, why_all={}, elsewhere={})",
            repr_strs(&self.changed),
            repr_strs(&self.dependents),
            repr_strs(&self.order),
            if self.all { "True" } else { "False" },
            repr_str(&self.why_all),
            self.elsewhere
        )
    }
}

/// What the change of `files` (paths from the root, `/` between parts) asks to be checked.
fn affected(packages: &[Package], files: &[&str], dependents: bool) -> Result<Found, String> {
    let whole = files.iter().find(|file| everything(file)).copied().unwrap_or("");
    affected_with_whole(packages, files, dependents, whole)
}

fn affected_with_whole(packages: &[Package], files: &[&str], dependents: bool, whole: &str) -> Result<Found, String> {
    let names: BTreeSet<String> = packages.iter().map(|it| it.name.clone()).collect();
    let owners: Vec<Option<&str>> = files.iter().map(|file| owner(packages, file)).collect();
    let changed: BTreeSet<String> =
        if whole.is_empty() { owners.iter().flatten().map(|it| (*it).to_owned()).collect() } else { names };
    let mut reached = changed.clone();
    if dependents {
        let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for package in packages {
            for dep in package.needs.iter().chain(&package.dev_needs) {
                users.entry(dep.as_str()).or_default().push(package.name.as_str());
            }
        }
        let mut work: Vec<&str> = changed.iter().map(String::as_str).collect();
        while let Some(name) = work.pop() {
            for user in users.remove(name).unwrap_or_default() {
                if reached.insert(user.to_owned()) {
                    work.push(user);
                }
            }
        }
    }
    let order = ordered(packages, &reached)?;
    Ok(Found {
        changed: changed.iter().cloned().collect(),
        dependents: reached.difference(&changed).cloned().collect(),
        order,
        all: !whole.is_empty(),
        why_all: whole.to_owned(),
        elsewhere: owners.iter().zip(files).filter(|(it, file)| it.is_none() && !everything(file)).count(),
    })
}

/// Every file that differs between the merge base of `base` and HEAD (with `direct`, `base`
/// itself) and the working tree, the untracked ones too.
fn changed_files(root: &Path, base: &str, direct: bool) -> Result<Vec<String>, String> {
    let fork = if direct {
        base.to_owned()
    } else {
        git(root, &["merge-base", base, "HEAD"])?
    };
    let differing = git(root, &["diff", "--no-ext-diff", "--relative", "--no-renames", "--name-only", "-z", fork.trim(), "--"])?;
    let untracked = git(root, &["ls-files", "--others", "--exclude-standard", "-z"])?;
    let all: BTreeSet<&str> = differing.split('\0').chain(untracked.split('\0')).filter(|it| !it.is_empty()).collect();
    Ok(all.into_iter().map(str::to_owned).collect())
}

fn normalized_files(files: impl IntoIterator<Item = String>) -> Vec<String> {
    files
        .into_iter()
        .map(|file| normpath(&file))
        .filter(|file| file != ".")
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

fn input_files(root: &Path, args: &Args) -> Result<Vec<String>, String> {
    let files = if !args.force_full.is_empty() {
        Vec::new()
    } else if args.files_stdin {
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).map_err(|e| format!("reading changed files from stdin: {e}"))?;
        if text.contains('\0') {
            text.split_terminator('\0').map(str::to_owned).collect()
        } else {
            text.lines().map(|line| line.trim().to_owned()).collect()
        }
    } else {
        changed_files(root, &args.base, args.direct)?
    };
    let files = normalized_files(files);
    for file in &files {
        if Path::new(file).components().any(|part| !matches!(part, std::path::Component::Normal(_))) {
            return Err(format!("expected a checkout-relative changed path, got {file:?}"));
        }
    }
    Ok(files)
}

/// A CI trigger changes selection, not the measured owners or reverse-dependency closure.
fn ci_trigger(file: &str) -> Option<String> {
    const EXACT: [&str; 7] = [
        "Cargo.toml", "Cargo.lock", ".rustfmt.toml", "rust-toolchain", "rust-toolchain.toml",
        ".github/blaze-cli-version", ".github/workflows/blaze.yaml",
    ];
    const PREFIXES: [&str; 5] = ["pins/", ".cargo/", "library/", "vendor/", ".github/actions/blaze/"];
    if EXACT.contains(&file) || SELECTOR.contains(&file) {
        Some(format!("core/manifest file changed: {file}"))
    } else if PREFIXES.iter().any(|prefix| file.starts_with(prefix)) {
        Some(format!("core/manifest path changed: {file}"))
    } else {
        None
    }
}

/// Only Rust files under the root src/ can retain documentation by basename.
fn rust_mentions(dir: &Path, basename: &str) -> Result<bool, String> {
    let mut dirs = vec![dir.to_owned()];
    while let Some(dir) = dirs.pop() {
        let entries = match std::fs::read_dir(&dir) {
            Ok(entries) => entries,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("{}: {e}", dir.display())),
        };
        for entry in entries {
            let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = entry.path();
            let kind = entry.file_type().map_err(|e| format!("{}: {e}", path.display()))?;
            if kind.is_dir() {
                dirs.push(path);
            } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
                let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                if text.contains(basename) {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

fn is_root_non_code_file(rel: &str, root: &Path) -> Result<bool, String> {
    const PATTERNS: &[&str] = &[
        "docs/*", "doc/*", ".github/ISSUE_TEMPLATE/*", ".github/PULL_REQUEST_TEMPLATE*",
        ".github/FUNDING.yml", ".github/CODEOWNERS", ".github/dependabot.yml", ".github/SECURITY.md",
        ".github/CONTRIBUTING.md", ".vscode/*", ".idea/*", "LICENSE", "LICENSE-*", "LICENSE.*",
        "COPYING", "COPYING.*", "NOTICE", "AUTHORS", "CHANGELOG", "CHANGELOG.*", "CONTRIBUTING",
        "CONTRIBUTING.*", "CODE_OF_CONDUCT", "CODE_OF_CONDUCT.*", "SECURITY", "SECURITY.*",
        ".gitignore", ".gitattributes", ".editorconfig", ".prettierrc*", ".markdownlint*",
        ".yamllint*", "cliff.toml", "typos.toml",
    ];
    let documentation = [".md", ".markdown", ".rst", ".adoc"].into_iter().any(|ext| rel.ends_with(ext));
    Ok((documentation || PATTERNS.iter().any(|pattern| fnmatch(rel, pattern)))
        && !rust_mentions(&root.join("src"), rel.rsplit('/').next().unwrap_or(rel))?)
}

/// The shell selector's seven CI output rows, with ordinary affected counts even when full.
fn ci_output(root: &Path, packages: &[Package], files: &[&str], args: &Args) -> Result<String, String> {
    let files = if args.force_full.is_empty() { files } else { &[] };
    let trigger = files.iter().find_map(|file| ci_trigger(file));
    let mut code = Vec::new();
    for file in files {
        if owning_package(packages, file).is_some_and(|package| package.dir == ".") && is_root_non_code_file(file, root)? {
            continue;
        }
        code.push(*file);
    }
    let found = affected_with_whole(packages, &code, args.dependents, "")?;
    let count = found.order.len();
    let total = packages.len();
    let threshold = u128::try_from(args.threshold_pct).map_err(|e| format!("negative threshold_pct {}: {e}", args.threshold_pct))?;
    let (mode, reason) = if !args.force_full.is_empty() {
        ("full", args.force_full.clone())
    } else if let Some(reason) = trigger {
        ("full", reason)
    } else if count == 0 {
        ("none", format!("0/{total} workspace crates affected"))
    } else if total <= 1 || count >= total {
        ("full", format!("{count}/{total} workspace crates affected (all members)"))
    } else if count.widen_to::<u128>() * 100 > total.widen_to::<u128>() * threshold {
        ("full", format!("{count}/{total} workspace crates affected (>{}% threshold)", args.threshold_pct))
    } else {
        ("scoped", format!("{count}/{total} workspace crates affected (<={}% threshold)", args.threshold_pct))
    };
    let selected_args = if mode == "scoped" {
        found.args().join(" ")
    } else {
        String::new()
    };
    Ok(format!(
        "mode={mode}\nreason={}\nargs={selected_args}\npackages={}\ndirect={}\naffected_count={count}\ntotal_count={total}\n",
        reason.replace(['\r', '\n'], " "), found.order.join(" "), found.changed.join(" ")
    ))
}

struct OracleStep {
    id: String,
    kind: &'static str,
    parallel_group: usize,
    argv: Vec<String>,
    why: &'static str,
    est_secs: usize,
}

struct RoutePlan {
    found: Found,
    rust_files: Vec<String>,
    steps: Vec<OracleStep>,
}

const CANARY_CRATES: &[&str] = &[
    "blaze-air", "blaze-regex-dfa",
    "blaze-ladder", "blaze-typeck", "blaze-borrow", "blaze-lir", "blaze-emit", "blaze-build",
    "blaze-zir", "blaze-scope", "blaze-ty", "blaze-solve", "blaze-consteval", "blaze-own",
];

fn route(packages: &[Package], files: &[&str], args: &Args) -> Result<RoutePlan, String> {
    let found = if args.force_full.is_empty() {
        affected(packages, files, args.dependents)?
    } else {
        affected_with_whole(packages, &[], args.dependents, &args.force_full)?
    };
    let mut rust_files = Vec::new();
    let mut dirs = BTreeSet::new();
    for &file in files {
        if !file.ends_with(".rs") {
            continue;
        }
        if let Some(pkg) = owning_package(packages, file) {
            rust_files.push(file.to_owned());
            if pkg.name != "scripts" || pkg.dir.starts_with("crates/") {
                dirs.insert(pkg.dir.as_str());
            }
        }
    }
    let mut steps = Vec::new();
    if !dirs.is_empty() {
        let base = if args.base.is_empty() { "HEAD" } else { &args.base };
        // Make recursively expands command-line variables even when the shell quotes them.
        if [base, args.stage1_exe.as_str()].iter().chain(dirs.iter()).any(|value| {
            value.starts_with('-') || value.chars().any(|c| !c.is_alphanumeric() && !"/._-+@:".contains(c))
        })
        {
            return Err("unsafe make assignment in base, stage1_exe or package directory".to_owned());
        }
        let context = if found.changed == ["blaze-bootstrap"] { "blaze-bootstrap" } else { "blaze-cli" };
        let mut argv = Vec::from(["make", "-C", "tools/mblaze", "stage1-check-changes"].map(str::to_owned));
        argv.push(format!("BASE={base}"));
        argv.push(format!("ITEM_CONTEXT={context}"));
        if let Some(dir) = dirs.first().filter(|_| dirs.len() == 1) {
            argv.push(format!("PATH_FILTER={dir}"));
        }
        if !args.stage1_exe.is_empty() {
            argv.push(format!("STAGE1_EXE={}", args.stage1_exe));
        }
        steps.push(OracleStep {
            id: "stage1-check-changes".into(),
            kind: "stage1-check-changes",
            parallel_group: 0,
            argv,
            why: "--check-changes checks only touched items and exits before AOT emit in < 15s.",
            est_secs: 15,
        });
    }
    if !found.order.is_empty() {
        let mut argv = Vec::from(["blaze", "check", "--driver=ready"].map(str::to_owned));
        if found.all || found.changed.is_empty() {
            argv.extend(found.args());
        } else {
            argv.extend(found.changed.iter().flat_map(|name| ["-p".to_owned(), name.clone()]));
        }
        steps.push(OracleStep {
            id: "ready-check".into(),
            kind: "ready-check",
            parallel_group: 1,
            argv,
            why: "--driver=ready fails fast if the incremental cache is refused instead of silently starting a 25-minute cold check.",
            est_secs: 20,
        });
    }
    // Whole-workspace inputs mark every member changed. Bound only that fan-out.
    // `scripts` is binary-only (no `src/lib.rs`) and runs its own `selftest` step instead.
    let limit = if found.all { 4 } else { found.changed.len() };
    for name in found
        .order
        .iter()
        .filter(|name| name.as_str() != "scripts" && found.changed.binary_search(name).is_ok())
        .take(limit)
    {
        steps.push(OracleStep {
            id: format!("unit-test:{name}"),
            kind: "unit-test",
            parallel_group: 2,
            argv: ["blaze", "test", "-p", name.as_str(), "--lib"].map(str::to_owned).into(),
            why: "Run library tests for the changed package.",
            est_secs: 25,
        });
    }
    if found.all || found.order.iter().any(|name| CANARY_CRATES.contains(&name.as_str())) {
        steps.push(OracleStep {
            id: "canary-ladder".into(),
            kind: "canary-ladder",
            parallel_group: 2,
            argv: ["blaze", "test", "-p", "blaze-ladder", "--test", "canary_ladder"].map(str::to_owned).into(),
            why: "Exercise the compiler ladder across affected semantics and code generation.",
            est_secs: 10,
        });
    }
    if files.iter().any(|file| SELECTOR.contains(file)) {
        steps.push(OracleStep {
            id: "script-selftest".into(),
            kind: "script-selftest",
            parallel_group: 2,
            argv: ["blaze", "run", "-q", "-p", "scripts", "--bin", "changed", "--", "selftest"].map(str::to_owned).into(),
            why: "Check the changed package selector and route planner offline.",
            est_secs: 5,
        });
    }
    Ok(RoutePlan { found, rust_files, steps })
}

impl RoutePlan {
    fn groups(&self) -> impl Iterator<Item = &[OracleStep]> {
        let mut remaining = self.steps.as_slice();
        std::iter::from_fn(move || {
            let group = remaining.first()?.parallel_group;
            let len = remaining.iter().take_while(|step| step.parallel_group == group).count();
            let (batch, rest) = remaining.split_at(len);
            remaining = rest;
            Some(batch)
        })
    }

    fn shown(&self, base: &str) -> String {
        let found = &self.found;
        let secs = self.groups().filter_map(|g| g.iter().map(|s| s.est_secs).max()).fold(0usize, usize::saturating_add);
        let steps = json::list(self.steps.iter().map(|s| json!({
            "id": s.id,
            "kind": s.kind,
            "parallel_group": s.parallel_group,
            "argv": s.argv,
            "why": s.why,
            "est_secs": s.est_secs,
        })));
        let value = json!({
            "command": "route",
            "base": base,
            "changed": found.changed,
            "dependents": found.dependents,
            "order": found.order,
            "all": found.all,
            "why_all": found.why_all,
            "elsewhere": found.elsewhere,
            "rust_files": self.rust_files,
            "est_parallel_secs": secs,
            "steps": steps,
        });
        dumps_indent(&value, 1)
    }

    fn execute(&self, root: &Path) -> Result<(), String> {
        for group in self.groups() {
            std::thread::scope(|scope| {
                let mut jobs = Vec::new();
                let mut result = Ok(());
                for step in group {
                    eprintln!("[group {}] {} starting", step.parallel_group, step.id);
                    match std::thread::Builder::new().spawn_scoped(scope, move || {
                        let argv: Vec<_> = step.argv.iter().map(String::as_str).collect();
                        let ran = run(&argv, root).map_err(|e| format!("{}: {e}", step.id))?;
                        eprint!("{}{}", ran.out(), ran.err());
                        if ran.status != 0 {
                            return Err(format!("{} exited {}", step.id, ran.status));
                        }
                        eprintln!("{} passed", step.id);
                        Ok(())
                    }) {
                        Ok(job) => jobs.push((&step.id, job)),
                        Err(error) => {
                            result = Err(format!("starting {}: {error}", step.id));
                            break;
                        }
                    }
                }
                // Join every job even after an error so scope cannot rethrow a later panic.
                for (id, job) in jobs {
                    let outcome = job.join().unwrap_or_else(|_| Err(format!("{id}: route worker panicked")));
                    result = result.and(outcome);
                }
                result
            })?;
        }
        Ok(())
    }
}

fn main_with(mut args: Args) {
    if args.base.is_empty() && !args.files_stdin && args.force_full.is_empty() {
        fail(SCRIPT, "provide `base`, `files_stdin: true`, or `force_full`");
    }
    let compare = args.force_full.is_empty() && !args.files_stdin;
    let (root, base) = checkout::resolve(SCRIPT, &args.root, compare.then_some(args.base.as_str()));
    if let Some(base) = base {
        args.base = base;
    }
    let args = &args;
    let packages = workspace(&root).unwrap_or_else(|e| fail(SCRIPT, &e));
    let files = input_files(&root, args).unwrap_or_else(|e| fail(SCRIPT, &e));
    let files: Vec<&str> = files.iter().map(String::as_str).collect();
    if args.command == "route" {
        let plan = route(&packages, &files, args).unwrap_or_else(|e| fail(SCRIPT, &e));
        println!("{}", plan.shown(&args.base));
        if args.run {
            plan.execute(&root).unwrap_or_else(|e| fail(SCRIPT, &e));
        }
        return;
    }
    if args.print == "github-output" {
        print!("{}", ci_output(&root, &packages, &files, args).unwrap_or_else(|e| fail(SCRIPT, &e)));
        return;
    }
    let found = if args.force_full.is_empty() {
        affected(&packages, &files, args.dependents)
    } else {
        affected_with_whole(&packages, &[], args.dependents, &args.force_full)
    }.unwrap_or_else(|e| fail(SCRIPT, &e));
    match args.print.as_str() {
        "packages" => {
            for name in &found.order {
                println!("{name}");
            }
        }
        "args" => {
            if !found.args().is_empty() {
                println!("{}", found.args().join(" "));
            }
        }
        _ => println!("{}", shown(&found)),
    }
}

/// `found` as the JSON `changed.py` printed: Python's `json.dumps(indent=1)` (no float in it).
fn shown(found: &Found) -> String {
    let value = json!({
        "changed": found.changed,
        "dependents": found.dependents,
        "order": found.order,
        "all": found.all,
        "why_all": found.why_all,
        "args": found.args(),
        "elsewhere": found.elsewhere,
    });
    dumps_indent(&value, 1)
}

// The self-test: a workspace written to a temporary directory; no git, no blaze.

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

fn affected_or_fail(packages: &[Package], files: &[&str], dependents: bool) -> Found {
    affected(packages, files, dependents).unwrap_or_else(|e| fail(SCRIPT, &e))
}

fn selftest_ci(packages: &[Package]) -> Result<(), String> {
    let mut args: Args = input::read(r#"{"files_stdin": true, "print": "github-output", "threshold_pct": 50}"#)
        .and_then(|it| input::of(&it, ""))
        .map_err(|e| e.0)?;
    let root = Path::new(".");
    let scoped = ci_output(root, packages, &["crates/lone/src/lib.rs"], &args)?;
    expect(
        scoped == "mode=scoped\nreason=1/7 workspace crates affected (<=50% threshold)\nargs=-p lone\npackages=lone\ndirect=lone\naffected_count=1\ntotal_count=7\n",
        "scoped CI output has the exact seven rows",
    );
    let files = ["crates/ids/src/keyed.rs", "crates/link/src/lib.rs", "crates/codegen/src/delta.rs"];
    let promoted = ci_output(root, packages, &files, &args)?;
    expect(
        promoted.starts_with("mode=full\nreason=6/7 workspace crates affected (>50% threshold)\nargs=\n"),
        "six affected crates exceed the 50% threshold",
    );
    args.threshold_pct = 100;
    let ordered = ci_output(root, packages, &files, &args)?;
    expect(
        ordered.contains(
            "\nargs=-p hash -p ids -p lint-cli -p codegen -p link -p cargo-front\npackages=hash ids lint-cli codegen link cargo-front\n",
        ),
        "CI arguments and packages follow dependency order",
    );
    let all = ci_output(root, packages, &["crates/ids/src/keyed.rs", "crates/lone/src/lib.rs"], &args)?;
    expect(all.starts_with("mode=full\nreason=7/7 workspace crates affected (all members)\nargs=\n"), "all members");
    let none = ci_output(root, packages, &["docs/usage.md"], &args)?;
    expect(
        none == "mode=none\nreason=0/7 workspace crates affected\nargs=\npackages=\ndirect=\naffected_count=0\ntotal_count=7\n",
        "CI reports no affected crate",
    );
    for (file, kind) in [
        ("library/core/src/lib.rs", "path"),
        (".github/actions/blaze/action.yml", "path"),
        ("scripts/src/bin/changed.rs", "file"),
        ("scripts/src/bin/thirdparty/checkout.rs", "file"),
    ] {
        let out = ci_output(root, packages, &[file, "crates/lone/src/lib.rs"], &args)?;
        expect(
            out == format!(
                "mode=full\nreason=core/manifest {kind} changed: {file}\nargs=\npackages=lone\ndirect=lone\naffected_count=1\ntotal_count=7\n"
            ),
            "a CI trigger selects full and reports measured packages",
        );
    }
    args.force_full = "forced\r\nsecond line".to_owned();
    expect(input_files(root, &args)?.is_empty(), "force_full skips file input");
    let forced = ci_output(root, packages, &["library/DIGEST"], &args)?;
    expect(
        forced == "mode=full\nreason=forced  second line\nargs=\npackages=\ndirect=\naffected_count=0\ntotal_count=7\n",
        "force_full takes precedence and removes line breaks",
    );
    expect(
        normalized_files(["./z", "", "./", "./b", "b", "a"].into_iter().map(str::to_owned)) == ["a", "b", "z"],
        "changed paths are normalized, sorted, and deduplicated",
    );
    for threshold in [-1, 101] {
        let bad = input::read(&format!(r#"{{"files_stdin":true,"threshold_pct":{threshold}}}"#))
            .and_then(|it| input::of::<Args>(&it, ""));
        expect(bad.is_err_and(|e| e.0.contains("threshold_pct")), "reject an out-of-range threshold");
    }

    let tmp = TempDir::new("bz-changed-root-").map_err(|e| e.to_string())?;
    let root = tmp.path();
    for (relative, text) in [
        ("Cargo.toml", "[package]\nname = \"root\"\n[workspace]\nmembers = [\"m\"]\n"),
        ("m/Cargo.toml", "[package]\nname = \"member\"\n"),
        ("src/lib.rs", "const TEXT: &str = include_str!(\"../embedded.md\");\n"),
    ] {
        let path = root.join(relative);
        path.parent()
            .map_or(Ok(()), std::fs::create_dir_all)
            .and_then(|()| std::fs::write(&path, text))
            .map_err(|e| os_error(&e, &path.display().to_string()))?;
    }
    let packages = workspace(root)?;
    expect(packages.len() == 2 && owner(&packages, "m/src/lib.rs") == Some("member"), "deepest member wins over root");
    expect(owner(&packages, "src/lib.rs") == Some("root"), "root owns files outside members");
    args.force_full.clear();
    args.threshold_pct = 50;
    let docs = ci_output(root, &packages, &["README.md", "docs/README.md", ".github/CODEOWNERS"], &args)?;
    expect(docs.starts_with("mode=none\nreason=0/2 workspace crates affected\n"), "ignore root docs and metadata");
    let embedded = ci_output(root, &packages, &["embedded.md"], &args)?;
    expect(
        embedded.starts_with("mode=scoped\nreason=1/2 workspace crates affected (<=50% threshold)\nargs=-p root\n"),
        "an embedded root doc is code and the threshold is inclusive",
    );
    let member_docs = ci_output(root, &packages, &["m/README.md"], &args)?;
    expect(member_docs.contains("\npackages=member\ndirect=member\n"), "root documentation filter respects member ownership");
    Ok(())
}

fn selftest_route() -> Result<(), String> {
    let cases = [
        ("blaze-own", "lib.rs", true),
        ("blaze-air", "record.rs", true),
        ("blaze-regex-dfa", "lib.rs", true),
        ("blaze-lir", "simplify.rs", true),
        ("blaze-emit", "arm64.rs", true),
        ("blaze-borrow", "lib.rs", true),
        ("blaze-cli", "main.rs", false),
        ("blaze-ladder", "lib.rs", true),
        ("blaze-bootstrap", "codegen.rs", false),
        ("support", "lib.rs", true),
    ];
    let packages: Vec<_> = cases.iter().map(|&(name, _, _)| name).chain(["scripts"]).map(|name| Package {
        name: name.to_owned(),
        dir: if name == "scripts" { name.to_owned() } else { format!("crates/{name}") },
        needs: match name {
            "blaze-lir" => BTreeSet::from(["support".to_owned()]),
            "blaze-emit" => BTreeSet::from(["blaze-lir".to_owned()]),
            _ => BTreeSet::new(),
        },
        dev_needs: BTreeSet::new(),
    }).collect();
    let mut args: Args = input::read(r#"{"command":"route","base":"origin/main","stage1_exe":"/pin/stage1"}"#)
        .and_then(|it| input::of(&it, "")).map_err(|e| e.0)?;
    expect(args.command == "route" && !args.run, "route defaults to planning only");
    for (name, source, canary) in cases {
        let file = format!("crates/{name}/src/{source}");
        let plan = route(&packages, &[&file], &args)?;
        let [item, ready, unit, extra @ ..] = plan.steps.as_slice() else {
            return Err(format!("missing route steps for {name}"));
        };
        let context = if name == "blaze-bootstrap" { name } else { "blaze-cli" };
        expect(plan.rust_files == [file] && plan.found.changed == [name], "only the touched owner is direct");
        expect(
            item.argv == [
                "make", "-C", "tools/mblaze", "stage1-check-changes", "BASE=origin/main",
                &format!("ITEM_CONTEXT={context}"), &format!("PATH_FILTER=crates/{name}"), "STAGE1_EXE=/pin/stage1",
            ],
            &format!("scoped item check for {name}"),
        );
        expect(ready.argv == ["blaze", "check", "--driver=ready", "-p", name], "ready on direct owner");
        expect(unit.id == format!("unit-test:{name}") && unit.argv == ["blaze", "test", "-p", name, "--lib"],
            "test only the directly touched package");
        if canary {
            let [ladder] = extra else {
                return Err(format!("expected one canary for {name}"));
            };
            expect(ladder.argv == ["blaze", "test", "-p", "blaze-ladder", "--test", "canary_ladder"],
                "direct or dependent compiler change runs the ladder");
        } else {
            expect(extra.is_empty(), &format!("unexpected canary for {name}"));
        }
        expect(plan.shown(&args.base).contains("\"est_parallel_secs\": 60"), "sum of group maxima");
    }
    args.stage1_exe = "stage1;echo".to_owned();
    expect(route(&packages, &["crates/blaze-lir/src/lib.rs"], &args).is_err(),
        "shell metacharacters cannot enter the Stage-1 recipe");
    args.base.clear();
    args.stage1_exe.clear();
    let both = route(&packages, &["crates/blaze-emit/src/arm64.rs", "crates/blaze-lir/src/simplify.rs"], &args)?;
    let [item, _, lir, emit, ..] = both.steps.as_slice() else {
        return Err("missing multi-crate route steps".to_owned());
    };
    expect(item.argv == ["make", "-C", "tools/mblaze", "stage1-check-changes", "BASE=HEAD", "ITEM_CONTEXT=blaze-cli"],
        "multiple crates have no path filter or implicit pin");
    expect(lir.id == "unit-test:blaze-lir" && emit.id == "unit-test:blaze-emit",
        "unit tests follow dependencies");
    let docs = route(&packages, &["docs/usage.md"], &args)?;
    expect(docs.steps.is_empty() && docs.found.elsewhere == 1, "documentation needs no oracle");
    for file in SELECTOR {
        let script = route(&packages, &[file], &args)?;
        expect(script.steps.iter().map(|s| s.kind).eq(["ready-check", "script-selftest"]),
            "selector sources skip Stage-1 and --lib, and run the router selftest");
    }
    args.force_full = "forced".to_owned();
    let full = route(&packages, &[], &args)?;
    expect(full.found.all && full.steps.first().is_some_and(|step| step.argv == ["blaze", "check", "--driver=ready", "--workspace"])
        && full.steps.iter().filter(|s| s.kind == "unit-test").count() == 4, "bounded full-workspace route");
    Ok(())
}

fn selftest() {
    let manifests = [
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"crates/*\", \"tools/lint/cli\"]\nexclude = [\"crates/app-shell\"]\n\
             [workspace.dependencies]\nids = { path = \"crates/ids\" }\nhash = { path = \"crates/hash\" }\n\
             serde = \"1\"\nlinker = { path = \"crates/link\", package = \"link\" }\n",
        ),
        ("crates/README.md", "a wildcard may also match regular files"),
        ("crates/hash/Cargo.toml", "[package]\nname = \"hash\"\n[dev-dependencies]\ncargo-front = { path = \"../cargo\" }\n"),
        ("crates/ids/Cargo.toml", "[package]\nname = \"ids\"\n[dependencies]\nhash.workspace = true\nserde.workspace = true\n"),
        ("crates/link/Cargo.toml", "[package]\nname = \"link\"\n[dependencies]\nids = { workspace = true }\n"),
        ("crates/codegen/Cargo.toml", "[package]\nname = \"codegen\"\n[build-dependencies]\nids.workspace = true\n"),
        (
            "crates/cargo/Cargo.toml",
            "[package]\nname = \"cargo-front\"\n[dependencies]\nlinker.workspace = true\n\
             [target.'cfg(unix)'.dependencies]\ncodegen = { path = \"../codegen\" }\n",
        ),
        ("crates/lone/Cargo.toml", "[package]\nname = \"lone\"\n"),
        ("crates/app-shell/Cargo.toml", "[package]\nname = \"app-shell\"\n[dependencies]\nids = { path = \"../ids\" }\n"),
        (
            "tools/lint/cli/Cargo.toml",
            "[package]\nname = \"lint-cli\"\n[dependencies]\nhash = { path = \"../../../crates/hash\" }\n",
        ),
    ];
    let packages = {
        let tmp = TempDir::new("bz-changed-").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
        let root = tmp.path();
        for (relative, text) in manifests {
            let path = root.join(relative);
            let written = path
                .parent()
                .map_or(Ok(()), std::fs::create_dir_all)
                .and_then(|()| std::fs::write(&path, text));
            written.unwrap_or_else(|e| fail(SCRIPT, &os_error(&e, &path.display().to_string())));
        }
        workspace(root).unwrap_or_else(|e| fail(SCRIPT, &e))
    };
    let by_name: BTreeMap<&str, &Package> = packages.iter().map(|it| (it.name.as_str(), it)).collect();
    let names: Vec<&str> = by_name.keys().copied().collect();
    expect(
        names == ["cargo-front", "codegen", "hash", "ids", "link", "lint-cli", "lone"],
        &format!("the members, the excluded one left out: {}", repr_strs(&names)),
    );
    let member = |name: &str| by_name.get(name).copied()
        .unwrap_or_else(|| fail(SCRIPT, &format!("missing workspace member {name}")));
    let needs = |name: &str| member(name).needs.iter().cloned().collect::<Vec<String>>();
    expect(
        needs("ids") == ["hash"] && needs("link") == ["ids"] && needs("codegen") == ["ids"],
        "a `workspace = true` dependency is the member the root names, and a registry crate is none",
    );
    expect(needs("cargo-front") == ["codegen", "link"], "a renamed dependency and a target's are followed");
    expect(
        member("hash").dev_needs.iter().eq(["cargo-front"]) && needs("hash").is_empty(),
        "a dev-dependency is kept apart",
    );
    expect(needs("lint-cli") == ["hash"], "a path out of the member's directory is followed");

    // The finding in miniature: a type moved into `ids` (a struct named like its crate) and its
    // two users edited; all three and everything over them are checked, `ids` before its users
    // (`hash`, which `ids` needs, depends on a changed package only to test itself, and goes first).
    let found = affected_or_fail(
        &packages,
        &["crates/ids/src/keyed.rs", "crates/link/src/lib.rs", "crates/codegen/src/delta.rs", "docs/usage.md"],
        true,
    );
    expect(
        found.changed == ["codegen", "ids", "link"] && found.dependents == ["cargo-front", "hash", "lint-cli"],
        &format!("the changed packages and what depends on them, through a dev-dependency too: {}", found.repr()),
    );
    expect(
        found.order == ["hash", "ids", "lint-cli", "codegen", "link", "cargo-front"],
        &format!("each after what it needs; a dev-dependency's cycle orders nothing: {}", repr_strs(&found.order)),
    );
    let args = found.args();
    expect(
        args.get(..4).is_some_and(|it| *it == ["-p", "hash", "-p", "ids"])
            && args.len() == 12
            && !found.all
            && found.elsewhere == 1,
        &format!("the arguments, and the doc counted elsewhere: {}", found.repr()),
    );
    let alone = affected_or_fail(&packages, &["crates/ids/src/lib.rs"], false);
    expect(alone.order == ["ids"] && alone.dependents.is_empty(), "without dependents, the changed alone");
    let leaf = affected_or_fail(&packages, &["crates/lone/src/lib.rs", "crates/lone/tests/it.rs"], true);
    expect(leaf.order == ["lone"] && leaf.changed == ["lone"], "a package nothing depends on is checked alone");
    let none = affected_or_fail(&packages, &["crates/app-shell/src/main.rs", "README.md"], true);
    expect(
        none.order.is_empty() && none.elsewhere == 2,
        "a file of an excluded directory or of none asks for no check",
    );
    expect(
        affected_or_fail(&packages, &["tools/lint/cli/src/main.rs"], true).order == ["lint-cli"],
        "a member outside crates/",
    );
    for file in ["Cargo.lock", ".rustfmt.toml", "pins/toolchain", ".cargo/config.toml"] {
        let whole = affected_or_fail(&packages, &[file, "crates/lone/src/lib.rs"], true);
        expect(
            whole.all
                && whole.why_all == file
                && whole.args() == ["--workspace"]
                && whole.order.len() == packages.len(),
            &format!("{file} is read by every package's check: {}", whole.repr()),
        );
    }
    expect(!affected_or_fail(&packages, &["crates/ids/Cargo.toml"], true).all, "a member's own manifest is its own");
    let package = |name: &str, need: &str| Package {
        name: name.to_owned(),
        dir: name.to_owned(),
        needs: BTreeSet::from([need.to_owned()]),
        dev_needs: BTreeSet::new(),
    };
    let cycle = [package("a", "b"), package("b", "a")];
    match affected(&cycle, &["a/src/lib.rs"], true) {
        Ok(_) => expect(false, "a cycle of normal dependencies is refused"),
        Err(e) => expect(e.contains("a, b"), &format!("the cycle is named: {e}")),
    }
    let unknown = input::read(r#"{"base": "main", "since": "x"}"#).and_then(|it| input::of::<Args>(&it, ""));
    let said = unknown.err().map(|it| it.0);
    expect(said.as_deref().is_some_and(|it| it.starts_with("no field since (the fields are ")), &format!("an unknown field is refused by name: {said:?}"));
    let small = Found {
        changed: vec!["a".to_owned()],
        dependents: Vec::new(),
        order: vec!["a".to_owned()],
        all: false,
        why_all: String::new(),
        elsewhere: 2,
    };
    let want = "{\n \"changed\": [\n  \"a\"\n ],\n \"dependents\": [],\n \"order\": [\n  \"a\"\n ],\n \"all\": false,\n \"why_all\": \"\",\n \"args\": [\n  \"-p\",\n  \"a\"\n ],\n \"elsewhere\": 2\n}";
    expect(shown(&small) == want, &format!("the printed JSON is its bytes: {:?}", shown(&small)));
    selftest_ci(&packages).unwrap_or_else(|e| fail(SCRIPT, &e));
    selftest_route().unwrap_or_else(|e| fail(SCRIPT, &e));
    println!("{SCRIPT} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    match args {
        [one] if one == "selftest" => selftest(),
        [one] => main_with(input::parse::<Args>(one, SCRIPT)),
        _ => {
            eprintln!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
            std::process::exit(1);
        }
    }
}

pub fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}")))).collect();
    run_cli(&args);
}
