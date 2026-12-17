//! changed: the packages a change touches and the packages that depend on them, in the order to
//! check them. The port of `harness/v2/changed.py`, deleted once both were run on the same tree
//! and agreed (docs/plan/design/scripts.md, "Ports and their parity"). `DOC` below is what its
//! usage error prints.
//!
//!     blaze run -q -p scripts --bin changed -- '{"base": "origin/main"}'
//!     blaze run -q -p scripts --bin changed -- '{"command":"route","base":"origin/main"}'
//!     blaze run -q -p scripts --bin changed -- selftest
//!     changed converge [--resume] [--plan-only] [--root DIR] [--layer N]
//!         [--max-parallel N] [--blaze-bin PATH] [--queue PATH] [--checkpoint PATH]
//!         [--print json|tab|text] [--tab-out PATH]
//!     changed '{"command":"converge","max_layer":2,"resume":true}'
//! Output paths are relative to the workspace. --layer is inclusive. A
//! partial plan stays planned until the entire workspace is green. A halted
//! run exits 1 after publishing the queue. Resume validates the workspace
//! graph and completed layers. Start without --resume after source edits
//! to green crates, since the fingerprint covers topology only.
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
    path::{Path, PathBuf},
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
#[path = "thirdparty/atomic.rs"]
pub(crate) mod atomic;
use checkout::git;

const SCRIPT: &str = "changed";
const SELECTOR: [&str; 2] = ["scripts/src/bin/changed.rs", "scripts/src/bin/thirdparty/checkout.rs"];
const ROUTE_SELECTOR: [&str; 3] = [SELECTOR[0], SELECTOR[1], "scripts/src/bin/thirdparty/atomic.rs"];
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
        if !args.stage1_exe.is_empty() && !Path::new(&args.stage1_exe).is_absolute() {
            return Err(InputError(format!("{} must be an absolute path", f.at("stage1_exe"))));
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
    has_lib: bool,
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
    root: &Path,
    found: &'f BTreeMap<String, (String, Table)>,
    canonical: &BTreeMap<PathBuf, &'f str>,
    shared: Option<&Table>,
    directory: &str,
    key: &str,
    spec: &Toml,
) -> Result<Option<&'f str>, String> {
    let Some(spec) = spec.as_map() else { return Ok(None) };
    let (spec, directory) = if spec.get("workspace").and_then(Toml::as_bool) == Some(true) {
        let inherited = shared.and_then(|table| table.get(key)).and_then(Toml::as_map);
        let Some(inherited) = inherited else { return Ok(None) };
        (inherited, "")
    } else {
        (spec, directory)
    };
    let Some(path) = spec.get("path").and_then(Toml::as_str) else { return Ok(None) };
    let target = root.join(directory).join(path);
    match target.canonicalize() {
        Ok(dir) => Ok(canonical.get(&dir).copied()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let rel = normpath(&join(directory, path));
            Ok(found.get(&rel).map(|(name, _)| name.as_str()))
        }
        Err(e) => Err(format!("dependency {key} at {}: {e}", target.display())),
    }
}

/// The workspace's members (the root manifest's `members` less its `exclude`), each with the
/// members it depends on: by a `path`, or by `workspace = true` through the root's
/// `[workspace.dependencies]` entry of that name.
fn workspace(root: &Path) -> Result<Vec<Package>, String> {
    read_workspace(root, false).map(|(packages, _)| packages)
}

fn read_workspace(root: &Path, convergence: bool) -> Result<(Vec<Package>, BTreeSet<PathBuf>), String> {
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
            if excluded.contains(&rel) || (convergence && excluded.iter().any(|p| fnmatch(&rel, p))) {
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
    let mut canonical = BTreeMap::new();
    for (directory, (name, _)) in &found {
        let path = root.join(directory);
        let dir = path.canonicalize().map_err(|e| format!("{}: {e}", path.display()))?;
        if !dir.starts_with(&canonical_root) {
            return Err(format!("{} resolves outside the workspace to {}", path.display(), dir.display()));
        }
        canonical.insert(dir, name.as_str());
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
                let dependency = member(root, &found, &canonical, shared, directory, key, spec)?;
                if let Some(it) = dependency.filter(|it| convergence || *it != name.as_str()) {
                    let into = if kind == "dev-dependencies" { &mut dev } else { &mut needs };
                    into.insert(it.to_owned());
                }
            }
        }
        let dev_needs = dev.difference(&needs).cloned().collect();
        let autolib = toml.get("package").and_then(|p| p.get("autolib")).and_then(Toml::as_bool);
        let has_lib = toml.get("lib").is_some() || (autolib != Some(false)
            && ["src/lib.rs", "src/lib.bl"].iter().any(|path| root.join(directory).join(path).is_file()));
        out.push(Package { name: name.clone(), dir: directory.clone(), has_lib, needs, dev_needs });
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    Ok((out, canonical.into_keys().collect()))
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

/// Compare the working tree against the same pinned commit used by Stage-1.
fn changed_files(root: &Path, base: &str) -> Result<Vec<String>, String> {
    let differing = git(root, &["diff", "--no-ext-diff", "--relative", "--no-renames", "--name-only", "-z", base, "--"])?;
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
        changed_files(root, &args.base)?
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
    let libraries: BTreeSet<_> = packages.iter().filter(|p| p.has_lib).map(|p| p.name.as_str()).collect();
    for name in found
        .order
        .iter()
        .filter(|name| name.as_str() != "scripts" && found.changed.binary_search(name).is_ok())
        .take(limit)
    {
        let mut argv = Vec::from(["blaze", "test", "-p", name.as_str()].map(str::to_owned));
        if libraries.contains(name.as_str()) {
            argv.push("--lib".to_owned());
        }
        steps.push(OracleStep {
            id: format!("unit-test:{name}"),
            kind: "unit-test",
            parallel_group: 2,
            argv,
            why: "Run unit tests for the changed package.",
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
    if files.iter().any(|file| ROUTE_SELECTOR.contains(file)) {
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
        args.base = if args.direct {
            base
        } else {
            git(&root, &["merge-base", &base, "HEAD"]).unwrap_or_else(|e| fail(SCRIPT, &e)).trim().to_owned()
        };
    }
    let args = &args;
    let packages = workspace(&root).unwrap_or_else(|e| fail(SCRIPT, &e));
    let files = input_files(&root, args).unwrap_or_else(|e| fail(SCRIPT, &e));
    let files: Vec<&str> = files.iter().map(String::as_str).collect();
    if args.command == "route" {
        let plan = route(&packages, &files, args).unwrap_or_else(|e| fail(SCRIPT, &e));
        write_stdout(&format!("{}\n", plan.shown(&args.base)));
        if args.run {
            plan.execute(&root).unwrap_or_else(|e| fail(SCRIPT, &e));
        }
        return;
    }
    if args.print == "github-output" {
        write_stdout(&ci_output(&root, &packages, &files, args).unwrap_or_else(|e| fail(SCRIPT, &e)));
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
                write_stdout(&format!("{name}\n"));
            }
        }
        "args" => {
            if !found.args().is_empty() {
                write_stdout(&format!("{}\n", found.args().join(" ")));
            }
        }
        _ => write_stdout(&format!("{}\n", shown(&found))),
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
        ("m/src/main.rs", "fn main() {}"),
        ("src/lib.rs", "const TEXT: &str = include_str!(\"../embedded.md\");\n"),
    ] {
        let path = root.join(relative);
        path.parent()
            .map_or(Ok(()), std::fs::create_dir_all)
            .and_then(|()| std::fs::write(&path, text))
            .map_err(|e| os_error(&e, &path.display().to_string()))?;
    }
    let packages = workspace(root)?;
    expect(packages.len() == 2 && owner(&packages, "m/src/main.rs") == Some("member"), "deepest member wins over root");
    expect(owner(&packages, "src/lib.rs") == Some("root"), "root owns files outside members");
    expect(packages.iter().all(|p| p.has_lib == (p.name == "root")), "only the root has an implicit library");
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
        ("blaze-launcher", "launch.rs", false),
        ("blaze-ladder", "lib.rs", true),
        ("blaze-bootstrap", "codegen.rs", false),
        ("support", "lib.rs", true),
    ];
    let packages: Vec<_> = cases.iter().map(|&(name, _, _)| name).chain(["scripts"]).map(|name| Package {
        name: name.to_owned(),
        dir: if name == "scripts" { name.to_owned() } else { format!("crates/{name}") },
        has_lib: !matches!(name, "scripts" | "blaze-cli" | "blaze-launcher"),
        needs: match name {
            "blaze-lir" => BTreeSet::from(["support".to_owned()]),
            "blaze-emit" => BTreeSet::from(["blaze-lir".to_owned()]),
            _ => BTreeSet::new(),
        },
        dev_needs: BTreeSet::new(),
    }).collect();
    let stage1 = if cfg!(windows) { "C:/pin/stage1.exe" } else { "/pin/stage1" };
    let fixture = format!(r#"{{"command":"route","base":"origin/main","stage1_exe":"{stage1}"}}"#);
    let mut args: Args = input::read(&fixture)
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
                &format!("ITEM_CONTEXT={context}"), &format!("PATH_FILTER=crates/{name}"), &format!("STAGE1_EXE={stage1}"),
            ],
            &format!("scoped item check for {name}"),
        );
        expect(ready.argv == ["blaze", "check", "--driver=ready", "-p", name], "ready on direct owner");
        let mut expected = vec!["blaze", "test", "-p", name];
        if !matches!(name, "blaze-cli" | "blaze-launcher") {
            expected.push("--lib");
        }
        expect(unit.id == format!("unit-test:{name}") && unit.argv == expected,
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
    let relative = input::read(r#"{"command":"route","stage1_exe":"bin/stage1"}"#)
        .and_then(|it| input::of::<Args>(&it, ""));
    expect(relative.is_err_and(|e| e.0.contains("stage1_exe must be an absolute path")), "reject relative Stage-1 paths");
    args.stage1_exe = format!("{stage1};echo");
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
    for file in ROUTE_SELECTOR {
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
        has_lib: true,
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
    selftest_converge().unwrap_or_else(|e| fail(SCRIPT, &e));
    write_stdout(&format!("{SCRIPT} selftest: ok\n"));
}

fn write_stdout(output: &str) {
    use std::io::Write;
    if let Err(error) = std::io::stdout().lock().write_all(output.as_bytes()) {
        fail(SCRIPT, &format!("writing stdout: {error}"));
    }
}

pub(crate) fn run_cli(args: &[String]) {
    let options = match args {
        [one] if one == "selftest" => return selftest(),
        [command, ..] if command == "converge" => converge::Options::cli(args, false),
        [one] => {
            let value = input::read(one).unwrap_or_else(|e| fail(SCRIPT, &e.0));
            if value.get("command").and_then(|v| v.as_str()) != Some("converge") {
                return main_with(input::of::<Args>(&value, "").unwrap_or_else(|e| fail(SCRIPT, &e.0)));
            }
            converge::Options::json(&value, false)
        }
        _ => {
            eprintln!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
            std::process::exit(1);
        }
    }.unwrap_or_else(|e| fail(SCRIPT, &e.0));
    let report = converge::execute(&options).unwrap_or_else(|e| fail(SCRIPT, &e));
    write_stdout(&format!("{}\n", report.render(&options.format)));
    if report.halted() {
        blaze_script::exit(1);
    }
}

pub fn main() {
    let args: Vec<String> = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_else(|bad| blaze_script::fail(SCRIPT, &format!("argument is not UTF-8: {bad:?}")))).collect();
    run_cli(&args);
}

/// Both binaries use the same ownership rules for the queue and the task DAG.
pub(crate) mod converge {
    use super::{Package, atomic, normpath, read_workspace};
    use blaze_script::{
        Value, TempDir, json, run, Put as _,
        input::{self, Fields, Input, InputError},
    };
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs, path::{Component, Path, PathBuf},
    };

    pub(crate) struct Options {
        pub root: String,
        pub format: String,
        pub resume: bool,
        pub plan_only: bool,
        pub sync_tasks: bool,
        pub file: Option<String>,
        queue: String,
        checkpoint: String,
        tab_out: Option<String>,
        blaze_bin: String,
        max_parallel: usize,
        max_layer: Option<u64>,
    }

    fn number(value: &Value, field: &str) -> Result<u64, InputError> {
        value.as_u64().ok_or_else(|| InputError(format!("{field} must be a non-negative integer")))
    }

    impl Input for Options {
        const FIELDS: &'static [&'static str] = &[
            "command", "root", "resume", "plan_only", "blaze_bin", "max_parallel", "max_layer",
            "queue", "checkpoint", "tab_out", "print", "format", "sync_tasks", "file",
        ];

        fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
            f.one_of("command", &["converge"], None)?;
            let parallel = f.get("max_parallel").map(|n| number(n, "max_parallel")).transpose()?.unwrap_or(4);
            let max_layer = match f.get("max_layer") {
                None | Some(Value::Null) => None,
                Some(n) => Some(number(n, "max_layer")?),
            };
            let output = if f.get("print").is_some() { "print" } else { "format" };
            let options = Self {
                root: f.str("root", Some("."))?,
                format: f.one_of(output, &["json", "tab", "text"], Some("json"))?,
                resume: f.bool("resume", Some(false))?,
                plan_only: f.bool("plan_only", Some(false))?,
                sync_tasks: f.bool("sync_tasks", Some(false))?,
                file: f.str_or_null("file")?,
                queue: f.str("queue", Some(".blaze/converge-queue.json"))?,
                checkpoint: f.str("checkpoint", Some(".blaze/converge-checkpoint.json"))?,
                tab_out: f.str_or_null("tab_out")?,
                blaze_bin: f.str("blaze_bin", Some("blaze"))?,
                max_parallel: usize::try_from(parallel.clamp(1, 16)).map_err(|e| InputError(e.to_string()))?,
                max_layer,
            };
            if options.blaze_bin.trim().is_empty() || options.blaze_bin.contains(['\0', '\t', '\r', '\n']) {
                return Err(InputError("invalid blaze_bin".into()));
            }
            Ok(options)
        }
    }

    impl Options {
        pub(crate) fn json(value: &Value, tasks: bool) -> Result<Self, InputError> {
            let forbidden: &[&str] = if tasks { &["print"] } else { &["format", "file", "sync_tasks"] };
            for field in forbidden {
                if value.get(field).is_some() {
                    return Err(InputError(format!("no field {field} for this converge command")));
                }
            }
            input::of(value, "")
        }

        pub(crate) fn cli(args: &[String], tasks: bool) -> Result<Self, InputError> {
            let mut args = args.iter();
            let mut fields = json::map();
            let command = args.next().ok_or_else(|| InputError("missing command".into()))?;
            drop(fields.put("command", json::text(command)));
            while let Some(flag) = args.next() {
                let value = match flag.as_str() {
                    "--resume" | "--plan-only" | "--sync-tasks" => Value::Bool(true),
                    "--layer" | "--max-parallel" => {
                        let raw = args.next().ok_or_else(|| InputError(format!("missing value for {flag}")))?;
                        let n = raw.parse::<u64>().map_err(|e| InputError(format!("{flag}: {e}")))?;
                        json::of(&n)
                    }
                    "--root" | "--queue" | "--checkpoint" | "--blaze-bin" | "--tab-out"
                    | "--file" | "--print" | "--format" => {
                        let text = args.next().filter(|s| !s.starts_with("--"))
                            .ok_or_else(|| InputError(format!("missing value for {flag}")))?;
                        json::text(text)
                    }
                    other => return Err(InputError(format!("unknown converge option {other}"))),
                };
                let name = if flag == "--layer" { "max_layer".into() } else { flag.trim_start_matches('-').replace('-', "_") };
                if fields.put(&name, value).is_some() {
                    return Err(InputError(format!("duplicate option {flag}")));
                }
            }
            Self::json(&Value::Map(fields), tasks)
        }
    }

    fn canonical_dir(path: &Path) -> Result<PathBuf, String> {
        match path.canonicalize() {
            Ok(dir) => Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => canonical_dest(path),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    }

    fn source_lines(dir: &Path, members: &BTreeSet<PathBuf>) -> Result<u64, String> {
        fn ignored(path: &Path) -> bool {
            path.file_name().is_some_and(|name| {
                name.to_string_lossy().starts_with('.') || name == "target" || name == "vendor"
            })
        }
        let dir = canonical_dir(dir)?;
        let mut pending = vec![dir.clone()];
        let mut visited = BTreeSet::new();
        let mut loc = 0u64;
        while let Some(path) = pending.pop() {
            if !visited.insert(path.clone()) { continue; }
            let error = |e| format!("{}: {e}", path.display());
            for entry in fs::read_dir(&path).map_err(error)? {
                let entry = entry.map_err(error)?;
                let kind = entry.file_type().map_err(error)?;
                let file = entry.path();
                if kind.is_dir() || kind.is_symlink() {
                    if ignored(&file) { continue; }
                    if kind.is_symlink() {
                        match fs::metadata(&file) {
                            Ok(meta) if meta.is_dir() => {}
                            Ok(_) => continue,
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                            Err(e) => return Err(format!("{}: {e}", file.display())),
                        }
                    }
                    let child = canonical_dir(&file)?;
                    if !child.starts_with(&dir) || members.contains(&child) { continue; }
                    // An alias can bypass an excluded directory or a member boundary.
                    if kind.is_symlink() && child.ancestors().take_while(|p| *p != dir.as_path())
                        .any(|p| members.contains(p) || ignored(p)) {
                        continue;
                    }
                    pending.push(child);
                } else if kind.is_file() && file.extension().is_some_and(|ext| ext == "rs") {
                    let bytes = fs::read(&file).map_err(|e| format!("{}: {e}", file.display()))?;
                    let count = bytes.iter().filter(|&&b| b == b'\n').count();
                    loc += u64::try_from(count).map_err(|e| e.to_string())?
                        + u64::from(!bytes.is_empty() && !bytes.ends_with(b"\n"));
                }
            }
        }
        Ok(loc)
    }

    struct Member {
        package: Package,
        loc: u64,
        downstream: BTreeSet<String>,
    }

    struct Layer {
        index: u64,
        members: Vec<Member>,
        loc: u64,
        green: Vec<String>,
        failed: Vec<String>,
    }

    // Only on Kahn's residual graph. A blocked caller is cyclic iff a
    // nonempty dependency path leads back to itself.
    fn cyclic(start: &str, remaining: &BTreeMap<String, Member>) -> bool {
        let mut stack = vec![start];
        let mut seen = BTreeSet::new();
        while let Some(name) = stack.pop() {
            if let Some(member) = remaining.get(name).filter(|_| seen.insert(name)) {
                for dep in &member.package.needs {
                    if dep == start { return true; }
                    stack.push(dep);
                }
            }
        }
        false
    }

    fn layers(packages: Vec<Package>, mut measure: impl FnMut(&str) -> Result<u64, String>) -> Result<Vec<Layer>, String> {
        let mut remaining = BTreeMap::new();
        let mut parents = BTreeMap::<String, Vec<String>>::new();
        let mut counts = BTreeMap::new();
        let mut ready = Vec::new();
        for package in packages {
            for dep in &package.needs {
                parents.entry(dep.clone()).or_default().push(package.name.clone());
            }
            if package.needs.is_empty() {
                ready.push(package.name.clone());
            }
            counts.insert(package.name.clone(), package.needs.len());
            let loc = measure(&package.dir)?;
            remaining.insert(package.name.clone(), Member { package, loc, downstream: BTreeSet::new() });
        }
        let mut plan = Vec::new();
        while !ready.is_empty() {
            let mut members = Vec::new();
            for name in std::mem::take(&mut ready) {
                members.push(remaining.remove(&name).ok_or_else(|| format!("missing member {name}"))?);
                for parent in parents.get(&name).into_iter().flatten() {
                    let count = counts.get_mut(parent).ok_or_else(|| format!("missing parent {parent}"))?;
                    *count -= 1;
                    if *count == 0 { ready.push(parent.clone()); }
                }
            }
            members.sort_by(|a, b| a.loc.cmp(&b.loc).then_with(|| a.package.name.cmp(&b.package.name)));
            plan.push(Layer {
                index: u64::try_from(plan.len()).map_err(|e| e.to_string())?,
                loc: members.iter().map(|m| m.loc).sum(),
                members, green: Vec::new(), failed: Vec::new(),
            });
        }
        if !remaining.is_empty() {
            let cycle: Vec<_> = remaining.keys().filter(|n| cyclic(n, &remaining)).cloned().collect();
            return Err(format!("workspace dependency cycle: {}", cycle.join(", ")));
        }
        // Union, rather than sum, so a diamond's common caller counts once.
        let mut reachable = BTreeMap::<String, BTreeSet<String>>::new();
        for layer in plan.iter_mut().rev() {
            for member in &mut layer.members {
                let name = &member.package.name;
                member.downstream = reachable.remove(name).unwrap_or_default();
                for dep in &member.package.needs {
                    let callers = reachable.entry(dep.clone()).or_default();
                    callers.insert(name.clone());
                    callers.extend(member.downstream.iter().cloned());
                }
            }
        }
        Ok(plan)
    }

    /// Normalizes a `touches` path slice without allocating: trims whitespace and strips leading `./`.
    pub(crate) fn norm_path_slice(raw: &str) -> &str {
        let mut cleaned = raw.trim();
        while let Some(rest) = cleaned.strip_prefix("./") {
            cleaned = rest.trim_start();
        }
        cleaned
    }

    fn prefix_matches(prefix: &str, target: &str) -> bool {
        if let Some(stem) = prefix.strip_suffix('*') {
            return target.starts_with(stem);
        }
        if let Some(dir) = prefix.strip_suffix('/') {
            return target.starts_with(prefix) || target == dir;
        }
        if prefix.ends_with('_') {
            return target.starts_with(prefix);
        }
        target.strip_prefix(prefix).is_some_and(|rest| rest.starts_with('/'))
    }

    /// Returns `true` if two `touches` path prefixes can overlap on any file.
    pub(crate) fn paths_conflict(a: &str, b: &str) -> bool {
        let na = norm_path_slice(a);
        let nb = norm_path_slice(b);
        if na == "*" || nb == "*" || na == nb {
            return true;
        }
        prefix_matches(na, nb) || prefix_matches(nb, na)
    }

    #[derive(Default)]
    struct Failure {
        errors: u64,
        unparsed_failure: bool,
        files: BTreeSet<String>,
        samples: Vec<String>,
    }

    enum DiagState {
        None,
        Error,
        Other,
    }

    // Keep the message separate so an inline warning cannot inherit an error's severity.
    fn span(text: &str) -> Option<(&str, &str)> {
        let decimal = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
        for (i, _) in text.match_indices(':') {
            let (path, suffix) = text.split_at(i);
            let coordinates = suffix.strip_prefix(':')?;
            let (row, rest) = coordinates.split_once(':').unwrap_or((coordinates, ""));
            if path.is_empty() || !decimal(row) { continue; }
            let (next, body) = rest.split_once(':').unwrap_or((rest, ""));
            let message = if decimal(next) { body } else { rest };
            return Some((path, message.trim_start()));
        }
        None
    }

    fn workspace_file(root: &Path, path: &str) -> Option<String> {
        let normalized = normpath(&path.replace('\\', "/"));
        let file = Path::new(&normalized);
        let rel = if file.is_absolute() {
            let Ok(relative) = file.strip_prefix(root) else { return None };
            relative
        } else { file };
        if rel.as_os_str().is_empty() || rel.starts_with("..") || rel == Path::new(".") {
            return None;
        }
        Some(rel.to_str()?.to_owned())
    }

    fn severity(message: &str) -> DiagState {
        if ["warning:", "warning[", "note:", "note[", "help:", "help[", "aborting due to ",
            "error: aborting due to ", "error: could not compile", "error: build failed",
            "error: process didn't exit successfully"].iter().any(|prefix| message.starts_with(*prefix)) {
            DiagState::Other
        } else if message.starts_with("error:") || message.starts_with("error[") && message.contains(']') {
            DiagState::Error
        } else {
            DiagState::None
        }
    }

    // Blaze puts an optional diagnostic ID before the badge and the location after it.
    // Rustc puts the location first or on a subsequent arrow line.
    fn diagnostic_header(line: &str) -> (Option<&str>, &str, DiagState) {
        let line = line.strip_prefix("= ").unwrap_or(line).trim_start();
        if let Some((path, message)) = span(line) {
            if let level @ (DiagState::Error | DiagState::Other) = severity(message) {
                return (Some(path), message, level);
            }
        }
        let (first, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        let bare = |token: &str| matches!(token, "error" | "warning" | "note" | "help");
        let has_id = !bare(first) && (3..=12).contains(&first.len())
            && first.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
            && first.bytes().any(|b| b.is_ascii_alphabetic());
        let (badge, rest) = if has_id {
            let rest = rest.trim_start();
            rest.split_once(char::is_whitespace).unwrap_or((rest, ""))
        } else {
            (first, rest)
        };
        let coded = badge.strip_suffix(':').unwrap_or(badge).ends_with(']') && badge.contains('[');
        if coded || bare(badge) {
            // The line number ends the path. A column or message may follow it.
            let location = rest.trim_start();
            let path = location.match_indices(':').find_map(|(i, _)| {
                let (path, suffix) = location.split_at(i);
                let row = suffix.strip_prefix(':')?.split(|c: char| c == ':' || c.is_whitespace()).next()?;
                (!path.is_empty() && !row.is_empty() && row.bytes().all(|b| b.is_ascii_digit()))
                    .then_some(path)
            });
            // A coded badge identifies a diagnostic even if the ID and message surround no span.
            // A bare severity needs a location to distinguish it from "some error occurred".
            if coded { return (path, line, severity(badge)); }
            if let Some(path) = path {
                let level = if badge == "error" { DiagState::Error } else { DiagState::Other };
                return (Some(path), line, level);
            }
        }
        (None, line, severity(line))
    }

    // Called only on nonzero exit. Preserve the checker's own output if no error was recognized.
    fn diagnostics(root: &Path, output: &str) -> Failure {
        let mut failure = Failure::default();
        let mut reported_abort_count = 0;
        let mut state = DiagState::None;
        let mut fallback = Vec::new();
        for raw in output.lines() {
            let mut plain = String::new();
            let mut chars = raw.chars().peekable();
            while let Some(c) = chars.next() {
                if c == '\x1b' && chars.next_if_eq(&'[').is_some() {
                    for code in chars.by_ref() {
                        if ('@'..='~').contains(&code) { break; }
                    }
                } else {
                    plain.push(c);
                }
            }
            let line = plain.trim();
            if !line.is_empty() && fallback.len() < 5 {
                fallback.push(line.chars().take(240).collect());
            }
            if let Some(location) = line.strip_prefix("-->") {
                if matches!(state, DiagState::Error) {
                    if let Some((path, _)) = span(location.trim()) {
                        failure.files.extend(workspace_file(root, path));
                    }
                }
                continue;
            }
            let (path, message, level) = diagnostic_header(line);
            match level {
                DiagState::None => continue,
                DiagState::Other => {
                    state = DiagState::Other;
                    let summary = message.strip_prefix("error: ").unwrap_or(message);
                    if let Some((count, _)) = summary.strip_prefix("aborting due to ")
                        .and_then(|s| s.split_once(" previous error")) {
                        if let Ok(n) = count.parse::<u64>() {
                            reported_abort_count = reported_abort_count.max(n);
                        }
                    }
                }
                DiagState::Error => {
                    state = DiagState::Error;
                    failure.errors += 1;
                    failure.files.extend(path.and_then(|p| workspace_file(root, p)));
                    if failure.samples.len() < 5 {
                        failure.samples.push(line.chars().take(240).collect());
                    }
                }
            }
        }
        failure.errors = failure.errors.max(reported_abort_count);
        if failure.errors == 0 {
            failure.unparsed_failure = true;
            failure.samples = fallback;
        }
        failure
    }

    #[derive(Default)]
    pub(crate) struct Batch {
        pub batch_id: String,
        pub layer: u64,
        pub crates: Vec<String>,
        error_count: u64,
        unparsed_failure: bool,
        loc: u64,
        downstream_unblocked: usize,
        pub affected_files: Vec<String>,
        pub ownership_paths: Vec<String>,
        pub verify_cmd: String,
        sample_errors: Vec<String>,
    }

    fn ownership<'a>(member: &'a Member, failure: &'a Failure) -> impl Iterator<Item = &'a str> {
        let dir = member.package.dir.as_str();
        std::iter::once(if dir == "." { "*" } else { dir }).chain(
            failure.files.iter().map(String::as_str)
                .filter(move |file| dir != "." && !Path::new(file).starts_with(dir))
        )
    }

    fn batches(layer: u64, failures: Vec<(&Member, Failure)>, bin: &str) -> Vec<Batch> {
        // A late failure can bridge several previously disjoint components.
        let mut groups: Vec<Vec<(&Member, Failure)>> = Vec::new();
        for (member, failure) in failures {
            let mut component = Vec::new();
            let mut separate = Vec::new();
            for group in groups {
                if group.iter().any(|(other, issue)| {
                    ownership(member, &failure).any(|a| ownership(other, issue).any(|b| paths_conflict(a, b)))
                }) {
                    component.extend(group);
                } else {
                    separate.push(group);
                }
            }
            component.push((member, failure));
            separate.push(component);
            groups = separate;
        }
        let mut result = Vec::new();
        for mut group in groups {
            group.sort_by(|a, b| a.0.package.name.cmp(&b.0.package.name));
            let mut batch = Batch { layer, batch_id: format!("converge-l{layer}"), ..Batch::default() };
            let mut files = BTreeSet::new();
            let mut paths = BTreeSet::new();
            let mut downstream = BTreeSet::new();
            let program = if bin.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_./+".contains(&b)) {
                bin.to_owned()
            } else {
                format!("'{}'", bin.replace('\'', "'\\''"))
            };
            batch.verify_cmd = format!("{program} check");
            for (member, failure) in group {
                let name = &member.package.name;
                // Length-delimit components; escape non-kebab bytes and the
                // escape marker itself so renamed packages cannot collide.
                let mut id = String::new();
                for byte in name.bytes() {
                    if (byte.is_ascii_lowercase() && byte != b'x') || byte.is_ascii_digit()
                        || (byte == b'-' && !name.ends_with('-') && !name.contains("--")) {
                        id.push(char::from(byte));
                    } else {
                        id.push_str(&format!("x{byte:02x}"));
                    }
                }
                batch.batch_id.push_str(&format!("-{}-{id}", id.len()));
                batch.verify_cmd.push_str(&format!(" -p {name}"));
                batch.crates.push(name.clone());
                batch.error_count += failure.errors;
                batch.loc += member.loc;
                batch.unparsed_failure |= failure.unparsed_failure;
                downstream.extend(member.downstream.iter().map(String::as_str));
                paths.extend(ownership(member, &failure).map(str::to_owned));
                files.extend(failure.files);
                let slots = 5usize.saturating_sub(batch.sample_errors.len());
                batch.sample_errors.extend(failure.samples.into_iter().take(slots));
            }
            for name in &batch.crates { downstream.remove(name.as_str()); }
            batch.downstream_unblocked = downstream.len();
            batch.ownership_paths = paths.into_iter().collect();
            batch.affected_files = files.into_iter().collect();
            result.push(batch);
        }
        result.sort_by(|a, b| a.loc.cmp(&b.loc)
            .then_with(|| b.downstream_unblocked.cmp(&a.downstream_unblocked))
            .then_with(|| a.batch_id.cmp(&b.batch_id)));
        result
    }

    // read_workspace sorts by unique name, and needs is a BTreeSet.
    fn graph_fingerprint(packages: &[Package]) -> String {
        let graph = json::list(packages.iter().map(|p| {
            let needs = json::list(p.needs.iter().map(|name| json::text(name)));
            json!({"name": p.name, "dir": p.dir, "needs": needs})
        }));
        blaze_hex::Hex(&blaze_blake3::hash(json::to_string(&graph).as_bytes())).to_string()
    }

    #[derive(Default)]
    struct Checkpoint {
        graph_fingerprint: String,
        completed_layers: Vec<u64>,
        green_crates: BTreeSet<String>,
        halted_layer: Option<u64>,
    }

    impl Input for Checkpoint {
        const FIELDS: &'static [&'static str] = &["version", "graph_fingerprint", "completed_layers", "green_crates", "halted_layer"];

        fn parse(f: &Fields<'_>) -> Result<Self, InputError> {
            if f.int("version", None)? != 1 { return Err(InputError("unsupported checkpoint version".into())); }
            let completed = f.get("completed_layers").and_then(Value::as_list)
                .ok_or_else(|| InputError("missing or invalid completed_layers".into()))?;
            let mut completed_layers = Vec::new();
            for item in completed {
                completed_layers.push(number(item, "completed_layers")?);
            }
            let halted_layer = match f.get("halted_layer") {
                Some(Value::Null) => None,
                Some(n) => Some(number(n, "halted_layer")?),
                None => return Err(InputError("missing halted_layer".into())),
            };
            Ok(Self {
                graph_fingerprint: f.str("graph_fingerprint", None)?,
                completed_layers, green_crates: f.strs_required("green_crates")?.into_iter().collect(), halted_layer,
            })
        }
    }

    impl Checkpoint {
        fn validate(&self, fingerprint: &str, plan: &[Layer]) -> Result<(), String> {
            if self.graph_fingerprint != fingerprint {
                return Err("graph_fingerprint mismatch: workspace membership or dependencies changed".into());
            }
            let completed = self.completed_layers.len();
            let (prefix, unfinished) = plan.split_at_checked(completed)
                .ok_or("completed_layers exceeds workspace layer count")?;
            if !self.completed_layers.iter().copied().eq(prefix.iter().map(|layer| layer.index)) {
                return Err("completed_layers must be a contiguous prefix".into());
            }
            let mut extra: BTreeSet<_> = self.green_crates.iter().map(String::as_str).collect();
            for layer in prefix {
                for member in &layer.members {
                    let name = &member.package.name;
                    if !extra.remove(name.as_str()) {
                        return Err(format!("completed layer {} missing {name} in green_crates", layer.index));
                    }
                }
            }
            if let Some(index) = self.halted_layer {
                let Some(halted) = unfinished.first() else {
                    return Err(format!("halted_layer {index} after all layers completed"));
                };
                if index != halted.index {
                    return Err(format!("halted_layer {index} must be the next unfinished layer {completed}"));
                }
                let mut fully_green = true;
                for member in &halted.members {
                    if !extra.remove(member.package.name.as_str()) {
                        fully_green = false;
                    }
                }
                if fully_green {
                    return Err(format!("halted_layer {index} is already fully green"));
                }
            }
            if let Some(&name) = extra.first() {
                if let Some(layer) = unfinished.iter().find(|l| l.members.iter().any(|m| m.package.name == name)) {
                    return Err(format!("green_crates member {name} belongs to unchecked layer {}", layer.index));
                }
                return Err(format!("unknown green_crates member {name}"));
            }
            Ok(())
        }

        fn encode(&self) -> String {
            let green = json::list(self.green_crates.iter().map(|s| json::text(s)));
            json::to_string(&json!({
                "version": 1, "graph_fingerprint": self.graph_fingerprint, "completed_layers": self.completed_layers,
                "green_crates": green, "halted_layer": self.halted_layer,
            }))
        }

        fn load(path: &Path) -> Result<Option<Self>, InputError> {
            let bytes = match fs::read(path) {
                Ok(bytes) => bytes,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(InputError(format!("{}: {e}", path.display()))),
            };
            let value = json::parse_bytes(&bytes).map_err(|e| InputError(format!("{}: {e}", path.display())))?;
            input::of(&value, "").map(Some).map_err(|e| InputError(format!("{}: {}", path.display(), e.0)))
        }
    }

    pub(crate) struct Report {
        layers: Vec<Layer>,
        pub halted_layer: Option<u64>,
        planned: bool,
        pub batches: Vec<Batch>,
    }

    impl Layer {
        fn names(&self) -> Vec<&str> {
            self.members.iter().map(|m| m.package.name.as_str()).collect()
        }

        fn status(&self) -> &'static str {
            if !self.failed.is_empty() { "halted" }
            else if self.green.len() == self.members.len() { "green" }
            else { "planned" }
        }
    }

    // Match blaze-tab's value grammar, including the sparse-table sentinel.
    fn blaze_tab_str(text: &str) -> String {
        let mut bytes = text.bytes();
        if bytes.next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && bytes.all(|b| b.is_ascii_alphanumeric() || b"_./:-".contains(&b))
            && !matches!(text, "null" | "true" | "false" | "inf" | "nan" | "_")
        {
            return text.to_owned();
        }
        let mut out = String::from("\"");
        for ch in text.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                '\0' => out.push_str("\\0"),
                '\u{8}' => out.push_str("\\b"),
                '\u{c}' => out.push_str("\\f"),
                c if c.is_ascii_control() => out.push_str(&format!("\\u{{{:x}}}", u32::from(c))),
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }

    fn blaze_tab_list(values: &[impl AsRef<str>]) -> String {
        let items: Vec<_> = values.iter().map(|v| blaze_tab_str(v.as_ref())).collect();
        format!("[{}]", items.join(" "))
    }

    impl Report {
        pub(crate) fn halted(&self) -> bool { self.halted_layer.is_some() }

        pub(crate) fn green_crates(&self) -> impl Iterator<Item = &str> {
            self.layers.iter().flat_map(|layer| layer.green.iter().map(String::as_str))
        }

        pub(crate) fn status(&self) -> &'static str {
            if self.halted() { "halted" }
            else if self.planned || self.layers.iter().any(|l| l.status() != "green") { "planned" }
            else { "green" }
        }

        fn counts(&self) -> (usize, usize, usize) {
            self.layers.iter().fold((0, 0, 0), |(total, green, failed), l| {
                (total + l.members.len(), green + l.green.len(), failed + l.failed.len())
            })
        }

        fn json(&self) -> Value {
            let (total, green, failed) = self.counts();
            let layers = json::list(self.layers.iter().map(|l| {
                let metrics = json::list(l.members.iter().map(|m| json!({
                    "name": m.package.name, "loc": m.loc,
                    "kloc_tenths": m.loc / 100 + u64::from(m.loc % 100 >= 50),
                    "downstream_count": m.downstream.len(),
                })));
                json!({
                    "layer": l.index, "crates": l.names(), "green_crates": l.green,
                    "failed_crates": l.failed, "loc": l.loc, "status": l.status(), "metrics": metrics,
                })
            }));
            let batches = json::list(self.batches.iter().map(|b| json!({
                "batch_id": b.batch_id, "layer": b.layer, "crates": b.crates,
                "error_count": b.error_count, "loc": b.loc, "downstream_unblocked": b.downstream_unblocked,
                "affected_files": b.affected_files, "ownership_paths": b.ownership_paths,
                "unparsed_failure": b.unparsed_failure, "verify_cmd": b.verify_cmd, "sample_errors": b.sample_errors,
            })));
            json!({
                "version": 1, "status": self.status(), "halted_layer": self.halted_layer,
                "total_crates": total, "total_layers": self.layers.len(),
                "green_count": green, "failed_count": failed, "layers": layers, "batches": batches,
            })
        }

        pub(crate) fn render(&self, format: &str) -> String {
            let (total, green, failed) = self.counts();
            let status = self.status();
            if format == "text" {
                let mut out = format!("{status}: {green}/{total} crates green, {failed} failed");
                for layer in &self.layers {
                    out.push_str(&format!("\nLayer {} ({}): {}", layer.index, layer.status(), layer.names().join(", ")));
                }
                for batch in &self.batches {
                    out.push_str(&format!("\n{} ({} errors): {}", batch.batch_id, batch.error_count, batch.verify_cmd));
                }
                return out;
            }
            if format != "tab" { return json::to_string(&self.json()); }
            let halted = self.halted_layer.map_or_else(|| "null".to_owned(), |n| n.to_string());
            let mut out = format!(
                "{{status: {status} halted_layer: {halted} total_crates: {total} total_layers: {} green_count: {green} failed_count: {failed} layers: [",
                self.layers.len(),
            );
            if !self.layers.is_empty() {
                out.push_str("[layer crates green failed loc status];");
            }
            for l in &self.layers {
                out.push_str(&format!("\n  [{} {} {} {} {} {}]", l.index, blaze_tab_list(&l.names()),
                    blaze_tab_list(&l.green), blaze_tab_list(&l.failed), l.loc, l.status()));
            }
            out.push_str("] batches: [");
            if !self.batches.is_empty() {
                out.push_str("[batch_id layer crates errors loc downstream files verify_cmd];");
            }
            for b in &self.batches {
                out.push_str(&format!("\n  [{} {} {} {} {} {} {} {}]", blaze_tab_str(&b.batch_id), b.layer,
                    blaze_tab_list(&b.crates), b.error_count, b.loc, b.downstream_unblocked,
                    blaze_tab_list(&b.affected_files), blaze_tab_str(&b.verify_cmd)));
            }
            out.push_str("]}");
            out
        }
    }

    // The checker consumes one frontier and returns outcomes in input order.
    // No subsequent frontier becomes visible to it until publication succeeds.
    fn drive(
        options: &Options,
        plan: Vec<Layer>,
        mut state: Checkpoint,
        mut check: impl FnMut(&[&Member]) -> Result<Vec<Option<Failure>>, String>,
        mut publish: impl FnMut(&Checkpoint) -> Result<(), String>,
    ) -> Result<Report, String> {
        let mut report = Report {
            layers: plan, halted_layer: None, planned: options.plan_only, batches: Vec::new(),
        };
        for (index, layer) in report.layers.iter_mut().enumerate() {
            let complete = index < state.completed_layers.len();
            let active = !options.plan_only && report.halted_layer.is_none()
                && options.max_layer.is_none_or(|limit| layer.index <= limit);
            let mut pending = Vec::new();
            for member in &layer.members {
                let name = &member.package.name;
                if complete || state.green_crates.contains(name) {
                    layer.green.push(name.clone());
                } else {
                    pending.push(member);
                }
            }
            if complete || !active { continue; }
            let outcomes = if pending.is_empty() { Vec::new() } else { check(&pending)? };
            if pending.len() != outcomes.len() {
                return Err(format!("incomplete check results for layer {}", layer.index));
            }
            let mut failures = Vec::new();
            for (member, outcome) in pending.into_iter().zip(outcomes) {
                let name = &member.package.name;
                if let Some(issue) = outcome {
                    layer.failed.push(name.clone());
                    failures.push((member, issue));
                } else {
                    state.green_crates.insert(name.clone());
                }
            }
            layer.green = layer.members.iter().filter(|m| state.green_crates.contains(&m.package.name))
                .map(|m| m.package.name.clone()).collect();
            if failures.is_empty() {
                state.completed_layers.push(layer.index);
                state.halted_layer = None;
            } else {
                state.halted_layer = Some(layer.index);
                report.halted_layer = state.halted_layer;
                report.batches = batches(layer.index, failures, &options.blaze_bin);
            }
            publish(&state)?;
        }
        Ok(report)
    }

    fn write(path: &Path, data: &str) -> Result<(), String> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        atomic::write(path, data.as_bytes()).map_err(|e| format!("{}: {e}", path.display()))
    }

    // Check aliases before an atomic rename can replace the checkpoint or
    // the task file that the other driver still needs to read.
    fn canonical_dest(path: &Path) -> Result<PathBuf, String> {
        fn resolve(cur: &mut PathBuf, path: &Path, links: &mut u8) -> Result<(), String> {
            for part in path.components() {
                match part {
                    Component::CurDir => {}
                    Component::ParentDir => { cur.pop(); }
                    Component::RootDir | Component::Prefix(_) => cur.push(part.as_os_str()),
                    Component::Normal(name) => {
                        cur.push(name);
                        match fs::symlink_metadata(&*cur) {
                            Ok(meta) if meta.is_symlink() => {
                                *links = links.checked_sub(1)
                                    .ok_or_else(|| format!("too many symlinks at {}", cur.display()))?;
                                let target = fs::read_link(&*cur).map_err(|e| format!("{}: {e}", cur.display()))?;
                                cur.pop();
                                resolve(cur, &target, links)?;
                            }
                            Ok(_) => {}
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                            Err(e) => return Err(format!("{}: {e}", cur.display())),
                        }
                    }
                }
            }
            Ok(())
        }
        let absolute = if path.is_absolute() { path.to_owned() } else {
            std::env::current_dir().map_err(|e| format!("current directory: {e}"))?.join(path)
        };
        let mut resolved = PathBuf::new();
        resolve(&mut resolved, &absolute, &mut 32)?;
        Ok(resolved)
    }

    // Include missing components, for which the filesystem cannot report aliases.
    fn fold_path_key(path: &Path) -> String {
        // Canonical Latin-1 and Latin Extended-A decompositions grouped by mark.
        const ACCENTS: [(&str, &str, char); 13] = [
            ("àèìòù", "aeiou", '\u{0300}'),
            ("áéíóúýćĺńŕśź", "aeiouyclnrsz", '\u{0301}'),
            ("âêîôûĉĝĥĵŝŵŷ", "aeioucghjswy", '\u{0302}'),
            ("ãñõĩũ", "anoiu", '\u{0303}'),
            ("āēīōū", "aeiou", '\u{0304}'),
            ("ăĕğĭŏŭ", "aegiou", '\u{0306}'),
            ("ċėġż", "cegz", '\u{0307}'),
            ("äëïöüÿ", "aeiouy", '\u{0308}'),
            ("åů", "au", '\u{030a}'),
            ("őű", "ou", '\u{030b}'),
            ("čďěľňřšťž", "cdelnrstz", '\u{030c}'),
            ("çģķļņŗşţ", "cgklnrst", '\u{0327}'),
            ("ąęįų", "aeiu", '\u{0328}'),
        ];
        fn class(c: char) -> u8 {
            match c {
                '\u{0334}'..='\u{0338}' => 1,
                '\u{0321}' | '\u{0322}' | '\u{0327}' | '\u{0328}' => 202,
                '\u{031b}' => 216,
                '\u{0316}'..='\u{0319}' | '\u{031c}'..='\u{0320}' | '\u{0323}'..='\u{0326}'
                | '\u{0329}'..='\u{0333}' | '\u{0339}'..='\u{033c}' | '\u{0347}'..='\u{0349}'
                | '\u{034d}' | '\u{034e}' | '\u{0353}'..='\u{0356}' | '\u{0359}' | '\u{035a}' => 220,
                '\u{0315}' | '\u{031a}' | '\u{0358}' => 232,
                '\u{035c}' | '\u{035f}' | '\u{0362}' => 233,
                '\u{035d}' | '\u{035e}' | '\u{0360}' | '\u{0361}' => 234,
                '\u{0345}' => 240,
                '\u{034f}' => 0,
                '\u{0300}'..='\u{036f}' => 230,
                _ => 0,
            }
        }
        let mut chars = Vec::new();
        for c in path.to_string_lossy().to_lowercase().chars() {
            match c {
                'ß' => chars.extend(['s', 's']),
                '\u{0340}' => chars.push('\u{0300}'),
                '\u{0341}' => chars.push('\u{0301}'),
                '\u{0343}' => chars.push('\u{0313}'),
                '\u{0344}' => chars.extend(['\u{0308}', '\u{0301}']),
                'à'..='ž' => {
                    let pair = ACCENTS.iter().find_map(|&(letters, bases, mark)| {
                        letters.chars().zip(bases.chars())
                            .find_map(|(letter, base)| (letter == c).then_some([base, mark]))
                    });
                    if let Some(pair) = pair { chars.extend(pair); } else { chars.push(c); }
                }
                _ => chars.push(c),
            }
        }
        // Stable sorting preserves the order of equal-class marks between starters.
        for marks in chars.split_mut(|&c| class(c) == 0) {
            marks.sort_by_key(|&c| class(c));
        }
        chars.into_iter().collect()
    }

    pub(crate) fn execute(options: &Options) -> Result<Report, String> {
        execute_with(options, |root, pending| {
            let mut results = Vec::new();
            blaze_script::fan_out(options.max_parallel, pending, |member| {
                let name = &member.package.name;
                let ran = run(&[options.blaze_bin.as_str(), "check", "-p", name], root)
                    .map_err(|e| format!("checking {name}: {e}"))?;
                Ok((ran.status != 0).then(|| {
                    diagnostics(root, &format!("{}\n{}", ran.err(), ran.out()))
                }))
            }, |result| results.push(result));
            results.into_iter().collect()
        })
    }

    pub(crate) fn execute_all_green(options: &Options) -> Result<Report, String> {
        execute_with(options, |_, pending| Ok(pending.iter().map(|_| None).collect()))
    }

    fn execute_with(
        options: &Options,
        mut check: impl FnMut(&Path, &[&Member]) -> Result<Vec<Option<Failure>>, String>,
    ) -> Result<Report, String> {
        #[cfg(unix)]
        fn record_identity(path: &Path, identities: &mut BTreeSet<(u64, u64)>) -> Result<(), String> {
            use std::os::unix::fs::MetadataExt;
            match fs::metadata(path) {
                Ok(meta) => {
                    if !identities.insert((meta.dev(), meta.ino())) {
                        return Err(format!("converge output paths must be distinct: {}", path.display()));
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(format!("{}: {e}", path.display())),
            }
            Ok(())
        }

        let root = canonical_dir(Path::new(&options.root))?;
        let checkpoint = root.join(&options.checkpoint);
        let queue = root.join(&options.queue);
        let tab = options.tab_out.as_ref().map(|p| root.join(p));
        let tasks = options.sync_tasks.then(|| {
            options.file.as_deref().map_or_else(|| root.join("agents/tasks.json"), PathBuf::from)
        });
        let mut destinations = BTreeSet::new();
        #[cfg(unix)]
        let mut identities = BTreeSet::new();
        let outputs = || [&checkpoint, &queue].into_iter().chain(tab.iter()).chain(tasks.iter());
        for path in outputs() {
            let key = canonical_dest(path)?;
            if !destinations.insert(fold_path_key(&key)) {
                return Err(format!("converge output paths must be distinct: {}", path.display()));
            }
            #[cfg(unix)]
            record_identity(&key, &mut identities)?;
        }
        // A newly created name can expose aliases only the filesystem knows.
        // Refresh all identities because each atomic replacement changes the inode.
        #[cfg(unix)]
        let check_outputs = || {
            let mut live = BTreeSet::new();
            outputs().try_for_each(|path| record_identity(&canonical_dest(path)?, &mut live))
        };
        let (packages, dirs) = read_workspace(&root, true)?;
        let fingerprint = graph_fingerprint(&packages);
        let plan = layers(packages, |dir| source_lines(&root.join(dir), &dirs))?;
        let saved = if options.resume { Checkpoint::load(&checkpoint).map_err(|e| e.0)? } else { None };
        let state = if let Some(saved) = saved {
            saved.validate(&fingerprint, &plan).map_err(|e| format!("{}: {e}", checkpoint.display()))?;
            saved
        } else {
            Checkpoint { graph_fingerprint: fingerprint, ..Checkpoint::default() }
        };
        // Invalidate stale greens even if the first checker fails to start.
        if !options.resume && !options.plan_only {
            write(&checkpoint, &state.encode())?;
        }
        let report = drive(options, plan, state, |pending| check(&root, pending),
            |state| write(&checkpoint, &state.encode()))?;
        #[cfg(unix)]
        check_outputs()?;
        write(&queue, &report.render("json"))?;
        if let Some(path) = &tab {
            #[cfg(unix)]
            check_outputs()?;
            write(path, &report.render("tab"))?;
        }
        // The tasks driver syncs the task file after we return.
        #[cfg(unix)]
        if options.sync_tasks && !options.plan_only {
            check_outputs()?;
        }
        Ok(report)
    }

    /// Both front ends exercise the real workspace and persistence adapters,
    /// replacing only the checker. No external executable is needed.
    pub(crate) fn selftest_converge() -> Result<(), String> {
        let tmp = TempDir::new("bz-converge-").map_err(|e| e.to_string())?;
        let root = tmp.path();
        let path = root.to_str().ok_or("non-UTF-8 test directory")?;
        let flags = [
            "converge", "--resume", "--plan-only", "--root", path, "--print", "tab",
            "--max-parallel", "99", "--layer", "2", "--tab-out", "out.tab", "--blaze-bin", "blaze",
        ].map(str::to_owned);
        let mut opts = Options::cli(&flags, false).map_err(|e| e.0)?;
        if !opts.resume || !opts.plan_only || opts.format != "tab" || opts.max_parallel != 16
            || opts.max_layer != Some(2) || opts.root != path {
            return Err("converge CLI options".into());
        }
        let valid = Options::json(&json!({"command":"converge","max_parallel":0}), false).map_err(|e| e.0)?;
        if valid.max_parallel != 1 || valid.resume || valid.plan_only || valid.max_layer.is_some()
            || Options::json(&json!({"command":"converge","resum":true}), false).is_ok()
            || Options::json(&json!({"command":"converge","resume":"true"}), false).is_ok() {
            return Err("strict converge input".into());
        }
        write(&root.join("Cargo.toml"), r#"[workspace]
members = ["crates/*"]
exclude = ["crates/skip"]
[workspace.dependencies]
alias = { package = "a", path = "crates/a" }
"#)?;
        let dep = "[dependencies]\nalias.workspace = true\n";
        for (name, lines, extra) in [
            ("a", 1, "[dev-dependencies]\nh = { path = '../h' }\n"),
            ("b", 1, ""),
            ("c", 50, ""),
            ("d", 2, dep),
            ("e", 2, "[target.'cfg(unix)'.build-dependencies]\na = { path = '../a' }\n"),
            ("f", 1, dep),
            ("g", 4, dep),
            ("h", 1, "[dependencies]\nd = { path = '../d' }\ne = { path = '../e' }\n"),
            ("skip", 1, ""),
        ] {
            let dir = root.join("crates").join(name);
            write(&dir.join("Cargo.toml"), &format!("[package]\nname = \"{name}\"\n{extra}"))?;
            write(&dir.join("src/lib.rs"), &"//\n".repeat(lines))?;
        }
        for sub in ["target", "vendor", ".hidden"] {
            write(&root.join("crates/a").join(sub).join("bad.rs"), "ignored")?;
        }
        write(&root.join("crates/c/build.rs"), "no final newline")?;
        let checkpoint = root.join(".blaze/converge-checkpoint.json");
        let queue = root.join(".blaze/converge-queue.json");
        for (first, second) in [
            ("out.json", "OUT.json"),
            ("\u{00e9}.json", "\u{00c9}.json"),
            ("\u{00e9}.json", "e\u{0301}.json"),
            ("é\u{0327}.json", "e\u{0327}\u{0301}.json"),
            ("straße.json", "STRASSE.json"),
        ] {
            let flags = ["converge", "--root", path, "--queue", first, "--checkpoint", second]
                .map(str::to_owned);
            let collision = Options::cli(&flags, false).map_err(|e| e.0)?;
            if !execute_with(&collision, |_, _| Err("unexpected check".into()))
                .is_err_and(|e| e.contains("output paths must be distinct"))
                || root.join(first).exists() || root.join(second).exists() {
                return Err(format!("output aliases {first:?} and {second:?} must be rejected before writing"));
            }
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;

            // These names start absent and their decomposition is outside fold_path_key.
            let composed = "ḋ.json";
            let decomposed = "d\u{0307}.json";
            let flags = ["converge", "--root", path, "--checkpoint", composed, "--queue", "out/../d\u{0307}.json"]
                .map(str::to_owned);
            let unicode = Options::cli(&flags, false).map_err(|e| e.0)?;
            let outcome = execute_all_green(&unicode);
            let saved = Checkpoint::load(&root.join(composed)).map_err(|e| e.0)?
                .ok_or("missing Unicode checkpoint")?;
            if saved.completed_layers.len() != 3 || saved.green_crates.len() != 8 {
                return Err("Unicode checkpoint lost completed work".into());
            }
            let first = fs::metadata(root.join(composed)).map_err(|e| e.to_string())?;
            let second = fs::metadata(root.join(decomposed)).map_err(|e| e.to_string())?;
            if (first.dev(), first.ino()) == (second.dev(), second.ino()) {
                let created = root.join("out").try_exists().map_err(|e| e.to_string())?;
                if created { return Err("Unicode queue alias created its intermediate directory".into()); }
                if !outcome.is_err_and(|e| e.contains("converge output paths must be distinct")) {
                    return Err("Unicode queue alias must be refused after checkpoint publication".into());
                }
            } else if fs::read_to_string(root.join(decomposed)).map_err(|e| e.to_string())?
                != outcome?.render("json") {
                return Err("distinct Unicode queue did not contain the report".into());
            }
            write(&root.join("original.json"), "original")?;
            fs::hard_link(root.join("original.json"), root.join("linked.json")).map_err(|e| e.to_string())?;
            let flags = ["converge", "--root", path, "--queue", "original.json", "--checkpoint", "linked.json"]
                .map(str::to_owned);
            let collision = Options::cli(&flags, false).map_err(|e| e.0)?;
            if !execute_with(&collision, |_, _| Err("unexpected check".into()))
                .is_err_and(|e| e.contains("output paths must be distinct")) {
                return Err("hard-linked outputs must be rejected before writing".into());
            }
            std::os::unix::fs::symlink(root, root.join("alias")).map_err(|e| e.to_string())?;
            let tab = opts.tab_out.replace("alias/.blaze/converge-queue.json".into());
            if !execute_with(&opts, |_, _| Err("unexpected check".into()))
                .is_err_and(|e| e.contains("output paths must be distinct")) || queue.exists() {
                return Err("symlink alias of a nonexistent destination was accepted".into());
            }
            opts.tab_out = tab;
            fs::remove_file(root.join("alias")).map_err(|e| e.to_string())?;
            std::os::unix::fs::symlink("real", root.join("alias")).map_err(|e| e.to_string())?;
            let flags = ["converge", "--root", path, "--queue", "alias/out", "--checkpoint", "real/out"]
                .map(str::to_owned);
            let dangling = Options::cli(&flags, false).map_err(|e| e.0)?;
            if !execute_with(&dangling, |_, _| Err("unexpected check".into()))
                .is_err_and(|e| e.contains("output paths must be distinct")) || root.join("real").exists() {
                return Err("dangling parent alias must be rejected before writing".into());
            }
            std::os::unix::fs::symlink("alias", root.join("real")).map_err(|e| e.to_string())?;
            if !canonical_dest(&root.join("alias/out")).is_err_and(|e| e.contains("too many symlinks")) {
                return Err("destination symlink cycle must exhaust the link budget".into());
            }
            for link in ["alias", "real"] {
                fs::remove_file(root.join(link)).map_err(|e| e.to_string())?;
            }
            let linked = root.join("linked");
            write(&linked.join("Cargo.toml"), "[workspace]\nmembers=['alias','caller','other','sub/other']\n")?;
            write(&linked.join("sub/real/Cargo.toml"), "[package]\nname='library'\n")?;
            write(&linked.join("other/Cargo.toml"), "[package]\nname='decoy'\n")?;
            write(&linked.join("sub/other/Cargo.toml"), "[package]\nname='other'\n")?;
            write(&linked.join("caller/Cargo.toml"),
                "[package]\nname='caller'\n[dependencies]\nlibrary={path='../sub/real'}\n\
                 other={path='../alias/../other'}\n")?;
            std::os::unix::fs::symlink("sub/real", linked.join("alias")).map_err(|e| e.to_string())?;
            let packages = super::workspace(&linked)?;
            if !packages.iter().any(|p| p.name == "caller" && p.needs.contains("library")
                && p.needs.contains("other") && !p.needs.contains("decoy")) {
                return Err("symlinked dependencies must resolve to their filesystem targets".into());
            }
        }
        let plan = execute_with(&opts, |_, _| Err("checker called during planning".into()))?;
        let [leaves, middle, top] = plan.layers.as_slice() else { return Err("expected three layers".into()) };
        if leaves.names() != ["a", "b", "c"] || middle.names() != ["f", "d", "e", "g"] || top.names() != ["h"]
            || leaves.loc != 53 || !leaves.members.first().is_some_and(|m| m.downstream.len() == 5)
            || checkpoint.exists() || plan.status() != "planned" {
            return Err(format!("wrong converge plan: {}", plan.render("json")));
        }
        let plan_json = plan.json();
        let largest_leaf = plan_json.get("layers").and_then(Value::as_list).and_then(|rows| rows.first())
            .and_then(|row| row.get("metrics")).and_then(Value::as_list).and_then(|rows| rows.last());
        if largest_leaf.and_then(|m| m.get("kloc_tenths")).and_then(Value::as_u64) != Some(1) {
            return Err("51 lines must round to one tenth of a KLOC".into());
        }
        let [a, b, c] = leaves.members.as_slice() else { return Err("expected three leaves".into()) };
        let bridge = batches(0, vec![
            (a, diagnostics(root, "no span")),
            (b, diagnostics(root, "other.rs:1:2: error: bad")),
            (c, diagnostics(root, "error: bad\n--> crates/a/src/lib.rs:1:1\n--> other.rs:3:4")),
        ], "blaze");
        if !matches!(bridge.as_slice(), [batch] if batch.verify_cmd == "blaze check -p a -p b -p c") {
            return Err("a late overlap must merge both earlier batches".into());
        }
        let parsed = diagnostics(root, &format!(
            "error[E0001]: bad\n --> {path}/crates/./a/src/lib.rs:1:2\nshared.rs:4:9: error: bad\nerror: aborting due to 4 previous errors"));
        if parsed.errors != 4 || parsed.samples.len() != 2
            || parsed.files != BTreeSet::from(["crates/a/src/lib.rs".to_owned(), "shared.rs".to_owned()])
            || diagnostics(root, &"error: oops\n".repeat(7)).samples.len() != 5 {
            return Err("diagnostic count, samples or spans".into());
        }
        let manifest = diagnostics(root, "Cargo.toml:7:1: error[E001]: bad manifest\n\
            --> inputs/schema.txt:2:3\nwarning: unrelated\n--> warn.rs:1:1\n\
            error: could not compile package\nerror: build failed\nerror: process didn't exit successfully");
        if manifest.errors != 1 || manifest.unparsed_failure
            || manifest.files != BTreeSet::from(["Cargo.toml".to_owned(), "inputs/schema.txt".to_owned()])
            || diagnostics(root, "error: aborting due to 1 previous error").errors != 1
            || diagnostics(root, "aborting due to 3 previous errors").errors != 3 {
            return Err("diagnostic severity, manifest or abort summary".into());
        }
        for secondary in [
            "warning: secondary", "warning[unused]: secondary", "note: secondary",
            "note[types]: secondary", "help: secondary", "help[types]: secondary",
            "= note: secondary", "= help: secondary", "u7eys  warning[lint]  warn.rs:1:2  bad",
            "u7eys  note[types]  note.rs:2:3  bad", "u7eys  help[types]  help.rs:3:4  bad",
            "u7eys  note[types]: secondary", "u7eys  help[types]: secondary",
            "u7eys  warning[unused]: secondary",
        ] {
            let native = diagnostics(root, &format!(
                "u7eys  error[types]  Cargo.toml:7:1  bad\n{secondary}\n --> secondary.rs:1:2"));
            if native.errors != 1 || native.files != BTreeSet::from(["Cargo.toml".to_owned()]) {
                return Err(format!("native error location or secondary span leaked after {secondary}"));
            }
        }
        let inline = diagnostics(root, "error[types]  a.rs:1:2  bad\nb.rs:2:3: error[types] bad\nerror  c.rs:3:4  bad");
        if inline.errors != 3 || inline.files != BTreeSet::from(["a.rs".to_owned(), "b.rs".to_owned(), "c.rs".to_owned()]) {
            return Err("Blaze inline locations before and after the badge".into());
        }
        for (line, file) in [
            ("error src/β.rs:7 missing item", Some("src/β.rs")),
            ("u7eys  error[types]  crates/my crate/src/lib.rs:7:1  bad", Some("crates/my crate/src/lib.rs")),
            ("error crates/my crate/src/lib.rs:7 missing item", Some("crates/my crate/src/lib.rs")),
            ("u7eys  error[types]  src/lib.rs:7  missing item", Some("src/lib.rs")),
            ("src/lib.rs:7: error: missing item", Some("src/lib.rs")),
            ("u7eys  error[types]  bad", None),
        ] {
            let parsed = diagnostics(root, line);
            if parsed.errors != 1 || parsed.unparsed_failure || parsed.files != file.into_iter().map(str::to_owned).collect() {
                return Err(format!("wrong error count or location for {line}"));
            }
        }
        if diagnostics(root, "warning: unused\nerror rates\nsome error occurred").errors != 0 {
            return Err("warning or prose counted as an error".into());
        }
        let unknown = diagnostics(root, "\nchecker crashed\n\nsome error occurred\nthird\nfourth\nfifth\nsixth");
        if !unknown.unparsed_failure || unknown.errors != 0 || !unknown.files.is_empty()
            || unknown.samples != ["checker crashed", "some error occurred", "third", "fourth", "fifth"] {
            return Err("unparsed checker failure must retain samples without invented diagnostics".into());
        }
        opts.plan_only = false;
        let mut calls = Vec::new();
        let stopped = execute_with(&opts, |root, pending| {
            let mut results = Vec::new();
            for member in pending {
                let name = &member.package.name;
                calls.push(name.clone());
                let output = match name.as_str() {
                    "d" | "e" => Some("error: broken\n --> shared.rs:1:2"),
                    "f" => Some("src error file.rs:7:1: warning: bad"),
                    "h" => return Err("checked past halted layer".into()),
                    "a" | "b" | "c" | "g" => None,
                    other => return Err(format!("unexpected crate {other}")),
                };
                results.push(output.map(|s| diagnostics(root, s)));
            }
            Ok(results)
        })?;
        let [single, pair] = stopped.batches.as_slice() else { return Err("expected two batches".into()) };
        if calls != ["a", "b", "c", "f", "d", "e", "g"] || stopped.halted_layer != Some(1)
            || single.verify_cmd != "blaze check -p f" || !single.affected_files.is_empty()
            || single.ownership_paths != ["crates/f"] || !single.unparsed_failure || single.error_count != 0
            || pair.ownership_paths != ["crates/d", "crates/e", "shared.rs"] || pair.unparsed_failure
            || pair.verify_cmd != "blaze check -p d -p e"
            || pair.error_count != 2 || pair.loc != 4 || pair.downstream_unblocked != 1
            || single.ownership_paths.iter().any(|a| pair.ownership_paths.iter().any(|b| paths_conflict(a, b))) {
            return Err(format!("wrong convergence batches: {}", stopped.render("json")));
        }
        let tab = fs::read_to_string(root.join("out.tab")).map_err(|e| e.to_string())?;
        let data = input::read(queue.to_str().ok_or("non-UTF-8 queue")?).map_err(|e| e.0)?;
        let Some([unknown, shared]) = data.get("batches").and_then(Value::as_list) else {
            return Err("expected two persisted fix batches".into());
        };
        if data.get("version").and_then(Value::as_u64) != Some(1)
            || data.get("status").and_then(Value::as_str) != Some("halted")
            || data.get("green_count").and_then(Value::as_u64) != Some(4)
            || data.get("failed_count").and_then(Value::as_u64) != Some(3)
            || data.get("halted_layer").and_then(Value::as_u64) != Some(1)
            || !data.get("layers").and_then(Value::as_list).is_some_and(|v| v.len() == 3)
            || unknown.get("unparsed_failure").and_then(Value::as_bool) != Some(true)
            || unknown.get("error_count").and_then(Value::as_u64) != Some(0)
            || shared.get("unparsed_failure").and_then(Value::as_bool) != Some(false)
            || !shared.get("ownership_paths").and_then(Value::as_list).is_some_and(|paths|
                paths.iter().filter_map(Value::as_str).eq(["crates/d", "crates/e", "shared.rs"]))
            || tab != stopped.render("tab")
            || tab != concat!(
                "{status: halted halted_layer: 1 total_crates: 8 total_layers: 3 green_count: 4 failed_count: 3 ",
                "layers: [[layer crates green failed loc status];\n",
                "  [0 [a b c] [a b c] [] 53 green]\n",
                "  [1 [f d e g] [g] [f d e] 9 halted]\n",
                "  [2 [h] [] [] 1 planned]] batches: [[batch_id layer crates errors loc downstream files verify_cmd];\n",
                "  [converge-l1-1-f 1 [f] 0 1 0 [] \"blaze check -p f\"]\n",
                "  [converge-l1-1-d-1-e 1 [d e] 2 4 1 [shared.rs] \"blaze check -p d -p e\"]]}",
            ) {
            return Err("queue or tab schema".into());
        }
        let empty = Report { layers: Vec::new(), halted_layer: None, planned: true, batches: Vec::new() };
        if empty.render("tab") != "{status: planned halted_layer: null total_crates: 0 total_layers: 0 green_count: 0 failed_count: 0 layers: [] batches: []}"
            || blaze_tab_list(&["a:b", "a,b", "a b", "null", "_", "", "0x[ff]", "\"\\\n\r\t\0"])
                != r#"[a:b "a,b" "a b" "null" "_" "" "0x[ff]" "\"\\\n\r\t\0"]"#
        {
            return Err("blaze-tab empty tables or string escaping".into());
        }
        let saved = Checkpoint::load(&checkpoint).map_err(|e| e.0)?.ok_or("missing checkpoint")?;
        if saved.completed_layers != [0] || saved.halted_layer != Some(1) || !saved.green_crates.contains("g")
            || !stopped.green_crates().eq(["a", "b", "c", "g"]) {
            return Err("lost partial layer".into());
        }
        let all = stopped.layers.iter().flat_map(Layer::names).map(str::to_owned).collect();
        for (completed_layers, green_crates, halted_layer, reason) in [
            (vec![], all, Some(0), "halted_layer 0 is already fully green"),
            (vec![], BTreeSet::from(["a", "b", "c"].map(str::to_owned)), Some(0), "fully green"),
            (vec![], BTreeSet::from(["d".to_owned()]), Some(0), "unchecked layer 1"),
            (vec![0], saved.green_crates.clone(), None, "unchecked layer 1"),
            (vec![], BTreeSet::new(), Some(1), "next unfinished layer"),
            (vec![0, 1, 2, 3], BTreeSet::new(), None, "exceeds workspace layer count"),
            (vec![0], BTreeSet::new(), None, "missing a in green_crates"),
            (vec![1], BTreeSet::new(), None, "contiguous prefix"),
            (vec![], BTreeSet::from(["missing".to_owned()]), None, "unknown green_crates member"),
            (vec![], BTreeSet::new(), Some(3), "halted_layer"),
            (vec![0], saved.green_crates.clone(), Some(0), "halted_layer"),
        ] {
            let tampered = Checkpoint {
                graph_fingerprint: saved.graph_fingerprint.clone(), completed_layers, green_crates, halted_layer,
            };
            write(&checkpoint, &tampered.encode())?;
            if !execute_with(&opts, |_, _| Err("unexpected check".into()))
                .is_err_and(|e| e.contains(reason)) {
                return Err(format!("resume failed to reject {reason}"));
            }
        }
        write(&checkpoint, &saved.encode())?;
        calls.clear();
        opts.max_layer = Some(1);
        let partial = execute_with(&opts, |_, pending| {
            calls.extend(pending.iter().map(|m| m.package.name.clone()));
            Ok(pending.iter().map(|_| None).collect())
        })?;
        if calls != ["f", "d", "e"] || partial.counts() != (8, 7, 0) {
            return Err("resume must skip green crates and respect layer cap".into());
        }
        opts.max_layer = None;
        let green = execute_with(&opts, |_, pending| {
            let [last] = pending else { return Err("expected only final crate".into()) };
            if last.package.name != "h" { return Err("rechecked a completed layer".into()); }
            Ok(vec![None])
        })?;
        if green.status() != "green" || green.counts() != (8, 8, 0) {
            return Err("resume did not converge".into());
        }
        opts.resume = false;
        if !execute_with(&opts, |_, _| Err("checker failed to start".into()))
            .is_err_and(|e| e == "checker failed to start") {
            return Err("fresh run must propagate the layer 0 execution error".into());
        }
        let reset = Checkpoint::load(&checkpoint).map_err(|e| e.0)?.ok_or("missing fresh checkpoint")?;
        if reset.graph_fingerprint != saved.graph_fingerprint || !reset.completed_layers.is_empty()
            || !reset.green_crates.is_empty() || reset.halted_layer.is_some() {
            return Err("fresh run must clear the previous green checkpoint".into());
        }
        opts.resume = true;
        opts.max_layer = Some(0);
        calls.clear();
        execute_with(&opts, |_, pending| {
            calls.extend(pending.iter().map(|m| m.package.name.clone()));
            Ok(pending.iter().map(|_| None).collect())
        })?;
        if calls != ["a", "b", "c"] {
            return Err("resume must recheck layer 0 after a fresh execution error".into());
        }
        opts.max_layer = None;
        write(&root.join("crates/leaf/Cargo.toml"), "[package]\nname='leaf'\n")?;
        if !execute_with(&opts, |_, _| Err("unexpected check".into()))
            .is_err_and(|e| e.contains("graph_fingerprint mismatch")) {
            return Err("resume accepted a new workspace leaf".into());
        }
        write(&checkpoint, "{")?;
        if !Checkpoint::load(&checkpoint).is_err_and(|e| e.0.contains("converge-checkpoint.json")) {
            return Err("corrupt checkpoint must be named".into());
        }
        write(&root.join("crates/a/Cargo.toml"), "[package]\nname='a'\n[dependencies]\nd={path='../d'}\n")?;
        if !layers(read_workspace(root, true)?.0, |_| Ok(0)).is_err_and(|e| e.ends_with("cycle: a, d")) {
            return Err("normal cycle must name only cyclic crates".into());
        }
        let nested = root.join("nested");
        write(&nested.join("Cargo.toml"), "[package]\nname='a'\n[workspace]\nmembers=['crates/*']\n")?;
        write(&nested.join("src/lib.rs"), "// root\n")?;
        write(&nested.join("crates/leaf/Cargo.toml"), "[package]\nname='b'\n")?;
        write(&nested.join("crates/leaf/src/lib.rs"), "// leaf\n// leaf\n")?;
        for (caller, dep, dir) in [("one", "a", "../.."), ("two", "b", "../leaf")] {
            write(&nested.join(format!("crates/{caller}/Cargo.toml")),
                &format!("[package]\nname='{caller}'\n[dependencies]\n{dep}={{path='{dir}'}}\n"))?;
        }
        opts.root = nested.to_str().ok_or("non-UTF-8 nested workspace")?.to_owned();
        opts.plan_only = true;
        let nested_plan = execute_with(&opts, |_, _| Err("unexpected check".into()))?;
        let [first, _] = nested_plan.layers.as_slice() else { return Err("missing caller layer".into()) };
        let [a, b] = first.members.as_slice() else { return Err("missing root or leaf".into()) };
        if a.package.dir != "." || a.loc != 1 || b.loc != 2 {
            return Err("root LOC must exclude nested members".into());
        }
        let merged = batches(0, vec![(a, Failure::default()), (b, Failure::default())], "blaze");
        if !matches!(merged.as_slice(), [batch] if batch.downstream_unblocked == 2
            && batch.ownership_paths == ["*", "crates/leaf"]) {
            return Err("merged root and leaf must unblock both distinct callers".into());
        }
        #[cfg(unix)]
        {
            fs::rename(nested.join("crates/leaf"), nested.join("real")).map_err(|e| e.to_string())?;
            for (target, alias) in [("../real", "crates/leaf"), ("src", "duplicate"), ("..", "src/back")] {
                std::os::unix::fs::symlink(target, nested.join(alias)).map_err(|e| e.to_string())?;
            }
            let aliased = execute_with(&opts, |_, _| Err("unexpected check".into()))?;
            if !aliased.layers.first().is_some_and(|layer| {
                layer.members.iter().map(|m| (m.package.name.as_str(), m.loc)).eq([("a", 1), ("b", 2)])
            }) {
                return Err("symlinked member and source aliases must count each directory once".into());
            }
        }
        Ok(())
    }
}

pub(crate) use converge::selftest_converge;
