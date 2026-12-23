//! Lean source, proof and axiom checks for the gate. Generates docs/plan/proofs.md.

#![forbid(unsafe_code)]

const DOC: &str = r#"lean_gate: blaze's Lean proofs, held by the gate (rule verified-compiler;
docs/plan/design/formal-verification.md). A proof nothing rebuilds is a claim: this builds both
Lake packages with the pinned Lean, asks Lean which axioms each named theorem rests on, and holds
the sources and the list people read to what is checked in.

    blaze run -q -p scripts --bin lean_gate -- '{"command": "check"}'
    blaze run -q -p scripts --bin lean_gate -- '{"command": "sources"}'
    blaze run -q -p scripts --bin lean_gate -- '{"command": "write"}'
    blaze run -q -p scripts --bin lean_gate -- selftest

The input is one JSON object:

    command   sources  what needs no Lean (the `scripts` job, seconds): tools/lean/theorems.json is well
                       formed, every theorem it names is stated in the module it names, no
                       Lean source says `sorry`, `admit`,
                       `native_decide`, `decide +native`, `axiom`, `partial def` or
                       `debug.skipKernelTC` outside comments unless tools/lean/theorems.json's `allow`
                       lists that file and word, the two packages pin one toolchain,
                       tools/lean/analysis/lake-manifest.json is checked in and pins Mathlib at
                       lakefile.toml's `rev`, and docs/plan/proofs.md is what `write` writes
              check    `sources`, then with the pinned `lake`: `lake build` in tools/lean/; in
                       tools/lean/analysis `lake exe cache get` (Mathlib's prebuilt files: Mathlib is
                       never compiled) and `lake build`; neither log may say `declaration uses
                       'sorry'`; then one generated Lean file per package runs `#print axioms` on
                       each theorem of tools/lean/theorems.json, and each must exist and rest on nothing
                       but the axioms the file allows (`propext`, `Classical.choice`,
                       `Quot.sound`). Prints the table
              write    regenerate docs/plan/proofs.md
    root      the checkout (".")
    lake      the pinned toolchain's `lake`, an absolute path; empty for the one elan keeps for
              tools/lean/lean-toolchain's pin (`~/.elan/toolchains/<pin>/bin/lake`). Never PATH
    packages  which packages `check` builds: `core` (tools/lean/) and `analysis` (tools/lean/analysis); both
    out       where the verdict goes, when given

tools/lean/theorems.json is the one list of what blaze claims is proved:

    axioms    the axioms a theorem may rest on
    allow     `{path, word, why}`: a source that may say a refused word
    theorems  `{name, package, module, says, row}`: the theorem's full name, its package, the
              module that states it, what it says in words (one line), and the heading
              docs/plan/proofs.md lists it under

`tools/lean/analysis/lake-manifest.json` is checked in, so Mathlib's own dependencies are pinned too
(lakefile.toml pins Mathlib alone). It is written by `lake update` in tools/lean/analysis with the pinned
toolchain, and only then: the gate never runs `lake update`, so a build never resolves anything.
"#;

#[path = "thirdparty/atomic.rs"]
mod atomic;

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    time::Instant,
};

use blaze_script::{
    TempDir, Value, fail,
    input::{self, Fields, Input, InputError},
    json,
    pyfmt::{py_str, repr_str, repr_strs},
    pyjson::dumps,
    pystr::{is_space, is_word, rstrip, splitlines, strip},
    read_text,
    regex::Regex,
    run, toml, universal_newlines,
};

const SCRIPT: &str = "lean_gate";
const LIST: &str = "tools/lean/theorems.json";
const PAGE: &str = "docs/plan/proofs.md";
const MANIFEST: &str = "tools/lean/analysis/lake-manifest.json";
/// A package's name, its directory, and the directories its modules are found under, in order.
const PACKAGES: [(&str, &str, &[&str]); 2] =
    [("core", "tools/lean", &["tools/lean", "crates/blaze-core/lean", "crates/blaze-std/lean"]), ("analysis", "tools/lean/analysis", &["tools/lean/analysis"])];
const SORRY: &str = "declaration uses 'sorry'";

fn package_dir(package: &str) -> &'static str {
    PACKAGES.iter().find(|(name, _, _)| *name == package).map_or("", |(_, dir, _)| dir)
}

/// How a refused word is found: `sorry` and `admit` need a lookbehind and a lookahead, which the
/// regex crate has not, so they are matched by hand.
enum Find {
    /// Python's `(?<![\w.'])<word>(?![\w'])`.
    Bare(&'static str),
    /// The text itself, anywhere.
    Text(&'static str),
    Re(Regex),
}

impl Find {
    /// Where each match starts, as `finditer` finds them.
    fn starts(&self, code: &str) -> Vec<usize> {
        match self {
            Find::Bare(word) => code
                .match_indices(word)
                .filter(|(at, _)| {
                    let before = code.get(..*at).and_then(|s| s.chars().next_back());
                    let after = code.get(at + word.len()..).and_then(|s| s.chars().next());
                    !before.is_some_and(|c| is_word(c) || c == '.' || c == '\'')
                        && !after.is_some_and(|c| is_word(c) || c == '\'')
                })
                .map(|(at, _)| at)
                .collect(),
            Find::Text(text) => code.match_indices(text).map(|(at, _)| at).collect(),
            Find::Re(re) => re.find_iter(code).map(|m| m.start()).collect(),
        }
    }

    fn found_in(&self, code: &str) -> bool {
        !self.starts(code).is_empty()
    }
}

struct Patterns {
    /// What no proof may say, outside comments: each defeats the kernel's check or adds to what
    /// is trusted.
    refused: Vec<(&'static str, Find)>,
    axioms: Regex,
    no_axioms: Regex,
    name: Regex,
    statement_end: Regex,
}

impl Patterns {
    fn new() -> Patterns {
        let re = |pattern: &str| Regex::new(pattern).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
        Patterns {
            refused: vec![
                ("sorry", Find::Bare("sorry")),
                ("admit", Find::Bare("admit")),
                ("native_decide", Find::Text("native_decide")),
                ("decide +native", Find::Re(re(r"\+native\b"))),
                ("axiom", Find::Re(re(r"(?m)^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\s"))),
                ("partial def", Find::Re(re(r"\bpartial\s+def\b"))),
                ("debug.skipKernelTC", Find::Text("skipKernelTC")),
            ],
            axioms: re(r"'([^'\s]+)' depends on axioms: \[([^\]]*)\]"),
            no_axioms: re(r"'([^'\s]+)' does not depend on any axioms"),
            // Python's `NAME.match`: its `$` also matches before a last newline.
            name: re(r"\A[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*\n?\z"),
            statement_end: re(r"(?m)\s*:=|\s+where\s*$"),
        }
    }

    fn find(&self, word: &str) -> Option<&Find> {
        self.refused.iter().find(|(it, _)| *it == word).map(|(_, find)| find)
    }
}

#[derive(Debug, Clone)]
struct Theorem {
    name: String,
    package: String,
    module: String,
    says: String,
    row: String,
}

impl Input for Theorem {
    const FIELDS: &'static [&'static str] = &["name", "package", "module", "says", "row"];

    fn parse(f: &Fields<'_>) -> Result<Theorem, InputError> {
        Ok(Theorem {
            name: f.str("name", None)?,
            package: f.one_of("package", &["core", "analysis"], None)?,
            module: f.str("module", None)?,
            says: f.str("says", None)?,
            row: f.str("row", None)?,
        })
    }
}

#[derive(Debug, Clone)]
struct Allow {
    path: String,
    word: String,
}

impl Input for Allow {
    const FIELDS: &'static [&'static str] = &["path", "word", "why"];

    fn parse(f: &Fields<'_>) -> Result<Allow, InputError> {
        let (path, word) = (f.str("path", None)?, f.str("word", None)?);
        // `why` is for people; it is read for its refusals.
        f.str("why", None)?;
        Ok(Allow { path, word })
    }
}

struct Listed {
    axioms: Vec<String>,
    theorems: Vec<Theorem>,
    allow: Vec<Allow>,
}

impl Input for Listed {
    const FIELDS: &'static [&'static str] = &["axioms", "theorems", "allow"];

    fn parse(f: &Fields<'_>) -> Result<Listed, InputError> {
        Ok(Listed { axioms: f.strs_required("axioms")?, theorems: f.objects("theorems", true)?, allow: f.objects("allow", false)? })
    }
}

struct Args {
    command: String,
    root: String,
    lake: String,
    packages: Vec<String>,
    out: String,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "root", "lake", "packages", "out"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of("command", &["sources", "check", "write"], None)?,
            root: f.str("root", Some("."))?,
            lake: f.str("lake", Some(""))?,
            packages: f.ones_of("packages", &["core", "analysis"], &["core", "analysis"])?,
            out: f.str("out", Some(""))?,
        })
    }
}

/// Per theorem, the axioms Lean printed for it, in the order first printed (a Python dict).
type Said = Vec<(String, Vec<String>)>;

fn said_set(said: &mut Said, name: &str, axioms: Vec<String>) {
    match said.iter_mut().find(|(it, _)| it == name) {
        Some(slot) => slot.1 = axioms,
        None => said.push((name.to_owned(), axioms)),
    }
}

fn said_get<'s>(said: &'s Said, name: &str) -> Option<&'s Vec<String>> {
    said.iter().find(|(it, _)| it == name).map(|(_, axioms)| axioms)
}

/// Lean source with its comments (`--` to the line's end, `/- .. -/` nested) and the insides of
/// its string literals blanked; newlines stay, so a line number holds.
fn without_comments(text: &str) -> String {
    let mut chars = text.chars().peekable();
    let mut out = String::with_capacity(text.len());
    let mut depth = 0usize;
    while let Some(ch) = chars.next() {
        if ch == '/' && chars.next_if_eq(&'-').is_some() {
            depth = depth.checked_add(1).unwrap_or_else(|| fail(SCRIPT, "Lean comment nesting overflow"));
        } else if depth > 0 {
            if ch == '-' && chars.next_if_eq(&'/').is_some() {
                depth -= 1;
            } else {
                out.push(if ch == '\n' { '\n' } else { ' ' });
            }
        } else if ch == '-' && chars.next_if_eq(&'-').is_some() {
            if chars.any(|c| c == '\n') {
                out.push('\n');
            }
        } else if ch == '"' {
            out.push('"');
            while let Some(c) = chars.next() {
                if c == '"' {
                    out.push('"');
                    break;
                }
                let literal = if c == '\\' { chars.next().unwrap_or(' ') } else { c };
                out.push(if literal == '\n' { '\n' } else { ' ' });
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn refused_words(p: &Patterns, path: &str, text: &str, allow: &[Allow]) -> Vec<String> {
    let code = without_comments(text);
    let allowed: BTreeSet<&str> = allow.iter().filter(|a| a.path == path).map(|a| a.word.as_str()).collect();
    let mut out = Vec::new();
    for (word, find) in &p.refused {
        if allowed.contains(word) {
            continue;
        }
        for start in find.starts(&code) {
            let prefix = code.get(..start).unwrap_or_else(|| fail(SCRIPT, &format!("{path}: invalid match offset {start}")));
            let line = prefix.matches('\n').count() + 1;
            out.push(format!("{path}:{line}: `{word}`: a proof may not say it (allowed only by an entry of {LIST}'s `allow`)"));
        }
    }
    out
}

fn module_path(root: &Path, t: &Theorem) -> Option<PathBuf> {
    let (_, _, unders) = PACKAGES.iter().find(|(name, _, _)| *name == t.package)?;
    unders
        .iter()
        .map(|under| root.join(under).join(format!("{}.lean", t.module.replace('.', "/"))))
        .find(|path| path.is_file())
}

/// The statement of `name` as its module states it: from `theorem` up to its `:=` or `where`.
/// The module may state it by a suffix of its full name (inside a namespace); the longest wins.
fn statement(p: &Patterns, text: &str, name: &str) -> Option<String> {
    for short in std::iter::successors(Some(name), |&s| s.split_once('.').map(|(_, rest)| rest)) {
        // Python's `^theorem <short>(?=[\s:({\[])` in multiline mode.
        let needle = format!("theorem {short}");
        let found = text.match_indices(&needle).find_map(|(start, _)| {
            let line_start = start == 0 || text.get(..start)?.ends_with('\n');
            let next = text.get(start + needle.len()..)?.chars().next()?;
            (line_start && (is_space(next) || matches!(next, ':' | '(' | '{' | '['))).then_some(start)
        });
        let Some(start) = found else { continue };
        let rest = text.get(start..)?;
        let said = match p.statement_end.find(rest) {
            Some(end) => rest.get(..end.start())?,
            None => rest,
        };
        return Some(rstrip(said).to_owned());
    }
    None
}

fn lean_sources(root: &Path) -> Vec<String> {
    let argv = ["git", "ls-files", "-z", "-co", "--exclude-standard", "--", "tools/lean/*.lean", "crates/*.lean"];
    let listed = match run(&argv, root) {
        Ok(ran) if ran.status == 0 => String::from_utf8(ran.stdout).unwrap_or_else(|e| fail(SCRIPT, &format!("git ls-files: {e}"))),
        Ok(ran) => fail(SCRIPT, &format!("`{}` exited {}: {}", argv.join(" "), ran.status, ran.err().trim())),
        Err(e) => fail(SCRIPT, &e),
    };
    let mut out: Vec<String> = listed.split_terminator('\0').filter(|it| !it.contains("/.lake/")).map(str::to_owned).collect();
    out.sort();
    out
}

fn mathlib_rev(lakefile: &str) -> Result<String, String> {
    let data = toml::parse(lakefile).map_err(|e| format!("lakefile.toml is not TOML: {}", e.display(lakefile)))?;
    for need in data.get("require").and_then(toml::Value::as_list).into_iter().flatten() {
        if need.get("name").and_then(toml::Value::as_str) == Some("mathlib") {
            return match need.get("rev") {
                None => Ok(String::new()),
                Some(rev) => match rev.as_str() {
                    Some(rev) => Ok(rev.to_owned()),
                    None => Err(format!("lakefile.toml's mathlib `rev` is {}, not a string", rev.kind())),
                },
            };
        }
    }
    Ok(String::new())
}

/// Python's name for the type of a JSON value.
fn py_type(value: &Value) -> &'static str {
    match value {
        Value::Null => "NoneType",
        Value::Bool(_) => "bool",
        Value::Float(_) => "float",
        Value::Int(_) => "int",
        Value::Text(_) => "str",
        Value::List(_) => "list",
        Value::Map(_) => "dict",
        // JSON reads no bytes.
        Value::Bytes(_) => "bytes",
    }
}

/// `value[key]` as Python indexes what `json.loads` gave: its `KeyError` or `TypeError` words.
fn py_index<'v>(value: &'v Value, key: &str) -> Result<&'v Value, String> {
    match value {
        Value::Map(map) => map.get(key).ok_or_else(|| repr_str(key)),
        Value::List(_) => Err("list indices must be integers or slices, not str".to_owned()),
        Value::Text(_) => Err("string indices must be integers, not 'str'".to_owned()),
        Value::Null | Value::Bool(_) | Value::Float(_) | Value::Int(_) | Value::Bytes(_) => {
            Err(format!("'{}' object is not subscriptable", py_type(value)))
        }
    }
}

/// Whether Python counts the value false.
fn falsy(value: &Value) -> bool {
    match value {
        Value::Null => true,
        Value::Bool(b) => !b,
        Value::Int(n) => n.as_i64() == Some(0) || n.as_u64() == Some(0),
        Value::Float(f) => *f == 0.0,
        Value::Text(s) => s.is_empty(),
        Value::Bytes(b) => b.is_empty(),
        Value::List(items) => items.is_empty(),
        Value::Map(map) => map.is_empty(),
    }
}

/// `{p["name"]: p.get("rev", "") for p in json.loads(manifest)["packages"]}`, or the words of
/// the exception it raised. Stricter than `json.loads`: a key given twice is refused (Python
/// kept the last); Lake writes none.
fn pinned_of(manifest: &str) -> Result<Vec<(Value, Value)>, String> {
    let data: Value = json::parse(manifest).map_err(|e| e.to_string())?;
    let packages = py_index(&data, "packages")?;
    let items: Vec<Value> = match packages {
        Value::List(items) => items.iter().cloned().collect(),
        Value::Map(map) => map.iter().map(|(k, _)| json::text(k)).collect(),
        Value::Text(s) => s.chars().map(|c| json::text(c.encode_utf8(&mut [0; 4]))).collect(),
        Value::Null | Value::Bool(_) | Value::Float(_) | Value::Int(_) | Value::Bytes(_) => {
            return Err(format!("'{}' object is not iterable", py_type(packages)));
        }
    };
    let mut pinned: Vec<(Value, Value)> = Vec::new();
    for item in &items {
        let name = py_index(item, "name")?.clone();
        if matches!(name, Value::List(_) | Value::Map(_)) {
            return Err(format!("unhashable type: '{}'", py_type(&name)));
        }
        let rev = item.get("rev").cloned().unwrap_or_else(|| json::text(""));
        match pinned.iter_mut().find(|(it, _)| *it == name) {
            Some(slot) => slot.1 = rev,
            None => pinned.push((name, rev)),
        }
    }
    Ok(pinned)
}

/// The checked-in manifest pins Mathlib at the commit lakefile.toml names.
fn manifest_problems(lakefile: &str, manifest: Option<&str>) -> Result<Vec<String>, String> {
    let want = mathlib_rev(lakefile)?;
    if want.is_empty() {
        return Ok(vec!["tools/lean/analysis/lakefile.toml requires no `mathlib` with a `rev`".to_owned()]);
    }
    let Some(manifest) = manifest else {
        return Ok(vec![format!(
            "{MANIFEST} is not checked in: in tools/lean/analysis, with the pinned toolchain, run `lake update` \
             (it resolves Mathlib and its dependencies and writes the file), then commit it"
        )]);
    };
    let pinned = match pinned_of(manifest) {
        Ok(pinned) => pinned,
        Err(e) => return Ok(vec![format!("{MANIFEST} is not a Lake manifest: {e}")]),
    };
    let mathlib = pinned.iter().find(|(name, _)| name.as_str() == Some("mathlib")).map(|(_, rev)| rev);
    if mathlib.and_then(Value::as_str) != Some(want.as_str()) {
        let at = mathlib.map_or_else(|| "None".to_owned(), py_str);
        return Ok(vec![format!(
            "{MANIFEST} pins mathlib at `{at}` and lakefile.toml at `{want}`: run `lake update` in tools/lean/analysis and commit the manifest"
        )]);
    }
    let mut sorted: Vec<(String, &Value)> = pinned.iter().map(|(name, rev)| (py_str(name), rev)).collect();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(sorted
        .into_iter()
        .filter(|(name, rev)| falsy(rev) && name != "blaze")
        .map(|(name, _)| format!("{MANIFEST}: `{name}` has no pinned commit"))
        .collect())
}

fn list_problems(p: &Patterns, listed: &Listed) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let twice: BTreeSet<&str> = listed.theorems.iter().map(|t| t.name.as_str()).filter(|&name| !seen.insert(name)).collect();
    out.extend(twice.iter().map(|n| format!("{LIST}: `{n}` is listed twice")));
    for t in &listed.theorems {
        if !p.name.is_match(&t.name) || !p.name.is_match(&t.module) {
            out.push(format!("{LIST}: `{}` in `{}`: a name is dotted identifiers", t.name, t.module));
        }
        if strip(&t.says).is_empty() || t.says.contains('\n') {
            out.push(format!("{LIST}: `{}` says nothing in one line", t.name));
        }
    }
    if listed.axioms.is_empty() {
        out.push(format!("{LIST}: `axioms` is empty: say which axioms a theorem may rest on"));
    }
    out
}

/// The order of the page's rows: Python's `(r[:1], int(r[1:]) if r[1:].isdigit() else 0)`.
fn row_key(row: &str) -> (Option<char>, usize, &str) {
    let mut chars = row.chars();
    let first = chars.next();
    let rest = chars.as_str();
    // Compare decimal magnitudes without bounding the suffix to a machine integer.
    let digits = if rest.bytes().all(|b| b.is_ascii_digit()) { rest.trim_start_matches('0') } else { "" };
    (first, digits.len(), digits)
}

fn page(listed: &Listed, statements: &[(String, String)]) -> String {
    let mut by_row: Vec<(&str, Vec<&Theorem>)> = Vec::new();
    let mut indices = BTreeMap::new();
    for t in &listed.theorems {
        let idx = indices.entry(t.row.as_str()).or_insert_with(|| {
            let index = by_row.len();
            by_row.push((t.row.as_str(), Vec::new()));
            index
        });
        let (_, group) = by_row.get_mut(*idx).unwrap_or_else(|| fail(SCRIPT, "missing theorem row"));
        group.push(t);
    }
    let statements: BTreeMap<&str, &str> = statements.iter().map(|(name, text)| (name.as_str(), text.as_str())).collect();
    let axioms: Vec<String> = listed.axioms.iter().map(|a| format!("`{a}`")).collect();
    let counts: Vec<String> = PACKAGES
        .iter()
        .map(|(name, dir, _)| format!("{} in `{dir}`", listed.theorems.iter().filter(|t| t.package == *name).count()))
        .collect();
    let mut lines: Vec<String> = vec![
        "---".to_owned(),
        "status: current".to_owned(),
        "summary: Every theorem blaze claims is proved in Lean, with its statement as its module states it and its \
         group (its `row` in tools/lean/theorems.json); generated by scripts/src/bin/lean_gate.rs from tools/lean/theorems.json, and held by the gate to the axioms listed."
            .to_owned(),
        "---".to_owned(),
        "# Proofs".to_owned(),
        String::new(),
        "<!-- Generated by scripts/src/bin/lean_gate.rs from tools/lean/theorems.json and the Lean sources: edit those, then run `write`. -->"
            .to_owned(),
        String::new(),
        "What blaze has proved in Lean, grouped by each theorem's `row` in tools/lean/theorems.json. The gate".to_owned(),
        "(`scripts/src/bin/lean_gate.rs`, command `check`) builds `tools/lean/` and `tools/lean/analysis` with the pinned Lean,".to_owned(),
        "refuses a `sorry` anywhere, and requires each theorem here to exist and to rest on no axiom but".to_owned(),
        format!("{}. What each proof still trusts is in", axioms.join(", ")),
        "[formal-verification.md](design/formal-verification.md) (\"The trusted base\"). A change to this file".to_owned(),
        "in a pull request is a theorem added, restated or dropped.".to_owned(),
        String::new(),
        format!("{} theorems: {}.", listed.theorems.len(), counts.join(", ")),
        String::new(),
    ];
    by_row.sort_by(|a, b| row_key(a.0).cmp(&row_key(b.0)));
    for (row, theorems) in by_row {
        lines.extend([format!("## {row}"), String::new()]);
        for t in theorems {
            let said = statements.get(t.name.as_str()).copied().unwrap_or("-- not found in its module");
            lines.extend([
                format!("**`{}`** (`{}`, `{}`): {}", t.name, t.module, package_dir(&t.package), t.says),
                String::new(),
                "```lean".to_owned(),
                said.to_owned(),
                "```".to_owned(),
                String::new(),
            ]);
        }
    }
    lines.join("\n").trim_end_matches('\n').to_owned() + "\n"
}

fn read_list(root: &Path) -> Listed {
    input::parse::<Listed>(&root.join(LIST).display().to_string(), SCRIPT)
}

/// A file's text, or the script ends naming it (the Python raised there).
fn text_of(path: &Path) -> String {
    read_text(path).unwrap_or_else(|| fail(SCRIPT, &format!("{} could not be read as UTF-8 text", path.display())))
}

/// What is wrong that needs no Lean, and each theorem's statement.
fn sources(p: &Patterns, root: &Path, listed: &Listed) -> (Vec<String>, Vec<(String, String)>) {
    let mut wrong = list_problems(p, listed);
    let mut statements: Vec<(String, String)> = Vec::new();
    for t in &listed.theorems {
        let said = module_path(root, t).and_then(|path| statement(p, &text_of(&path), &t.name));
        match said {
            None => wrong.push(format!("{LIST}: `{}` is not stated in `{}` ({})", t.name, t.module, package_dir(&t.package))),
            Some(said) => statements.push((t.name.clone(), said)),
        }
    }
    for path in lean_sources(root) {
        wrong.extend(refused_words(p, &path, &text_of(&root.join(&path)), &listed.allow));
    }
    for a in &listed.allow {
        let full = root.join(&a.path);
        let text = if full.is_file() { text_of(&full) } else { String::new() };
        if !p.find(&a.word).is_some_and(|find| find.found_in(&without_comments(&text))) {
            wrong.push(format!("{LIST}: `allow` lets {} say `{}`, which it does not say: remove the entry", a.path, a.word));
        }
    }
    let pins: Vec<(&str, String)> =
        PACKAGES.iter().map(|(name, dir, _)| (*name, strip(&text_of(&root.join(dir).join("lean-toolchain"))).to_owned())).collect();
    if pins.iter().map(|(_, pin)| pin).collect::<BTreeSet<_>>().len() != 1 {
        let shown: Vec<String> = pins.iter().map(|(name, pin)| format!("{}: {}", repr_str(name), repr_str(pin))).collect();
        wrong.push(format!("the packages pin different toolchains: {{{}}}", shown.join(", ")));
    }
    let manifest = root.join(MANIFEST);
    let manifest = if manifest.is_file() { Some(text_of(&manifest)) } else { None };
    match manifest_problems(&text_of(&root.join("tools/lean/analysis/lakefile.toml")), manifest.as_deref()) {
        Ok(problems) => wrong.extend(problems),
        Err(e) => fail(SCRIPT, &format!("tools/lean/analysis/lakefile.toml is not TOML: {e}")),
    }
    (wrong, statements)
}

/// The Lean file that asks, per theorem, which axioms it rests on.
fn axioms_file(theorems: &[&Theorem]) -> String {
    let modules: BTreeSet<&str> = theorems.iter().map(|t| t.module.as_str()).collect();
    let mut lines: Vec<String> = modules.iter().map(|m| format!("import {m}")).collect();
    lines.push(String::new());
    lines.extend(theorems.iter().map(|t| format!("#print axioms {}", t.name)));
    lines.join("\n") + "\n"
}

/// Per theorem, the axioms Lean printed for it.
fn axioms_said(p: &Patterns, output: &str) -> Said {
    let mut said = Said::new();
    for found in p.axioms.captures_iter(output) {
        let (Some(name), Some(list)) = (found.get(1), found.get(2)) else {
            fail(SCRIPT, "missing theorem name or axiom list in Lean output");
        };
        let axioms = list.as_str().split(',').map(strip).filter(|a| !a.is_empty()).map(str::to_owned).collect();
        said_set(&mut said, name.as_str(), axioms);
    }
    for found in p.no_axioms.captures_iter(output) {
        let Some(name) = found.get(1) else { fail(SCRIPT, "missing theorem name in Lean output") };
        said_set(&mut said, name.as_str(), Vec::new());
    }
    said
}

fn axiom_problems(theorems: &[&Theorem], said: &Said, allowed: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for t in theorems {
        let Some(got) = said_get(said, &t.name) else {
            out.push(format!(
                "`{}`: Lean printed no axioms for it: it does not exist in `{}`, or the module did not load",
                t.name, t.module
            ));
            continue;
        };
        let extra: Vec<&str> = got.iter().map(String::as_str).filter(|a| *a == "sorryAx" || !allowed.iter().any(|it| it == a)).collect();
        if !extra.is_empty() {
            let named: Vec<String> = extra.iter().map(|a| format!("`{a}`")).collect();
            let sorry = if extra.contains(&"sorryAx") { ": it is not proved (`sorryAx` is a `sorry`)" } else { "" };
            out.push(format!("`{}` rests on {}, beyond {}{sorry}", t.name, named.join(", "), allowed.join(", ")));
        }
    }
    out
}

/// The last `n` characters of `text`, as Python's `text[-n:]`.
fn tail(text: &str, n: usize) -> &str {
    let Some(last) = n.checked_sub(1) else { return "" };
    let Some((start, _)) = text.char_indices().nth_back(last) else { return text };
    text.get(start..).unwrap_or_else(|| fail(SCRIPT, "invalid log tail boundary"))
}

fn lake_run(argv: &[String], cwd: &Path) -> (i32, String) {
    let start = Instant::now();
    let args: Vec<&str> = argv.iter().map(String::as_str).collect();
    let Some((_, command)) = args.split_first() else { fail(SCRIPT, "missing lake executable") };
    let done = run(&args, cwd).unwrap_or_else(|e| fail(SCRIPT, &e));
    let took = start.elapsed().as_secs_f64();
    println!("{SCRIPT}: `{}` in {}: exit {}, {took:.0} s", command.join(" "), cwd.display(), done.status);
    (done.status, universal_newlines(done.out()) + &universal_newlines(done.err()))
}

/// Whether Mathlib's prebuilt `.olean` cache is already populated under
/// `<analysis>/.lake/packages/mathlib/.lake/build` (e.g. restored from `actions/cache`).
fn mathlib_cache_present(analysis_dir: &Path) -> bool {
    const MAX_DEPTH: usize = 5;
    const MAX_DIRS: usize = 256;
    let root = analysis_dir.join(".lake/packages/mathlib/.lake/build");
    let mut stack = vec![(root, 0usize)];
    let mut visited = 0usize;
    while let Some((dir, depth)) = stack.pop() {
        if depth > MAX_DEPTH || visited >= MAX_DIRS {
            continue;
        }
        visited += 1;
        let entries = match std::fs::read_dir(&dir) {
            Ok(entries) => entries,
            Err(e) if depth == 0 && e.kind() == std::io::ErrorKind::NotFound => return false,
            Err(e) => fail(SCRIPT, &format!("cannot list {}: {e}", dir.display())),
        };
        for entry in entries {
            let entry = entry.unwrap_or_else(|e| fail(SCRIPT, &format!("cannot read entry in {}: {e}", dir.display())));
            let path = entry.path();
            let kind = entry.file_type().unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", path.display())));
            if kind.is_file() && path.extension().is_some_and(|e| e == "olean") {
                return true;
            }
            if kind.is_dir() && depth < MAX_DEPTH {
                stack.push((path, depth + 1));
            }
        }
    }
    false
}

fn build(root: &Path, lake: &Path, package: &str) -> Vec<String> {
    let dir = package_dir(package);
    let cwd = root.join(dir);
    let lake = lake.to_str().unwrap_or_else(|| fail(SCRIPT, "lake path is not UTF-8")).to_owned();
    let mut steps = vec![vec![lake.clone(), "build".to_owned()]];
    if package == "analysis" {
        if mathlib_cache_present(&cwd) {
            println!("{SCRIPT}: Mathlib .olean cache already populated in {dir}; skipping `lake exe cache get`");
        } else {
            steps.insert(0, vec![lake.clone(), "exe".to_owned(), "cache".to_owned(), "get".to_owned()]);
        }
    }
    for argv in steps {
        let (code, log) = lake_run(&argv, &cwd);
        if code != 0 {
            let Some((_, command)) = argv.split_first() else { fail(SCRIPT, "missing lake executable") };
            return vec![format!("`lake {}` in {dir} failed ({code}):\n{}", command.join(" "), tail(&log, 6000))];
        }
        if log.contains(SORRY) {
            let lines: Vec<&str> = splitlines(&log).into_iter().filter(|line| line.contains(SORRY)).collect();
            let shown: Vec<&str> = lines.iter().take(20).copied().collect();
            return vec![format!("`lake build` in {dir}: {} declarations use `sorry`:\n{}", lines.len(), shown.join("\n"))];
        }
    }
    Vec::new()
}

fn axioms(p: &Patterns, root: &Path, lake: &Path, package: &str, listed: &Listed) -> (Vec<String>, Said) {
    let theorems: Vec<&Theorem> = listed.theorems.iter().filter(|t| t.package == package).collect();
    if theorems.is_empty() {
        return (Vec::new(), Said::new());
    }
    let (code, log) = {
        let tmp = TempDir::new("lean-gate-").unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
        let file = tmp.path().join("Axioms.lean");
        if let Err(e) = std::fs::write(&file, axioms_file(&theorems)) {
            fail(SCRIPT, &blaze_script::os_error(&e, &file.display().to_string()));
        }
        let argv = [
            lake.to_str().unwrap_or_else(|| fail(SCRIPT, "lake path is not UTF-8")).to_owned(),
            "env".to_owned(), "lean".to_owned(),
            file.to_str().unwrap_or_else(|| fail(SCRIPT, "axioms path is not UTF-8")).to_owned(),
        ];
        lake_run(&argv, &root.join(package_dir(package)))
    };
    let said = axioms_said(p, &log);
    let mut wrong = axiom_problems(&theorems, &said, &listed.axioms);
    if code != 0 {
        wrong.push(format!("Lean exited {code}, reporting on {}'s axioms file:\n{}", package_dir(package), tail(&log, 3000)));
    }
    (wrong, said)
}

fn table(listed: &Listed, said: &Said) -> String {
    // Formatting widths must fit in u16. Longer names still print in full.
    let width = listed.theorems.iter().map(|t| t.name.chars().count()).max().unwrap_or(0).min(usize::from(u16::MAX));
    let mut rows = vec![format!("{:<width$}  row  axioms", "theorem")];
    for t in &listed.theorems {
        let got = match said_get(said, &t.name) {
            None => "not asked".to_owned(),
            Some(got) if got.is_empty() => "none".to_owned(),
            Some(got) => got.join(", "),
        };
        rows.push(format!("{:<width$}  {:<3}  {got}", t.name, t.row));
    }
    rows.join("\n")
}

/// Use the explicit absolute path or elan's installation for tools/lean/lean-toolchain.
fn lake_of(given: &str, root: &Path, home: &Path) -> PathBuf {
    if !given.is_empty() {
        if !Path::new(given).is_absolute() {
            fail(SCRIPT, &format!("`lake` is `{given}`: give the pinned toolchain's lake by an absolute path"));
        }
        return PathBuf::from(given);
    }
    let pin = strip(&text_of(&root.join("tools/lean/lean-toolchain"))).to_owned();
    let lake = home.join(".elan/toolchains").join(pin.replace('/', "--").replace(':', "---")).join("bin/lake");
    if !lake.is_file() {
        fail(
            SCRIPT,
            &format!(
                "no `{}` (the toolchain tools/lean/lean-toolchain pins, `{pin}`): install it, or give `lake` by an absolute path",
                lake.display()
            ),
        );
    }
    lake
}

fn main_with(p: &Patterns, it: &Args) {
    let root: PathBuf =
        std::fs::canonicalize(&it.root).unwrap_or_else(|e| fail(SCRIPT, &format!("{}: {e}", it.root)));
    let listed = read_list(&root);
    let (mut wrong, statements) = sources(p, &root, &listed);
    let path = root.join(PAGE);
    let rendered = page(&listed, &statements);
    if it.command == "write" {
        if !wrong.is_empty() {
            fail(SCRIPT, &wrong.join("\n"));
        }
        if let Err(e) = atomic::write(&path, rendered.as_bytes()) {
            fail(SCRIPT, &blaze_script::os_error(&e, &path.display().to_string()));
        }
        return;
    }
    if read_text(&path).as_deref() != Some(rendered.as_str()) {
        wrong.push(format!("{PAGE} is stale: run {SCRIPT} with command `write` and commit it"));
    }
    let mut said = Said::new();
    if it.command == "check" && it.packages.is_empty() {
        wrong.push("check requires at least one Lean package".to_owned());
    }
    if it.command == "check" && wrong.is_empty() {
        let home = match std::env::var_os("HOME") {
            Some(path) if !path.is_empty() => PathBuf::from(path),
            Some(_) | None if !it.lake.is_empty() => PathBuf::new(),
            Some(_) | None => fail(SCRIPT, "HOME is missing or empty, give an absolute lake path"),
        };
        let lake = lake_of(&it.lake, &root, &home);
        for package in &it.packages {
            wrong.extend(build(&root, &lake, package));
            if !wrong.is_empty() {
                break;
            }
            let (its, heard) = axioms(p, &root, &lake, package, &listed);
            wrong.extend(its);
            for (name, axioms) in heard {
                said_set(&mut said, &name, axioms);
            }
        }
        println!("{}", table(&listed, &said));
    }
    if !it.out.is_empty() {
        let detail = wrong.first().map_or("", |w| splitlines(w).first().copied().unwrap_or(""));
        let verdict = if wrong.is_empty() { "pass" } else { "fail" };
        if let Err(e) = atomic::write(Path::new(&it.out), outcomes(verdict, detail).as_bytes()) {
            fail(SCRIPT, &blaze_script::os_error(&e, &it.out));
        }
    }
    if !wrong.is_empty() {
        let lines: Vec<String> = wrong.iter().map(|w| format!("{SCRIPT}: {w}")).collect();
        eprintln!("{}", lines.join("\n"));
        std::process::exit(1);
    }
    let asked = if it.command == "sources" {
        "sources hold".to_owned()
    } else {
        format!("{} theorems rest on the allowed axioms alone", said.len())
    };
    println!("{SCRIPT}: ok: {asked}");
}

/// The `out` file: `json.dumps` of the one outcome and a newline (`pyjson`, the bytes the Python
/// script wrote).
fn outcomes(verdict: &str, detail: &str) -> String {
    dumps(&json!({"outcomes": [{"name": "lean-gate", "verdict": verdict, "detail": detail}]})) + "\n"
}

// The self-test.

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

/// `repr` of an optional string, as the selftest's messages print it.
fn repr_opt(it: Option<&str>) -> String {
    it.map_or_else(|| "None".to_owned(), repr_str)
}

/// `repr` of a `Said`, a dict of tuples.
fn repr_said(said: &Said) -> String {
    let items: Vec<String> = said
        .iter()
        .map(|(name, axioms)| {
            let inner: Vec<String> = axioms.iter().map(|a| repr_str(a)).collect();
            let tuple = if let [one] = inner.as_slice() { format!("({one},)") } else { format!("({})", inner.join(", ")) };
            format!("{}: {tuple}", repr_str(name))
        })
        .collect();
    format!("{{{}}}", items.join(", "))
}

fn theorem(name: &str, package: &str, module: &str, says: &str, row: &str) -> Theorem {
    Theorem { name: name.to_owned(), package: package.to_owned(), module: module.to_owned(), says: says.to_owned(), row: row.to_owned() }
}

fn problems_or_fail(it: Result<Vec<String>, String>) -> Vec<String> {
    it.unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e))
}

fn selftest(p: &Patterns) {
    let code = without_comments("def a := 1 -- sorry here\n/- sorry /- nested sorry -/ still -/ def b := \"sorry \\\" sorry\"\nexact x\n");
    expect(
        !code.contains("sorry") && code.contains("def b") && code.matches('\n').count() == 3,
        &format!("comments and strings are blanked: {}", repr_str(&code)),
    );
    let none: &[Allow] = &[];
    expect(
        refused_words(p, "A.lean", "theorem t : True := by\n  sorry\n", none).first().is_some_and(|w| w.starts_with("A.lean:2: `sorry`")),
        "a sorry is refused, by line",
    );
    expect(
        refused_words(p, "A.lean", "-- sorry\n/-- no sorry -/\ntheorem t : True := trivial\n", none).is_empty(),
        "a sorry in a comment is not one",
    );
    expect(
        refused_words(p, "A.lean", "theorem sorry_free : True := trivial\ndef x := Foo.sorry'\n", none).is_empty(),
        "a name holding the word is not one",
    );
    for (text, word) in [
        ("example : 1 = 1 := by native_decide\n", "native_decide"),
        ("example : 1 = 1 := by decide +native\n", "decide +native"),
        ("axiom choice : False\n", "axiom"),
        ("private axiom c : False\n", "axiom"),
        ("partial def f : Nat := f\n", "partial def"),
        ("example : True := by admit\n", "admit"),
        ("set_option debug.skipKernelTC true\n", "debug.skipKernelTC"),
    ] {
        expect(
            refused_words(p, "A.lean", text, none).iter().any(|w| w.contains(&format!("`{word}`"))),
            &format!("`{word}` is refused in {}", repr_str(text)),
        );
    }
    expect(
        refused_words(p, "A.lean", "theorem t (h : axiom_free) : True := trivial\n", none).is_empty(),
        "`axiom` inside a line is not a declaration",
    );
    let allow = [Allow { path: "A.lean".to_owned(), word: "partial def".to_owned() }];
    expect(refused_words(p, "A.lean", "partial def f : Nat := f\n", &allow).is_empty(), "an allowed word in its file passes");
    expect(!refused_words(p, "B.lean", "partial def f : Nat := f\n", &allow).is_empty(), "and in no other file");

    let text = "namespace Blaze.Mir\n\n/-- Doc. -/\ntheorem run_mono (prog : Program) :\n    ∀ (n k : Nat), run prog (n + k) = r := by\n  intro n\n\n\
                theorem State.read_write_other (st : State) : a = b := rfl\n\ntheorem run_monotone : True := trivial\n\
                theorem sound : Rewrite.AllSound where\n  a := b\n";
    let mono = statement(p, text, "Blaze.Mir.run_mono");
    expect(
        mono.as_deref() == Some("theorem run_mono (prog : Program) :\n    ∀ (n k : Nat), run prog (n + k) = r"),
        &repr_opt(mono.as_deref()),
    );
    expect(
        statement(p, text, "Blaze.Mir.State.read_write_other").as_deref() == Some("theorem State.read_write_other (st : State) : a = b"),
        "a dotted suffix",
    );
    expect(
        statement(p, text, "Blaze.Mir.sound").as_deref() == Some("theorem sound : Rewrite.AllSound"),
        "a structure instance ends at `where`",
    );
    expect(statement(p, text, "Blaze.Mir.run_mon").is_none(), "a prefix of another name is not it");

    let theorems = [
        theorem("Blaze.Mir.run_mono", "core", "Blaze.Mir.Run", "a run that ends, ends the same with more fuel", "V6"),
        theorem("Blaze.Mir.Opt.validate_sound", "core", "Blaze.Mir.Opt.Validate", "an accepted pair runs alike", "V8"),
    ];
    let refs: Vec<&Theorem> = theorems.iter().collect();
    let axioms_allowed: Vec<String> = ["propext", "Classical.choice", "Quot.sound"].map(str::to_owned).to_vec();
    let listed = Listed { axioms: axioms_allowed.clone(), theorems: theorems.to_vec(), allow: Vec::new() };
    let file = axioms_file(&refs);
    expect(
        file == "import Blaze.Mir.Opt.Validate\nimport Blaze.Mir.Run\n\n#print axioms Blaze.Mir.run_mono\n#print axioms Blaze.Mir.Opt.validate_sound\n",
        &file,
    );
    let said = axioms_said(
        p,
        "'Blaze.Mir.run_mono' depends on axioms: [propext,\n Classical.choice]\n'Blaze.Mir.Opt.validate_sound' does not depend on any axioms\n",
    );
    let mut sorted = said.clone();
    sorted.sort();
    expect(
        sorted
            == [
                ("Blaze.Mir.Opt.validate_sound".to_owned(), Vec::new()),
                ("Blaze.Mir.run_mono".to_owned(), vec!["propext".to_owned(), "Classical.choice".to_owned()]),
            ],
        &repr_said(&said),
    );
    expect(axiom_problems(&refs, &said, &listed.axioms).is_empty(), "the three axioms and none are allowed");
    let sorried = axioms_said(p, "'Blaze.Mir.run_mono' depends on axioms: [sorryAx]\n");
    let wrong = axiom_problems(&refs, &sorried, &listed.axioms);
    expect(
        matches!(wrong.as_slice(), [first, second] if first.contains("`sorryAx`") && second.contains("printed no axioms")),
        &format!("a sorry and a missing theorem: {}", repr_strs(&wrong)),
    );
    let [run_mono, _] = &theorems;
    let native = axioms_said(p, "'Blaze.Mir.run_mono' depends on axioms: [propext, Lean.ofReduceBool]\n");
    expect(
        axiom_problems(&[run_mono], &native, &listed.axioms).first().is_some_and(|w| w.contains("`Lean.ofReduceBool`")),
        "native evaluation is refused",
    );
    let shown = table(&listed, &said);
    expect(shown.contains("Blaze.Mir.run_mono") && shown.contains("none"), &shown);

    let both = list_problems(p, &listed);
    expect(both.is_empty(), &repr_strs(&both));
    let twice = Listed { axioms: axioms_allowed.clone(), theorems: vec![run_mono.clone(), run_mono.clone()], allow: Vec::new() };
    expect(list_problems(p, &twice).iter().any(|w| w.contains("listed twice")), "a theorem listed twice");
    let bare = Listed { axioms: Vec::new(), theorems: theorems.to_vec(), allow: Vec::new() };
    expect(list_problems(p, &bare).iter().any(|w| w.contains("`axioms` is empty")), "no allowed axioms is a problem");

    let lakefile = "[[require]]\nname = \"mathlib\"\ngit = \"https://x\"\nrev = \"abc\"\n\n[[require]]\nname = \"blaze\"\npath = \"..\"\n";
    let rev = mathlib_rev(lakefile).unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e));
    expect(rev == "abc", &rev);
    let first = |problems: Vec<String>, says: &str| problems.first().is_some_and(|w| w.contains(says));
    expect(first(problems_or_fail(manifest_problems(lakefile, None)), "is not checked in"), "a missing manifest is a problem");
    let good = dumps(&json!({"packages": [{"name": "mathlib", "rev": "abc"}, {"name": "batteries", "rev": "d"}, {"name": "blaze", "type": "path"}]}));
    let held = problems_or_fail(manifest_problems(lakefile, Some(&good)));
    expect(held.is_empty(), &repr_strs(&held));
    let moved = dumps(&json!({"packages": [{"name": "mathlib", "rev": "abd"}]}));
    expect(
        first(problems_or_fail(manifest_problems(lakefile, Some(&moved))), "pins mathlib at `abd`"),
        "a manifest at another commit is a problem",
    );
    expect(first(problems_or_fail(manifest_problems(lakefile, Some("{}"))), "not a Lake manifest"), "a file that is no manifest is a problem");

    let text = page(&listed, &[("Blaze.Mir.run_mono".to_owned(), "theorem run_mono : True".to_owned())]);
    expect(
        text.contains("## V6\n\n**`Blaze.Mir.run_mono`** (`Blaze.Mir.Run`, `tools/lean`): a run that ends")
            && text.contains("```lean\ntheorem run_mono : True\n```"),
        &text,
    );
    expect(text.contains("2 theorems: 2 in `tools/lean`, 0 in `tools/lean/analysis`.") && text.contains("-- not found in its module"), &text);
    let given = input::parse::<Args>(r#"{"command": "check", "packages": ["core"]}"#, SCRIPT);
    let packages: Vec<String> = given.packages.iter().map(|it| repr_str(it)).collect();
    let tuple = if let [one] = packages.as_slice() { format!("({one},)") } else { format!("({})", packages.join(", ")) };
    expect(
        given.root == "." && given.lake.is_empty() && given.packages == ["core"],
        &format!(
            "the input: Input(command={}, root={}, lake={}, packages={tuple}, out={})",
            repr_str(&given.command),
            repr_str(&given.root),
            repr_str(&given.lake),
            repr_str(&given.out)
        ),
    );
    let extra = input::read(r#"{"command": "check", "packges": ["core"]}"#).and_then(|it| input::of::<Args>(&it, ""));
    expect(
        extra.as_ref().is_err_and(|e| e.0.starts_with("no field packges ")),
        &format!("an unknown field is refused naming it: {:?}", extra.err()),
    );
    let written = outcomes("fail", "lean/A.lean:2: `sorry` \"é\"");
    expect(
        written == "{\"outcomes\": [{\"name\": \"lean-gate\", \"verdict\": \"fail\", \"detail\": \"lean/A.lean:2: `sorry` \\\"\\u00e9\\\"\"}]}\n",
        &format!("the out file is json.dumps's bytes: {}", repr_str(&written)),
    );
    let cache_tmp = TempDir::new("lean-gate-cache-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    expect(!mathlib_cache_present(cache_tmp.path()), "empty analysis dir has no Mathlib .olean cache");
    let olean_dir = cache_tmp.path().join(".lake/packages/mathlib/.lake/build/lib/Mathlib");
    std::fs::create_dir_all(&olean_dir).unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    std::fs::write(olean_dir.join("Init.olean"), b"olean").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    expect(mathlib_cache_present(cache_tmp.path()), "populated Mathlib .olean dir skips lake exe cache get");
    println!("{SCRIPT} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    let p = Patterns::new();
    match args {
        [one] if one == "selftest" => selftest(&p),
        [one] => main_with(&p, &input::parse::<Args>(one, SCRIPT)),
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
    use super::Patterns;

    /// Every pattern compiles with the regex features the lock builds (a `(?i)` needs
    /// `unicode-case`), so a missing feature fails `blaze test`, not the script's first run.
    #[test]
    fn the_patterns_compile() {
        let _ = Patterns::new();
    }
}
