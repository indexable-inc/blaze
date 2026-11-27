//! toshow: moves blaze's own code from `core::fmt` onto blaze-text by tool, editing only
//! through ast-grep (AGENTS.md rule 72). See [`DOC`].

#![allow(clippy::too_many_arguments)]

const DOC: &str = r#"toshow: moves one crate from `core::fmt` (`Display`, `Debug`, `format!`, `write!`,
`format_args!`) onto blaze-text (`Show`, `Writes`, `text_in`, `show_with`, `DebugForm`), editing
only through generated ast-grep rules (AGENTS.md rule 72). Every site is rewritten to an exact
equivalent or left as it is with a wall naming why; nothing is approximated.

Input (one JSON value; unknown fields are refused):
  crate   the crate's directory from `root` (`crates/blaze-toml`); required
  mode    census | display | format | debug; required
  alloc   format: the allocator `format!` sites pass to `text_in` (`alloc`, `self.alloc`)
  root    the workspace root (default "."); its `crates/` are read for the workspace facts
  tests   rewrite test code too (default false)

Modes:
  census   plans display, format and debug without writing, and counts what is out of scope
           (`print!` and its kin, panic messages, `.to_string()`)
  display  `impl Display for T` becomes `impl Show for T` and a bridge `impl Display` that
           shows it (`fmt::Display::fmt(&Shown(self), f)`, or `write!(f, "{}", Shown(self))`
           where the old impl ignored a width)
  format   `format!(..)` becomes `text_in(alloc, |out| out<chain>)`; `format_args!(..)`
           becomes `show_with(|out| _ = out<chain>)`; `write!(w, ..)` on a blaze `Put`
           becomes `w<chain>`
  debug    `impl Debug for T` becomes `impl DebugForm for T` and a bridge; `#[derive(Debug)]`
           goes where the crate's text proves nothing needs it

Output: one line per wall, `path:line  class  why`, then a JSON summary line. Run
`blaze check` on the crate after each mode: a type a chain shows that is not yet `Show`
fails to compile there, naming the next type to convert.

Evaluation order and hoisting: see the module doc of toshow/chain.rs.
"#;

mod chain;
mod grep;
mod impls;
mod scan;
mod sites;
mod spec;
mod toks;
mod wall;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    path::Path,
    time::Duration,
};

use blaze_lex::TokenKind;
use blaze_script::{
    TempDir, fail,
    input::{self, Fields, Input, InputError},
};

use crate::chain::Gates;
use crate::grep::{Edit, dollar_safe, rust_files};
use crate::impls::{Of, derives, rewrite_impl, trait_name};
use crate::scan::{Scan, strong_pin};
use crate::spec::{ArgRef, Piece, Trait, cook, parse};
use crate::toks::{Src, str_kind};
use crate::wall::Wall;

const SCRIPT: &str = "toshow";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Census,
    Display,
    Format,
    Debug,
}

impl Mode {
    const fn name(self) -> &'static str {
        match self {
            Mode::Census => "census",
            Mode::Display => "display",
            Mode::Format => "format",
            Mode::Debug => "debug",
        }
    }
}

struct Args {
    krate: String,
    mode: Mode,
    alloc: String,
    root: String,
    tests: bool,
}

fn ident(text: &str) -> bool {
    let mut chars = text.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["crate", "mode", "alloc", "root", "tests"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        let mode = match f.one_of("mode", &["census", "display", "format", "debug"], None)?.as_str() {
            "census" => Mode::Census,
            "display" => Mode::Display,
            "format" => Mode::Format,
            _ => Mode::Debug,
        };
        let alloc = f.str("alloc", Some("alloc"))?;
        if !(ident(&alloc) || alloc.strip_prefix("self.").is_some_and(ident)) {
            return Err(InputError(format!("{} is {alloc:?}: a name or `self.field`", f.at("alloc"))));
        }
        Ok(Args { krate: f.str("crate", None)?, mode, alloc, root: f.str("root", Some("."))?, tests: f.bool("tests", Some(false))? })
    }
}

/// Why the tool stopped before it could say what it did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ToolError {
    /// The crate's directory, or its manifest, is not there.
    NoCrate { path: String },
    /// A file could not be read: which, and the system's message.
    File { path: String, why: String },
    /// A program could not be run: its name and why.
    Run { program: String, why: String },
    /// A program ran past its limit.
    TimedOut { program: String, after: Duration },
    /// A program ended with a status that says it failed.
    Failed { program: String, status: i32, last: String },
    /// A line of a program's JSON output is not what this tool reads.
    Output { program: String, line: String },
    /// ast-grep applied fewer rewrites to a file than it matched in the query just before.
    Partial { file: String, sent: usize, applied: usize },
}

impl fmt::Display for ToolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ToolError::NoCrate { path } => write!(f, "{path} is no crate (no Cargo.toml there)"),
            ToolError::File { path, why } => write!(f, "{path}: {why}"),
            ToolError::Run { program, why } => write!(f, "{program} could not be run: {why}"),
            ToolError::TimedOut { program, after } => write!(f, "{program} was still running after {after:?}: a hang is a bug to report"),
            ToolError::Failed { program, status, last } => write!(f, "{program} failed with status {status}: {last}"),
            ToolError::Output { program, line } => write!(f, "{program} wrote a line this tool does not read: {line:.200}"),
            ToolError::Partial { file, sent, applied } => write!(f, "{file}: ast-grep applied {applied} of {sent} rewrites it had matched; the file is part-converted, check it by hand"),
        }
    }
}

impl std::error::Error for ToolError {}

/// What the workspace and the crate say, read once per run.
#[derive(Debug, Clone, Default)]
pub struct Work {
    /// Hand-written `Debug` impls in the workspace that are not bridges.
    pub manual_debug: usize,
    /// Type names whose debug form reflection would get wrong: a hand-written `Debug`, or a
    /// field naming one (to a fixed point).
    pub reaching: BTreeSet<String>,
    /// Placeholders with a width or a precision on a value the text does not pin strongly.
    pub width_users: usize,
    /// `{:#?}` placeholders and `dbg!` calls.
    pub pretty_users: usize,
    /// The crate's: why no `#[derive(Debug)]` of it may go, if one of its uses is there.
    pub derive_block: Option<&'static str>,
    /// The crate's: every word in the bodies of types deriving `Debug` and of `Debug` impls.
    pub debug_holders: BTreeSet<String>,
    /// The crate's root is `#![no_std]`.
    pub no_std: bool,
}

/// One file's context for the planners.
pub struct FileCx<'s, 't> {
    pub scan: &'s Scan<'t>,
    pub work: &'s Work,
    pub tests: bool,
}

impl FileCx<'_, '_> {
    pub fn gates(&self) -> Gates {
        let src = &self.scan.src;
        let std_path = (0..src.len()).any(|i| (src.word(i, "std") || src.word(i, "alloc")) && src.path_sep(i + 1));
        Gates { manual_debug: self.work.manual_debug, std_reach: !self.work.no_std || std_path }
    }

    pub fn names(&self) -> Names<'_> {
        Names { scan: self.scan }
    }

    /// The file's top-level import reaches token `at`: it is in no inline module, or in ones
    /// that each `use super::*;`.
    pub fn import_reaches(&self, at: usize) -> Result<(), Wall> {
        let src = &self.scan.src;
        for &(a, b) in self.scan.mods.iter().filter(|(a, b)| *a < at && at < *b) {
            let glob = (a + 1..b).any(|i| src.word(i, "use") && src.word(i + 1, "super") && src.path_sep(i + 2) && src.is(i + 4, TokenKind::Star));
            if !glob {
                return Err(Wall::InlineMod);
            }
        }
        Ok(())
    }
}

/// How a file spells blaze-text's names: short when imported or free, else by full path.
pub struct Names<'s> {
    scan: &'s Scan<'s>,
}

impl Names<'_> {
    /// `name` may be written short: the file imports it from blaze_text, or no token of the
    /// file is that name.
    pub fn short(&self, name: &str) -> bool {
        let n = &self.scan.text_names;
        n.contains(name) || n.contains("*") || !self.scan.src.has_word(0, self.scan.src.len(), name)
    }

    pub fn get(&self, name: &str) -> String {
        if self.short(name) { name.to_owned() } else { format!("blaze_text::{name}") }
    }
}

/// One file's plan: edits by line, walls by line, the names to import, sites converted.
#[derive(Debug, Default)]
pub struct Plan {
    pub edits: Vec<(usize, Edit)>,
    pub walls: Vec<(usize, Wall)>,
    pub names: BTreeSet<&'static str>,
    pub done: usize,
}

/// The edit of the node of `kind` over tokens `from..=to`, its new text `fix` (lines after
/// the first indented as in the file).
pub fn edit_for(scan: &Scan<'_>, kind: &'static str, from: usize, to: usize, fix: &str) -> Result<Edit, Wall> {
    let src = &scan.src;
    let start = src.toks[from].start;
    let end = src.toks[to].end;
    if !dollar_safe(fix) {
        return Err(Wall::DollarInFix);
    }
    let line_start = src.text[..start].rfind('\n').map_or(0, |n| n + 1);
    if fix.contains('\n') && !src.text[line_start..start].is_ascii() {
        return Err(Wall::IndentedBlankLine);
    }
    let fix = grep::deindent(fix, start - line_start)?;
    Ok(Edit { kind, start, end, fix, expand: None })
}

/// The workspace facts, from every `.rs` under `<root>/crates`, and the crate's, from its
/// files.
fn read_work(root: &Path, crate_files: &[(String, String)]) -> Result<Work, ToolError> {
    let crates = root.join("crates");
    let mut work = Work::default();
    let mut bodies: Vec<(String, BTreeSet<String>)> = Vec::new();
    let mut manual: BTreeSet<String> = BTreeSet::new();
    for f in rust_files(&crates) {
        let text = std::fs::read_to_string(crates.join(&f)).map_err(|e| ToolError::File { path: f.clone(), why: e.to_string() })?;
        let scan = Scan::new(&f, &text);
        let src = &scan.src;
        for imp in &scan.impls {
            if trait_name(&scan, imp).as_deref() == Some("Debug") && !src.has_word(imp.body.0, imp.body.1, "Shown") {
                work.manual_debug += 1;
                if let Some(n) = scan.type_name(imp.ty) {
                    manual.insert(n);
                }
            }
        }
        for i in 0..src.len() {
            if matches!(src.s(i), "struct" | "enum" | "union") && src.kind(i) == Some(TokenKind::Ident) && src.kind(i + 1) == Some(TokenKind::Ident) {
                if let Some((a, b)) = scan::item_after(src, i + 2) {
                    bodies.push((src.s(i + 1).to_owned(), words(src, a, b)));
                }
            }
        }
        for &(open, close) in &scan.trees {
            if open >= 2 && src.word(open - 2, "dbg") {
                work.pretty_users += 1;
            }
            let (w, p) = width_and_pretty(src, open, close);
            work.width_users += w;
            work.pretty_users += p;
        }
    }
    // Reflection reaches a hand-written `Debug` through every type holding one.
    let mut reaching = manual;
    // Bounded: each turn adds a type, or ends.
    loop {
        let before = reaching.len();
        for (name, body) in &bodies {
            if !reaching.contains(name) && body.iter().any(|w| reaching.contains(w)) {
                reaching.insert(name.clone());
            }
        }
        if reaching.len() == before {
            break;
        }
    }
    work.reaching = reaching;
    // The crate's.
    for (path, text) in crate_files {
        let scan = Scan::new(path, text);
        let src = &scan.src;
        if path.ends_with("src/lib.rs") || path.ends_with("src/main.rs") {
            work.no_std |= scan.no_std;
        }
        let derive_trees: Vec<(usize, usize)> = scan.trees.iter().copied().filter(|(o, _)| src.word(o + 1, "derive")).collect();
        let trait_paths: Vec<(usize, usize)> = scan.impls.iter().filter_map(|m| m.trait_path).collect();
        for i in 0..src.len() {
            let inside = |set: &[(usize, usize)]| set.iter().any(|(a, b)| *a <= i && i <= *b);
            let why = match src.s(i) {
                "Debug" if src.kind(i) == Some(TokenKind::Ident) && !inside(&derive_trees) && !inside(&trait_paths) => Some("the crate names `Debug` (a bound or a call)"),
                "unwrap" | "expect" | "unwrap_err" | "expect_err" if src.kind(i) == Some(TokenKind::Ident) => Some("the crate calls `unwrap`/`expect` (a `Result`'s error must be `Debug`)"),
                "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne" | "dbg" if src.kind(i) == Some(TokenKind::Ident) => Some("the crate asserts equality or calls `dbg!`"),
                _ => None,
            };
            if why.is_some() && work.derive_block.is_none() {
                work.derive_block = why;
            }
            if let Some(Some(_)) = src.kind(i).map(str_kind)
                && cook(src.s(i)).is_some_and(|v| parse(&v).is_ok_and(|p| p.iter().any(|p| matches!(p, Piece::Arg { spec, .. } if spec.ty == Trait::Debug))))
                && work.derive_block.is_none()
            {
                work.derive_block = Some("the crate formats with `{:?}`");
            }
        }
        for imp in &scan.impls {
            if trait_name(&scan, imp).as_deref() == Some("Error") && work.derive_block.is_none() {
                work.derive_block = Some("the crate implements `Error` (whose supertrait is `Debug`)");
            }
            if trait_name(&scan, imp).as_deref() == Some("Debug") {
                work.debug_holders.extend(words(src, imp.body.0, imp.body.1));
            }
        }
        for &(open, close) in &derive_trees {
            if src.has_word(open, close, "Debug")
                && let Some((a, b)) = scan::item_after(src, close + 1)
            {
                // The item's own name is not a holder of itself.
                let name_at = (a..b).find(|t| matches!(src.s(*t), "struct" | "enum" | "union")).map(|t| t + 1);
                work.debug_holders.extend(words(src, name_at.map_or(a, |n| n + 1), b));
            }
        }
    }
    Ok(work)
}

fn words(src: &Src<'_>, a: usize, b: usize) -> BTreeSet<String> {
    (a..b.min(src.len())).filter(|t| src.kind(*t) == Some(TokenKind::Ident)).map(|t| src.s(t).to_owned()).collect()
}

/// In one macro's tokens: placeholders with a width or precision on an argument the text
/// does not pin strongly, and `{:#?}` placeholders. Every string literal is read as a format
/// string, so both can only count too many.
fn width_and_pretty(src: &Src<'_>, open: usize, close: usize) -> (usize, usize) {
    let parts = src.split_commas(open + 1, close);
    let mut w = 0;
    let mut p = 0;
    for (k, &(a, b)) in parts.iter().enumerate() {
        if b != a + 1 || src.kind(a).and_then(str_kind).is_none() {
            continue;
        }
        let Some(pieces) = cook(src.s(a)).and_then(|v| parse(&v).ok()) else { continue };
        let args = &parts[k + 1..];
        let mut next = 0;
        for piece in &pieces {
            let Piece::Arg { arg, spec, .. } = piece else { continue };
            if spec.alt && spec.ty == Trait::Debug {
                p += 1;
            }
            let at = match arg {
                ArgRef::Next => {
                    next += 1;
                    Some(next - 1)
                }
                ArgRef::Index(i) => Some(*i),
                ArgRef::Name(_) => None,
            };
            if spec.width.is_none() && spec.precision.is_none() {
                continue;
            }
            let strong = at.and_then(|i| args.get(i)).is_some_and(|&(x, y)| strong_pin(src, x, y).is_some());
            if !strong {
                w += 1;
            }
        }
    }
    (w, p)
}

/// The run's result.
#[derive(Debug, Default)]
struct Summary {
    /// Per mode: sites converted, and walls by class.
    modes: BTreeMap<&'static str, (usize, BTreeMap<&'static str, usize>)>,
    /// census: sites out of every mode's scope, by kind.
    out_of_scope: BTreeMap<&'static str, usize>,
    files: usize,
    /// `path:line  class  why`.
    lines: Vec<String>,
}

impl Summary {
    fn json(&self, a: &Args) -> String {
        use crate::grep::{J, s};
        let counts = |m: &BTreeMap<&'static str, usize>| J::O(m.iter().map(|(k, v)| ((*k).to_owned(), J::N(*v))).collect());
        let modes = J::O(
            self.modes
                .iter()
                .map(|(m, (done, walls))| ((*m).to_owned(), J::O(vec![("converted".to_owned(), J::N(*done)), ("walls".to_owned(), counts(walls))])))
                .collect(),
        );
        let mut fields = vec![("script".to_owned(), s(SCRIPT)), ("crate".to_owned(), s(&a.krate)), ("mode".to_owned(), s(a.mode.name())), ("files".to_owned(), J::N(self.files)), ("modes".to_owned(), modes)];
        if a.mode == Mode::Census {
            fields.push(("out_of_scope".to_owned(), counts(&self.out_of_scope)));
        }
        J::O(fields).text()
    }
}

/// One file planned in `mode`; `Display`/`Debug` bridges are not sites.
fn plan_file(fx: &FileCx<'_, '_>, mode: Mode, alloc: &str) -> Plan {
    let mut plan = Plan::default();
    let scan = fx.scan;
    let src = &scan.src;
    match mode {
        Mode::Format => sites::plan_format(fx, alloc, &mut plan),
        Mode::Display | Mode::Debug => {
            let of = if mode == Mode::Display { Of::Display } else { Of::Debug };
            let want = if of == Of::Display { "Display" } else { "Debug" };
            for imp in &scan.impls {
                if trait_name(scan, imp).as_deref() != Some(want) || src.has_word(imp.body.0, imp.body.1, "Shown") || (scan.in_test(imp.start) && !fx.tests) {
                    continue;
                }
                let line = src.line_of(src.toks[imp.start].start);
                match rewrite_impl(fx, imp, of, &mut plan) {
                    Ok(e) => {
                        plan.edits.push((line, e));
                        plan.done += 1;
                    }
                    Err(w) => plan.walls.push((line, w)),
                }
            }
            if of == Of::Debug {
                derives(fx, &mut plan);
            }
        }
        Mode::Census => {}
    }
    plan
}

/// The import edit for the names `plan` needs that the file does not yet import, if any;
/// with no place for it, every edit becomes a wall.
fn import(scan: &Scan<'_>, plan: &mut Plan) {
    let have = &scan.text_names;
    if have.contains("*") || plan.edits.is_empty() {
        return;
    }
    let want: Vec<&str> = plan.names.iter().copied().filter(|n| !have.contains(*n)).collect();
    if want.is_empty() {
        return;
    }
    let Some((a, b)) = scan.first_use else {
        for (line, _) in plan.edits.drain(..) {
            plan.walls.push((line, Wall::NoUse));
            plan.done -= 1;
        }
        return;
    };
    let spelled: Vec<String> = want.iter().map(|n| if *n == "Writes" { "Writes as _".to_owned() } else { (*n).to_owned() }).collect();
    let line = if spelled.len() == 1 { format!("use blaze_text::{};", spelled[0]) } else { format!("use blaze_text::{{{}}};", spelled.join(", ")) };
    let original = scan.src.span(a, b + 1);
    match edit_for(scan, "use_declaration", a, b, &format!("{line}\n{original}")) {
        Ok(e) => plan.edits.insert(0, (0, e)),
        Err(w) => {
            for (l, _) in plan.edits.drain(..) {
                plan.walls.push((l, w.clone()));
                plan.done -= 1;
            }
        }
    }
}

/// Sites the census counts that no mode converts: printing, panic messages, `.to_string()`.
fn out_of_scope(scan: &Scan<'_>, into: &mut BTreeMap<&'static str, usize>) {
    let src = &scan.src;
    for i in 0..src.len() {
        let mac = src.is(i + 1, TokenKind::Bang) && src.kind(i + 2).is_some_and(toks::opens);
        let kind = match src.s(i) {
            "print" | "println" | "eprint" | "eprintln" if mac => "print",
            "panic" | "unreachable" | "todo" | "unimplemented" | "assert" | "assert_eq" | "assert_ne" | "debug_assert" | "debug_assert_eq" | "debug_assert_ne" if mac => "panic-message",
            "to_string" if i >= 1 && src.is(i - 1, TokenKind::Dot) && src.is(i + 1, TokenKind::OpenParen) => "to_string",
            "dbg" if mac => "dbg",
            _ => continue,
        };
        *into.entry(kind).or_insert(0) += 1;
    }
}

fn run_mode(a: &Args) -> Result<Summary, ToolError> {
    let root = std::fs::canonicalize(&a.root).map_err(|e| ToolError::File { path: a.root.clone(), why: e.to_string() })?;
    let dir = root.join(&a.krate);
    let manifest = std::fs::read_to_string(dir.join("Cargo.toml")).map_err(|_| ToolError::NoCrate { path: a.krate.clone() })?;
    let has_dep = manifest.split('\n').any(|l| l.trim_start().starts_with("blaze-text"));
    let files = rust_files(&dir);
    let texts: Vec<(String, String)> = files
        .iter()
        .map(|f| std::fs::read_to_string(dir.join(f)).map(|t| (f.clone(), t)).map_err(|e| ToolError::File { path: f.clone(), why: e.to_string() }))
        .collect::<Result<_, _>>()?;
    let work = read_work(&root, &texts)?;
    let tmp = TempDir::new("toshow-").map_err(|e| ToolError::File { path: "a temporary directory".to_owned(), why: e.to_string() })?;
    let mut out = Summary { files: files.len(), ..Summary::default() };
    let modes: &[Mode] = if a.mode == Mode::Census { &[Mode::Display, Mode::Format, Mode::Debug] } else { std::slice::from_ref(&a.mode) };
    for (path, text) in &texts {
        let scan = Scan::new(path, text);
        let fx = FileCx { scan: &scan, work: &work, tests: a.tests };
        if a.mode == Mode::Census {
            out_of_scope(&scan, &mut out.out_of_scope);
        }
        for &mode in modes {
            let mut plan = plan_file(&fx, mode, &a.alloc);
            if !has_dep {
                for (line, _) in plan.edits.drain(..) {
                    plan.walls.push((line, Wall::NoDep));
                }
                plan.done = 0;
            }
            import(&scan, &mut plan);
            if a.mode != Mode::Census && !plan.edits.is_empty() {
                plan.edits.sort_by_key(|(_, e)| e.start);
                let overlap = plan.edits.windows(2).any(|w| w[0].1.end > w[1].1.start);
                if overlap {
                    return Err(ToolError::Output { program: SCRIPT.to_owned(), line: format!("{path}: two planned rewrites overlap (a toshow bug)") });
                }
                let edits: Vec<Edit> = plan.edits.iter().map(|(_, e)| e.clone()).collect();
                // The import is required: without it nothing is applied.
                let required = edits.iter().position(|e| e.kind == "use_declaration");
                let unseen = grep::apply(&dir, tmp.path(), path, text, &edits, required)?;
                for n in unseen {
                    let line = plan.edits[n].0;
                    plan.walls.push((line, Wall::Unmatched));
                    plan.done = plan.done.saturating_sub(1);
                }
            }
            let entry = out.modes.entry(mode.name()).or_default();
            entry.0 += plan.done;
            plan.walls.sort();
            for (line, w) in &plan.walls {
                *entry.1.entry(w.class()).or_insert(0) += 1;
                out.lines.push(format!("{}/{path}:{line}  {}  {w}", a.krate, w.class()));
            }
        }
    }
    Ok(out)
}

fn main_with(a: &Args) {
    match run_mode(a) {
        Ok(summary) => {
            for line in &summary.lines {
                println!("{line}");
            }
            println!("{}", summary.json(a));
        }
        Err(e) => fail(SCRIPT, &e.to_string()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [one] if one == "selftest" => selftest::run(),
        [one] => main_with(&input::parse::<Args>(one, SCRIPT)),
        _ => {
            eprintln!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
            std::process::exit(1);
        }
    }
}

mod selftest;
