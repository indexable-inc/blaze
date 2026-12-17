//! layouts: a persisted layout's version, schema or magic constant does not change without a
//! test that a file of the previous layout is handled (rule persisted-state-round-trips). `DOC`
//! below is what its usage error prints.
//!
//!     blaze run -q -p scripts --bin layouts -- '{"command": "check", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin layouts -- selftest
//!
//! The list, scripts/layouts.txt, names every constant of crates/ whose name holds SCHEMA,
//! LAYOUT, FORMAT, MAGIC or VERSION, each with its verdict: the crate's test of the previous
//! layout, `none` (persisted, no such test yet), or `not persisted` and why. A constant with no
//! row is refused, so the list stays whole; a persisted constant whose value differs from the
//! base's is refused unless its row names a test that the crate defines and whose name says
//! previous, old or earlier and layout, format, version, schema or magic. No compiler: it reads
//! the text, a gate step of the `scripts` job (.github/workflows/blaze.yaml).
//!
//! The instance: the layouts of the store's records changed (hir-ty's check_cache pages, the
//! frozen name tables) with a test of the previous layout each time; others (blaze-kernel's
//! tables, blaze-vfs's journal) changed their magic with none, and nothing said so.

#![forbid(unsafe_code)]

/// What the usage error prints.
const DOC: &str = r#"layouts: a persisted layout's constant does not change without a test of its previous layout (rule persisted-state-round-trips).

    blaze run -q -p scripts --bin layouts -- '{"command": "check", "base": "<rev>"}'
    blaze run -q -p scripts --bin layouts -- selftest

    command   check   every SCHEMA/LAYOUT/FORMAT/MAGIC/VERSION constant of a tracked .rs file under
                      crates/ (not a test, bench or build script; no directory named `target`,
                      `vendor`, `tests` or `benches`) has a row of scripts/layouts.txt, and every
                      row's constant exists; a row's `test <fn>` is a function of the constant's
                      crate whose name says the previous layout; with `base`, a constant whose
                      value changed against the base and whose row is `none` is refused, and so
                      is one whose row turned `not persisted` since the base (CI)
    root      the checkout (".")
    base      the commit the change is against, or null (no value is compared)

The row is `<path><TAB><CONST><TAB><verdict>`, the verdict `test <fn>`, `none` or
`not persisted: <why>`. A value is the constant's text from `=` to its `;`, comments removed
and whitespace folded outside literals.
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Component, Path, PathBuf},
};

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_script::{
    fail,
    input::{self, Fields, Input, InputError},
    read_text,
};

#[path = "thirdparty/checkout.rs"]
mod checkout;
use self::checkout::git;

const SCRIPT: &str = "layouts";
/// The list, from the root.
const LIST: &str = "scripts/layouts.txt";
/// The directories whose files are not scanned for constants (`target`, `vendor`: not this
/// tree's; `tests`, `benches`: no persisted layout is defined there).
const SKIPPED: [&str; 4] = ["target", "vendor", "tests", "benches"];
/// The words of a test's name that say it reads an earlier layout, and what of.
const EARLIER: [&str; 4] = ["previous", "old", "older", "earlier"];
const WHAT: [&str; 9] = ["layout", "layouts", "format", "formats", "version", "versions", "schema", "schemas", "magic"];
/// What every message about a changed layout ends with.
const RULE: &str = "rule persisted-state-round-trips: anything persisted has a test that a file of its previous layout is handled";

struct Args {
    root: String,
    base: Option<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        f.one_of("command", &["check"], None)?;
        Ok(Args { root: f.str("root", Some("."))?, base: f.str_or_null("base")? })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Verdict {
    /// The crate's test of the previous layout.
    Test(String),
    /// Persisted, with no such test yet.
    Untested,
    /// Not persisted, and why.
    NotPersisted(String),
}

impl Verdict {
    fn persisted(&self) -> bool {
        !matches!(self, Verdict::NotPersisted(_))
    }
}

/// A constant: its file and its name.
type Key = (String, String);

fn layout_name(text: &str) -> bool {
    ["SCHEMA", "LAYOUT", "FORMAT", "MAGIC", "VERSION"].iter().any(|word| text.contains(word))
}

/// Whether a test's name says it is of an earlier layout: a word of [`EARLIER`] and one of
/// [`WHAT`], words being its `_`-separated parts.
fn says_earlier(name: &str) -> bool {
    let words: Vec<&str> = name.split('_').collect();
    words.iter().any(|w| EARLIER.contains(w)) && words.iter().any(|w| WHAT.contains(w))
}

/// Whether the constants of `path` (from the root) are read: a `.rs` file under crates/ that is
/// no test, bench or build script.
fn scanned(path: &str) -> bool {
    let Some((dir, file)) = path.rsplit_once('/') else { return false };
    path.starts_with("crates/")
        && file.ends_with(".rs")
        && !dir.split('/').any(|p| SKIPPED.contains(&p))
        && file != "tests.rs"
        && file != "build.rs"
        && !file.ends_with("_tests.rs")
}

/// Kind, exact spelling (including whitespace in literals), and source after the token.
type Lexeme<'a> = (TokenKind, &'a str, &'a str);

fn tokens(text: &str) -> impl Iterator<Item = Lexeme<'_>> {
    let mut rest = text;
    tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE).map(move |token| {
        let len = usize::try_from(token.len).unwrap_or_else(|e| fail(SCRIPT, &format!("invalid token length: {e}")));
        let Some((piece, tail)) = rest.split_at_checked(len) else { fail(SCRIPT, "invalid lexer boundary") };
        rest = tail;
        (token.kind, piece, tail)
    })
}

fn trivia(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. })
}

/// Read from the type to the first top-level semicolon. Array lengths, comments and
/// literals can all contain semicolons. Only trivia between value tokens folds to a space.
fn initializer(text: &str) -> Option<String> {
    let mut depth = 0usize;
    let mut value = String::new();
    let mut started = false;
    let mut space = false;
    for (kind, piece, _) in tokens(text) {
        if trivia(kind) {
            space = !value.is_empty();
            continue;
        }
        if depth == 0 && kind == TokenKind::Semi {
            return Some(value);
        }
        if !started && depth == 0 && kind == TokenKind::Eq {
            started = true;
            continue;
        }
        if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            depth = depth.checked_add(1)?;
        } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
            depth = depth.checked_sub(1)?;
        }
        if started {
            if space {
                value.push(' ');
                space = false;
            }
            value.push_str(piece);
        }
    }
    None
}

/// Consume the contents and closing delimiter after an opener. Literals are opaque.
fn group<'a>(code: &mut impl Iterator<Item = Lexeme<'a>>) -> impl Iterator<Item = Lexeme<'a>> {
    let mut depth = 1usize;
    code.by_ref().take_while(move |(kind, _, _)| {
        if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            depth += 1;
        } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
            depth -= 1;
        }
        depth != 0
    })
}

fn test_attribute(mut path: &[&str]) -> bool {
    if let [":", ":", rest @ ..] = path {
        path = rest;
    }
    while let [_, ":", ":", rest @ ..] = path {
        path = rest;
    }
    matches!(path, ["test"] | ["test", "(", .., ")"])
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CfgVal {
    True,
    False,
    Unknown,
}

fn meta_args<'a, 's>(args: &'a [&'s str]) -> impl Iterator<Item = &'a [&'s str]> {
    let mut nesting = 0usize;
    args.split(move |word| {
        match *word {
            "(" | "[" | "{" => nesting += 1,
            ")" | "]" | "}" => nesting = nesting.saturating_sub(1),
            _ => {}
        }
        *word == "," && nesting == 0
    })
}

/// Only a definite false excludes an item. Platform and feature flags are unknown.
fn eval_cfg(tokens: &[&str]) -> CfgVal {
    use CfgVal::{False, True, Unknown};

    fn eval(tokens: &[&str], depth: usize) -> CfgVal {
        let Some(next) = depth.checked_sub(1) else { return Unknown };
        let tokens = tokens.strip_suffix(&[","]).unwrap_or(tokens);
        match tokens {
            ["true" | "test"] => True,
            ["false"] => False,
            ["not", "(", inner @ .., ")"] => match eval(inner, next) {
                True => False,
                False => True,
                Unknown => Unknown,
            },
            [op @ ("any" | "all"), "(", args @ .., ")"] => {
                let (mut result, decisive) = if *op == "any" { (False, True) } else { (True, False) };
                for arg in meta_args(args).filter(|arg| !arg.is_empty()) {
                    let value = eval(arg, next);
                    if value == decisive {
                        return decisive;
                    }
                    if value == Unknown {
                        result = Unknown;
                    }
                }
                result
            }
            _ => Unknown,
        }
    }

    eval(tokens, 64)
}

fn path_literal(literal: &str) -> Option<String> {
    if let Some(raw) = literal.strip_prefix('r') {
        let (hashes, body) = raw.split_once('"')?;
        if !hashes.bytes().all(|byte| byte == b'#') {
            return None;
        }
        return Some(body.strip_suffix(hashes)?.strip_suffix('"')?.to_owned());
    }
    let body = literal.strip_prefix('"')?.strip_suffix('"')?;
    let mut path = String::with_capacity(body.len());
    let mut chars = body.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' && matches!(chars.peek(), Some('\\' | '"')) {
            path.push(chars.next()?);
        } else {
            path.push(ch);
        }
    }
    Some(path)
}

#[derive(Default)]
struct Attributes {
    test: bool,
    disabled: bool,
    path: Option<String>,
}

impl Attributes {
    fn apply(&mut self, attr: &[&str], depth: usize) {
        match attr {
            ["cfg", "(", condition @ .., ")"] => self.disabled |= eval_cfg(condition) == CfgVal::False,
            ["cfg_attr", "(", args @ .., ")"] => {
                let mut parts = meta_args(args);
                if parts.next().is_some_and(|condition| eval_cfg(condition) == CfgVal::True) {
                    let Some(next) = depth.checked_sub(1) else {
                        self.disabled = true;
                        return;
                    };
                    for nested in parts {
                        self.apply(nested, next);
                    }
                }
            }
            ["path", "=", literal] => {
                self.path = path_literal(literal);
            }
            _ => self.test |= test_attribute(attr),
        }
    }
}

#[derive(Default)]
struct Declarations {
    consts: BTreeMap<String, Vec<String>>,
    test_fns: BTreeSet<String>,
    enabled_mods: Vec<ModulePath>,
    disabled_mods: Vec<ModulePath>,
}

enum ModulePath {
    SourceRelative(PathBuf),
    ModuleRelative(PathBuf),
}

enum Scope {
    Module { dir: ModulePath, disabled: bool },
    Hidden,
}

fn macro_name(word: &str) -> bool {
    !matches!(word,
        "if" | "while" | "match" | "return" | "yield" | "in" | "let" | "else" | "for" | "loop"
        | "break" | "continue" | "ref" | "mut" | "const" | "pub" | "fn" | "where" | "as" | "move"
        | "unsafe" | "async" | "await" | "dyn" | "type" | "struct" | "enum" | "trait" | "impl"
        | "mod" | "use" | "extern" | "static" | "crate" | "self" | "Self" | "super" | "true" | "false"
    )
}

/// Walk ordinary blocks, including trait and impl bodies. Attribute and macro token
/// trees are data. Read each initializer separately so nested items remain visible.
fn declarations(text: &str) -> Declarations {
    let mut out = Declarations::default();
    let mut code = tokens(text).filter(|(kind, _, _)| !trivia(*kind)).peekable();
    let mut previous = None;
    let mut scopes = vec![Scope::Module { dir: ModulePath::ModuleRelative(PathBuf::new()), disabled: false }];
    let mut pending = Attributes::default();
    while let Some((kind, piece, _)) = code.next() {
        if piece == "#" {
            let inner = code.next_if(|(_, word, _)| *word == "!").is_some();
            if code.next_if(|(_, word, _)| *word == "[").is_some() {
                let attr: Vec<_> = group(&mut code).map(|(_, word, _)| word).collect();
                if inner {
                    let mut attrs = Attributes::default();
                    attrs.apply(&attr, 64);
                    if let Some(Scope::Module { disabled, .. }) = scopes.last_mut() {
                        *disabled |= attrs.disabled;
                    }
                } else {
                    pending.apply(&attr, 64);
                }
                continue;
            }
        }
        let before = previous.replace((kind, piece));
        if piece == "mod"
            && let Some(Scope::Module { dir, disabled: parent_disabled }) = scopes.last()
            && let Some((_, name, _)) = code.next_if(|(kind, _, _)| matches!(kind, TokenKind::Ident | TokenKind::RawIdent))
        {
            let name = name.strip_prefix("r#").unwrap_or(name);
            let disabled = pending.disabled || *parent_disabled;
            let segment = pending.path.as_deref().map_or(name, |target| target);
            // A file-level #[path] changes the base for the entire inline subtree.
            let mut module = match dir {
                ModulePath::SourceRelative(base) => ModulePath::SourceRelative(base.join(segment)),
                ModulePath::ModuleRelative(_) if pending.path.is_some() && scopes.len() == 1 => {
                    ModulePath::SourceRelative(PathBuf::from(segment))
                }
                ModulePath::ModuleRelative(base) => ModulePath::ModuleRelative(base.join(segment)),
            };
            if code.next_if(|(_, word, _)| *word == "{").is_some() {
                scopes.push(Scope::Module { dir: module, disabled });
            } else if matches!(code.peek(), Some((_, ";", _))) {
                if pending.path.is_some() {
                    let (ModulePath::SourceRelative(path) | ModulePath::ModuleRelative(path)) = &mut module;
                    if path.file_name().and_then(|name| name.to_str()) == Some("mod.rs") {
                        path.pop();
                    } else {
                        path.set_extension("");
                    }
                }
                if disabled {
                    out.disabled_mods.push(module);
                } else {
                    out.enabled_mods.push(module);
                }
            }
        } else if piece == "{" {
            scopes.push(Scope::Hidden);
        } else if piece == "}" {
            scopes.pop();
        }
        if piece == "!" && matches!(before, Some((TokenKind::Ident | TokenKind::RawIdent, word)) if macro_name(word)) {
            if matches!(before, Some((_, "macro_rules"))) {
                let _ = code.next_if(|(kind, _, _)| matches!(kind, TokenKind::Ident | TokenKind::RawIdent));
            }
            if code.next_if(|(_, word, _)| matches!(*word, "(" | "[" | "{")).is_some() {
                group(&mut code).for_each(drop);
            }
        }
        if (pending.test || pending.disabled || pending.path.is_some()) && piece == "pub" {
            if code.next_if(|(_, word, _)| *word == "(").is_some() {
                group(&mut code).for_each(drop);
            }
            continue;
        }
        if (pending.test || pending.disabled) && matches!(piece, "async" | "unsafe") {
            continue;
        }
        if pending.test && !pending.disabled && piece == "fn"
            && matches!(scopes.last(), Some(Scope::Module { disabled: false, .. }))
            && let Some((TokenKind::Ident, name, _)) = code.next()
            && says_earlier(name)
            && matches!(code.peek(), Some((TokenKind::OpenParen | TokenKind::Lt, _, _)))
        {
            out.test_fns.insert(name.to_owned());
        }
        pending = Attributes::default();
        if piece == "const"
            && !matches!(before, Some((TokenKind::Lt | TokenKind::Comma, _)))
            && let Some((_, name, _)) = code.next_if(|(kind, word, _)| {
                matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && layout_name(word)
            })
            && let Some((_, _, tail)) = code.next_if(|(_, word, _)| *word == ":")
            && let Some(value) = initializer(tail)
        {
            let name = name.strip_prefix("r#").unwrap_or(name);
            out.consts.entry(name.to_owned()).or_default().push(value);
        }
    }
    out
}

/// The list's rows; `Err` names the line that is not a row, a comment or blank.
fn parse_rows(text: &str) -> Result<BTreeMap<Key, Verdict>, String> {
    let mut rows = BTreeMap::new();
    for (at, line) in text.split('\n').enumerate() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let row = match line.split('\t').collect::<Vec<_>>().as_slice() {
            [path, name, verdict] if !path.is_empty() && !name.is_empty() => {
                let verdict = if *verdict == "none" {
                    Some(Verdict::Untested)
                } else if let Some(test) = verdict.strip_prefix("test ").filter(|t| !t.is_empty()) {
                    Some(Verdict::Test(test.to_owned()))
                } else {
                    verdict.strip_prefix("not persisted").and_then(|why| why.strip_prefix(": ")).filter(|why| !why.trim().is_empty()).map(|why| Verdict::NotPersisted(why.to_owned()))
                };
                verdict.map(|v| ((*path).to_owned(), (*name).to_owned(), v))
            }
            _ => None,
        };
        let Some((path, name, verdict)) = row else {
            return Err(format!(
                "{LIST}:{}: {line:?} is not `<path><TAB><CONST><TAB>test <fn>|none|not persisted: <why>`",
                at + 1
            ));
        };
        if rows.insert((path.clone(), name.clone()), verdict).is_some() {
            return Err(format!("{LIST}:{}: `{path}` `{name}` has two rows", at + 1));
        }
    }
    Ok(rows)
}

/// The crate a file is of: the longest directory holding a Cargo.toml that is a prefix of it.
fn crate_of<'m>(path: &str, manifests: &'m BTreeSet<String>) -> Option<&'m String> {
    manifests.iter().filter(|dir| path.starts_with(&format!("{dir}/"))).max_by_key(|dir| dir.len())
}

/// What the tree says at head.
struct Head {
    /// Every scanned file's layout constants, with their values.
    consts: BTreeMap<Key, Vec<String>>,
    /// Each crate's (by its directory) functions whose names say an earlier layout.
    tests: BTreeMap<String, BTreeSet<String>>,
    /// The directories that hold a Cargo.toml.
    manifests: BTreeSet<String>,
}

/// What the base says: its constants' values, and its list's rows when it had one.
struct Base {
    name: String,
    consts: BTreeMap<Key, Vec<String>>,
    /// Current path to its path at the base.
    renames: BTreeMap<String, String>,
    rows: Option<BTreeMap<Key, Verdict>>,
}

/// What is wrong with `rows` against `head`, and with each change since `base`.
fn problems(head: &Head, rows: &BTreeMap<Key, Verdict>, base: Option<&Base>) -> Vec<String> {
    let mut out = Vec::new();
    for (path, name) in head.consts.keys() {
        if !rows.contains_key(&(path.clone(), name.clone())) {
            out.push(format!(
                "{path} defines {name}, a layout constant with no row in {LIST}: add `{path}\t{name}\tnone` \
                 (or `test <the crate's previous-layout test>`, or `not persisted: <why>`)"
            ));
        }
    }
    for ((path, name), verdict) in rows {
        if !head.consts.contains_key(&(path.clone(), name.clone())) {
            out.push(format!("{LIST} has a row for {name} of {path}, which that file does not define: remove it"));
            continue;
        }
        let Verdict::Test(test) = verdict else { continue };
        if !says_earlier(test) {
            out.push(format!(
                "{LIST}: the row of {name} of {path} names {test}, whose name says no earlier layout (a word of {EARLIER:?} and one of {WHAT:?})"
            ));
            continue;
        }
        let krate = crate_of(path, &head.manifests);
        let defined = krate.and_then(|k| head.tests.get(k)).is_some_and(|tests| tests.contains(test));
        if !defined {
            let krate = krate.map_or("its crate", String::as_str);
            out.push(format!("{LIST}: the row of {name} of {path} names {test}, which no file of {krate} defines"));
        }
    }
    let Some(base) = base else { return out };
    // A deletion plus addition may be an extraction or a rewrite below Git's
    // similarity threshold. Do not reuse the source of an already paired rename.
    let paired: BTreeSet<Key> = head.consts.keys().filter_map(|(path, name)| {
        Some((base.renames.get(path)?.clone(), name.clone()))
    }).collect();
    let persisted = |key: &Key| base.rows.as_ref().and_then(|rows| rows.get(key)).is_some_and(Verdict::persisted);
    // Only persisted deletions carry an obligation. An unrelated non-persisted
    // deletion of the same name cannot discharge it.
    let mut deleted = BTreeMap::<&str, Vec<(&str, &[String])>>::new();
    for (key, values) in &base.consts {
        if !head.consts.contains_key(key) && !paired.contains(key) && persisted(key) {
            deleted.entry(&key.1).or_default().push((&key.0, values));
        }
    }
    // Reserve each unchanged move once before judging ambiguous changes, so
    // the path order cannot make a new addition look like a changed move.
    let mut pending = Vec::new();
    let mut groups = BTreeMap::<(&str, &[String]), (usize, Vec<(&str, &Verdict)>)>::new();
    for (key, verdict) in rows {
        let (path, name) = key;
        let Some(now) = head.consts.get(key) else { continue };
        let prior = base.consts.get_key_value(key).or_else(|| {
            let old = base.renames.get(path)?;
            base.consts.get_key_value(&(old.clone(), name.clone()))
        });
        if let Some((_, was)) = prior {
            if was != now {
                pending.push((path.as_str(), name.as_str(), verdict, now.as_slice(), prior));
            }
        } else if deleted.contains_key(name.as_str()) {
            groups.entry((name, now)).or_default().1.push((path, verdict));
        }
    }
    for (&name, candidates) in &mut deleted {
        candidates.retain(|&(_, was)| {
            let Some((reserved, destinations)) = groups.get_mut(&(name, was)) else { return true };
            if *reserved == destinations.len() {
                return true;
            }
            *reserved += 1;
            false
        });
    }
    let mut additions = BTreeMap::<&str, usize>::new();
    for ((name, now), (reserved, destinations)) in groups {
        if reserved == destinations.len() {
            continue;
        }
        // A partial reservation cannot identify which path changed. Keep every
        // possible destination unless all of them supply the same test.
        let same_test = destinations.first().is_some_and(|&(_, first)| {
            matches!(first, Verdict::Test(_)) && destinations.iter().all(|&(_, verdict)| verdict == first)
        });
        let skip = if same_test { reserved } else { 0 };
        for (path, verdict) in destinations.into_iter().skip(skip) {
            *additions.entry(name).or_default() += 1;
            pending.push((path, name, verdict, now, None));
        }
    }
    for (path, name, verdict, now, prior) in pending {
        let (was, was_persisted) = if let Some((old_key, was)) = prior {
            (was.join(" | "), persisted(old_key))
        } else {
            let Some(candidates) = deleted.get_mut(name).filter(|v| !v.is_empty()) else { continue };
            if additions.get(name) == Some(&1) && candidates.len() == 1
                && let Some((_, was)) = candidates.pop()
            {
                (was.join(" | "), true)
            } else {
                let sources: Vec<_> = candidates.iter()
                    .map(|(old, values)| format!("{old} `{}`", values.join(" | ")))
                    .collect();
                out.push(format!(
                    "{path}: ambiguous move of {name} to `{}` against {}: cannot pair additions one-to-one with persisted deletions: {}",
                    now.join(" | "), base.name, sources.join(", ")
                ));
                continue;
            }
        };
        let now = now.join(" | ");
        match verdict {
            Verdict::Untested => out.push(format!(
                "{path}: {name} changed from `{was}` to `{now}` against {}, and its row in {LIST} names no previous-layout test: \
                 write one in its crate that a file of the previous layout is handled and name it in the row ({RULE})",
                base.name
            )),
            Verdict::NotPersisted(_) if was_persisted => out.push(format!(
                "{path}: {name} changed from `{was}` to `{now}` against {}, and its row turned `not persisted` since then: \
                 a layout that was persisted at the base still is ({RULE})",
                base.name
            )),
            Verdict::NotPersisted(_) | Verdict::Test(_) => {}
        }
    }
    out
}

fn split_z(text: &str) -> Vec<String> {
    text.split('\0').filter(|it| !it.is_empty()).map(str::to_owned).collect()
}

fn read_head(root: &Path) -> Head {
    let tracked = git(root, &["ls-files", "-z", "--", "crates"]).unwrap_or_else(|e| fail(SCRIPT, &e));
    let files: Vec<String> = split_z(&tracked)
        .into_iter()
        .filter(|path| !path.split('/').any(|part| part == "target" || part == "vendor"))
        .collect();
    head_from_files(&files, |path| match std::fs::read_to_string(root.join(path)) {
        Ok(raw) => Some(blaze_script::universal_newlines(raw)),
        // A tracked file deleted in the working tree is gone.
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => fail(SCRIPT, &format!("{path}: {e}")),
    })
}

fn head_from_files(files: &[String], mut read: impl FnMut(&str) -> Option<String>) -> Head {
    let mut head = Head { consts: BTreeMap::new(), tests: BTreeMap::new(), manifests: BTreeSet::new() };
    let mut disabled = BTreeSet::<PathBuf>::new();
    let mut enabled = BTreeSet::<PathBuf>::new();
    let mut candidates = Vec::new();
    for path in files {
        if let Some(dir) = path.strip_suffix("/Cargo.toml") {
            head.manifests.insert(dir.to_owned());
        }
    }
    for path in files.iter().filter(|path| path.ends_with(".rs")) {
        let Some(text) = read(path) else { continue };
        let has_earlier = EARLIER.iter().any(|w| text.contains(w)) && WHAT.iter().any(|w| text.contains(w));
        let has_layout_const = scanned(path) && text.contains("const") && layout_name(&text);
        if !has_earlier && !has_layout_const && !text.contains("mod") {
            continue;
        }
        let found = declarations(&text);
        if !found.disabled_mods.is_empty() || !found.enabled_mods.is_empty() {
            let source = Path::new(path);
            let mut dir = source.with_extension("");
            if matches!(source.file_name().and_then(|name| name.to_str()), Some("lib.rs" | "main.rs" | "mod.rs")) {
                dir.pop();
            }
            let resolve = |module| {
                let joined = match module {
                    ModulePath::SourceRelative(path) => source.with_file_name(path),
                    ModulePath::ModuleRelative(path) => dir.join(path),
                };
                // Git paths are repository-relative. A parent above the root
                // cannot identify a tracked file.
                let mut normalized = PathBuf::new();
                for component in joined.components() {
                    match component {
                        Component::CurDir => {}
                        Component::ParentDir => {
                            if !normalized.pop() {
                                return None;
                            }
                        }
                        Component::Normal(name) => normalized.push(name),
                        Component::Prefix(_) | Component::RootDir => return None,
                    }
                }
                Some(normalized)
            };
            disabled.extend(found.disabled_mods.into_iter().filter_map(resolve));
            enabled.extend(found.enabled_mods.into_iter().filter_map(resolve));
        }
        if !found.test_fns.is_empty() {
            candidates.push((path, found.test_fns));
        }
        if has_layout_const {
            for (name, value) in found.consts {
                head.consts.insert((path.clone(), name), value);
            }
        }
    }
    // A disabled foo covers foo.rs, foo/mod.rs and all descendants regardless of file order.
    for (path, tests) in candidates {
        if let Some(krate) = crate_of(path, &head.manifests)
            && !Path::new(path).with_extension("").ancestors()
                .take_while(|dir| dir.starts_with(krate) && *dir != Path::new(krate))
                .any(|dir| disabled.contains(dir) && !enabled.contains(dir))
        {
            head.tests.entry(krate.clone()).or_default().extend(tests);
        }
    }
    head
}

/// In git's NUL-delimited name-status stream only renames and copies have two paths.
fn parse_renames(diff: &str) -> Result<BTreeMap<String, String>, String> {
    let mut renames = BTreeMap::new();
    let mut fields = diff.split_terminator('\0');
    while let Some(status) = fields.next() {
        let old = fields.next().ok_or_else(|| format!("git diff: missing path for {status}"))?;
        if status.starts_with('R') || status.starts_with('C') {
            let new = fields.next().ok_or_else(|| format!("git diff: missing destination for {status} {old}"))?;
            if status.starts_with('R') {
                renames.insert(new.to_owned(), old.to_owned());
            }
        }
    }
    Ok(renames)
}

fn read_base(root: &Path, base: &str, paths: &BTreeSet<&String>) -> Base {
    let diff = git(root, &["diff", "--find-renames", "-M", "-z", "--name-status", base, "--", "crates"])
        .unwrap_or_else(|e| fail(SCRIPT, &e));
    let renames = parse_renames(&diff).unwrap_or_else(|e| fail(SCRIPT, &e));
    let there: BTreeSet<String> =
        split_z(&git(root, &["ls-tree", "-r", "-z", "--name-only", base, "--", "crates", LIST]).unwrap_or_else(|e| fail(SCRIPT, &e)))
            .into_iter()
            .collect();
    let show = |path: &str| {
        let spec = format!("{base}:./{path}");
        let text = git(root, &["cat-file", "blob", spec.as_str()]).unwrap_or_else(|e| fail(SCRIPT, &e));
        blaze_script::universal_newlines(text)
    };
    let rows = there.contains(LIST).then(|| parse_rows(&show(LIST)).unwrap_or_else(|e| fail(SCRIPT, &format!("at {base}: {e}"))));
    // Deleted files need not appear in either the head inventory or Git's renames.
    let old_paths = rows.iter().flat_map(|list| list.keys().map(|(path, _)| path));
    let sources: BTreeSet<_> = paths.iter().copied()
        .chain(paths.iter().filter_map(|path| renames.get(*path)))
        .chain(old_paths)
        .collect();
    let mut consts = BTreeMap::new();
    for path in sources.into_iter().filter(|path| there.contains(path.as_str())) {
        for (name, value) in declarations(&show(path)).consts {
            consts.insert((path.clone(), name), value);
        }
    }
    Base { name: base.to_owned(), consts, renames, rows }
}

fn main_with(it: &Args) {
    let (root, base) = checkout::resolve(SCRIPT, &it.root, it.base.as_deref());
    let dir = root.display();
    let head = read_head(&root);
    if head.consts.is_empty() {
        fail(SCRIPT, &format!("{dir}: no layout constant was found under crates/: nothing was checked"));
    }
    let Some(listed) = read_text(&root.join(LIST)) else { fail(SCRIPT, &format!("{LIST} could not be read")) };
    let rows = parse_rows(&listed).unwrap_or_else(|e| fail(SCRIPT, &e));
    let base = base.as_ref().map(|base| {
        let paths: BTreeSet<&String> = rows.keys().map(|(path, _)| path).collect();
        read_base(&root, base, &paths)
    });
    let wrong = problems(&head, &rows, base.as_ref());
    if !wrong.is_empty() {
        let lines: Vec<String> = wrong.iter().map(|w| format!("{SCRIPT}: {w}")).collect();
        eprintln!("{}", lines.join("\n"));
        std::process::exit(1);
    }
    let tested = rows.values().filter(|v| matches!(v, Verdict::Test(_))).count();
    let untested = rows.values().filter(|v| **v == Verdict::Untested).count();
    println!(
        "{SCRIPT}: {} layout constants, each listed: {tested} with a previous-layout test, {untested} persisted with none yet, {} not persisted",
        rows.len(),
        rows.values().filter(|v| matches!(v, Verdict::NotPersisted(_))).count()
    );
}

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

fn selftest() {
    expect(
        says_earlier("a_previous_layout_is_refused") && says_earlier("a_store_of_an_older_format_is_read")
            && !says_earlier("a_hold_of_the_layout") && !says_earlier("the_previous_value"),
        "a test says an earlier layout by its words, not by a substring (`hold` is no `old`)",
    );
    expect(
        scanned("crates/a/src/lib.rs") && !scanned("crates/a/src/tests.rs") && !scanned("crates/a/src/x_tests.rs")
            && !scanned("crates/a/tests/t.rs") && !scanned("crates/a/build.rs") && !scanned("crates/a/vendor/b/lib.rs")
            && !scanned("scripts/src/bin/x.rs"),
        "constants are read from crates/' non-test sources",
    );
    let text = "pub const MAGIC: [u8; 8] = *b\"BLZ;X\\\"1\";\n\
                pub(crate) const LAYOUT: u32 =\n    2;\n\
                const SCHEMA: SchemaHash = schema_of(&[\n    Part::Str(\"a; b\"),\n    Part::U32(LAYOUT),\n]);\n\
                const RAW_FORMAT: &str = r#\"x\"; y\"#;\n\
                const C_VERSION: u8 = b';';\n\
                const OTHER: u32 = 1;\n\
                trait T {\n    const T_LAYOUT: u32;\n}\n\
                fn f() { const INNER_MAGIC: u8 = 3; }\n\
                    const NESTED_MAGIC: u8 = 4;\n";
    let found = declarations(text).consts;
    let want: BTreeMap<String, Vec<String>> = [
        ("MAGIC", "*b\"BLZ;X\\\"1\""),
        ("LAYOUT", "2"),
        ("SCHEMA", "schema_of(&[ Part::Str(\"a; b\"), Part::U32(LAYOUT), ])"),
        ("RAW_FORMAT", "r#\"x\"; y\"#"),
        ("C_VERSION", "b';'"),
        ("INNER_MAGIC", "3"),
        ("NESTED_MAGIC", "4"),
        ("T_LAYOUT", ""),
    ]
    .iter()
    .map(|(n, v)| ((*n).to_owned(), vec![(*v).to_owned()]))
    .collect();
    expect(
        found == want,
        &format!("each declaration, including inline items, runs to its own semicolon: {found:?}"),
    );

    let literals = declarations(r##"
        const MAGIC: &[u8] = b"A  B";
        const MAGIC: &[u8] = b"A B";
        const MAGIC: u32 = /* ; */ 42;
        const MAGIC: u32 = /* /* ; */ ; */ // ;
            42;
        const MAGIC: &str = r#"a  /* ; */  b"#;
    "##).consts;
    expect(
        literals.get("MAGIC").is_some_and(|values| {
            values.as_slice() == ["b\"A  B\"", "b\"A B\"", "42", "42", "r#\"a  /* ; */  b\"#"]
        }),
        &format!("comments cannot end an initializer or alter literal contents: {literals:?}"),
    );

    let hidden = r##"
        #![doc(hidden, const FAKE_MAGIC: u8 = 1;)]
        // #[test] fn previous_layout_is_refused() {}
        /* /* nested */
        const FAKE_MAGIC: u8 = 1;
        #[test] fn previous_layout_is_refused() {} */
        let text = "#[test] fn previous_layout_is_refused() {}";
        let raw = r#"a "
        const FAKE_MAGIC: u8 = 1;
        #[test] fn previous_layout_is_refused() {}"#;
        stringify!(fn previous_layout_is_refused() {});
        stringify!(#[test] fn previous_layout_is_refused() {});
        stringify![const FAKE_MAGIC: u8 = 1;];
        stringify! { #[test] fn previous_layout_is_refused() {} }
        macro_rules! fake { () => { const FAKE_MAGIC: u8 = 1; } }
        const fn MAGIC() {}
        const _: () = const {};
        fn generic<#[cfg(test)] const MAGIC: u8>() {}
        const /* comment */ VERSION: u8 = 2;
    "##;
    let items = declarations(hidden);
    expect(
        items.consts == BTreeMap::from([("VERSION".to_owned(), vec!["2".to_owned()])]),
        &format!("only the declaration separated by a comment is real: {:?}", items.consts),
    );
    expect(items.test_fns.is_empty(), "comments, strings and macro arguments cannot supply a previous-layout test");
    for source in [
        "#[cfg(any())] #[test] fn previous_layout_is_refused() {}",
        "#[cfg_attr(test, cfg(any()))] #[test] fn previous_layout_is_refused() {}",
        "#![cfg_attr(test, cfg(any()))] #[test] fn previous_layout_is_refused() {}",
        "#[cfg_attr(all(test, true), test, cfg_attr(test, cfg(any())))] fn previous_layout_is_refused() {}",
        "#[cfg(not(test))] #[test] fn previous_layout_is_refused() {}",
        "#[cfg(all(not(test), unix))] #[test] fn previous_layout_is_refused() {}",
        "#[cfg(any(false, not(test)))] #[test] fn previous_layout_is_refused() {}",
        "#[cfg(any())] mod tests { #[test] fn previous_layout_is_refused() {} }",
        "#[test] #[cfg(false)] pub(crate) fn previous_layout_is_refused() {}",
        "#[cfg(not(all()))] pub mod tests { mod nested { #[test] fn previous_layout_is_refused() {} } }",
    ] {
        expect(declarations(source).test_fns.is_empty(), "disabled functions and modules cannot supply previous-layout tests");
    }
    let negated = declarations("fn f() { if !{ const REAL_MAGIC: u8 = 1; true } {} while !{ const LOOP_MAGIC: u8 = 2; true } {} }");
    expect(
        negated.consts.contains_key("REAL_MAGIC") && negated.consts.contains_key("LOOP_MAGIC"),
        "unary negation leaves declarations in condition blocks visible",
    );
    for source in [
        "fn outer() { #[test] fn previous_layout_is_refused() {} }",
        "fn outer() { mod tests { #[test] fn previous_layout_is_refused() {} } }",
        "impl T { #[test] fn previous_layout_is_refused() {} }",
    ] {
        expect(declarations(source).test_fns.is_empty(), "a local function or method is not a discoverable test");
    }
    expect(
        declarations("fn previous_layout_is_refused() {}").test_fns.is_empty()
            && declarations("#[test] fn other() {} fn previous_layout_is_refused() {}").test_fns.is_empty()
            && declarations("#[cfg_attr(not(test), test)] fn previous_layout_is_refused() {}").test_fns.is_empty(),
        "an ordinary helper cannot borrow a test attribute",
    );

    for source in [
        "#[test] fn previous_layout_is_refused() {}",
        "#[cfg_attr(test, test)] fn previous_layout_is_refused() {}",
        "#[cfg_attr(any(false, test), ignore, cfg_attr(test, test),)] fn previous_layout_is_refused() {}",
        "#[cfg(not(any()))] #[test] fn previous_layout_is_refused() {}",
        "#[cfg(any(false, all(test, true),))] #[test] fn previous_layout_is_refused() {}",
        "#[cfg(not(unix))] #[test] fn previous_layout_is_refused() {}",
        "mod tests { #[test] fn previous_layout_is_refused() {} }",
        "#[test] #[should_panic] fn // comment\n previous_layout_is_refused() {}",
        "#[blaze::test] #[ignore] #[cfg(test)] /// docs\n pub(crate) fn /* comment */\n previous_layout_is_refused() {}",
        "#[::blaze::test(seed = 3)] fn previous_layout_is_refused() {}",
    ] {
        expect(declarations(source).test_fns.contains("previous_layout_is_refused"), "test attributes survive comments and other attributes");
    }
    assert_eq!(path_literal(r#""a\\b\"c.rs""#).as_deref(), Some("a\\b\"c.rs"));
    assert_eq!(path_literal(r###"r##"a\b"c.rs"##"###).as_deref(), Some("a\\b\"c.rs"));
    let sources = [
        ("crates/paired/Cargo.toml", ""),
        ("crates/paired/src/lib.rs", "#[cfg(test)] mod tests; #[cfg(not(test))] mod tests;"),
        ("crates/paired/src/tests.rs", "#[test] fn old_format() {}"),
        ("crates/raw/Cargo.toml", ""),
        ("crates/raw/src/lib.rs", r##"#[cfg(any())] #[path = r#"custom.rs"#] mod tests;"##),
        ("crates/raw/src/custom.rs", "#[test] fn old_format() {}"),
        ("crates/parent/Cargo.toml", ""),
        ("crates/parent/src/lib.rs", r#"#[cfg(any())] #[path = "../custom.rs"] mod tests;"#),
        ("crates/parent/custom.rs", "#[test] fn old_format() {}"),
        ("crates/directory/Cargo.toml", ""),
        ("crates/directory/src/lib.rs", r##"#[cfg(any())] #[path = r#"../legacy/mod.rs"#] mod legacy;"##),
        ("crates/directory/legacy/mod.rs", "mod checks; #[test] fn old_version() {}"),
        ("crates/directory/legacy/checks.rs", "#[test] fn old_format() {}"),
        ("crates/a/Cargo.toml", ""),
        ("crates/b/Cargo.toml", ""),
        ("crates/b/src/lib.rs", "#[cfg(any())] #[path = \"custom.rs\"] mod tests;"),
        ("crates/b/src/custom.rs", "#[test] fn previous_layout_is_refused() {}"),
        ("crates/b/src/tests.rs", "#[test] fn old_format() {}"),
        ("crates/b/src/outer.rs", r#"
            #[cfg_attr(test, path = "hidden.rs", cfg(any()))] pub(crate) mod child;
            mod inner { #[cfg(any())] #[path = "custom.rs"] mod tests; }
            mod nested { #[cfg(any())] #[path = r".././other.rs"] mod tests; }
            #[path = "mapped"] mod redirected { #[cfg(not(test))] mod checks; }
            mod parent { #[path = "mapped"] mod inner { #[cfg(not(test))] mod checks; } }
        "#),
        ("crates/b/src/mapped/checks.rs", "#[test] fn old_layout() {}"),
        ("crates/b/src/outer/parent/mapped/checks.rs", "#[test] fn previous_version() {}"),
        ("crates/b/src/hidden.rs", "#[test] fn old_version() {}"),
        ("crates/b/src/outer/inner/custom.rs", "#[test] fn old_schema() {}"),
        ("crates/b/src/outer/other.rs", "#[test] fn previous_magic() {}"),
        ("crates/a/src/tests.rs", "#[test] fn previous_layout_is_refused() {}"),
        ("crates/a/src/tests/nested.rs", "#[test] fn old_schema() {}"),
        ("crates/a/src/outer/child/mod.rs", "#[test] fn old_format() {}"),
        ("crates/a/src/disk.rs", "#[cfg(not(test))] mod tests;"),
        ("crates/a/src/disk/tests.rs", "#[test] fn old_version() {}"),
        ("crates/a/src/lib.rs", "#[cfg(any())] mod tests; #[cfg(not(test))] mod outer { mod child; }"),
        ("crates/a/src/tests_extra.rs", "#[test] fn previous_magic() {}"),
    ];
    let paths: Vec<_> = sources.iter().map(|(path, _)| (*path).to_owned()).collect();
    let discovered = head_from_files(&paths, |path| {
        sources.iter().find(|(file, _)| *file == path).map(|(_, source)| (*source).to_owned())
    });
    assert_eq!(discovered.tests.get("crates/paired"), Some(&BTreeSet::from(["old_format".to_owned()])));
    assert!(!discovered.tests.contains_key("crates/raw"));
    assert!(!discovered.tests.contains_key("crates/parent"));
    assert!(!discovered.tests.contains_key("crates/directory"));
    assert_eq!(discovered.tests.get("crates/b"), Some(&BTreeSet::from(["old_format".to_owned()])));
    expect(
        discovered.tests.get("crates/a") == Some(&BTreeSet::from(["previous_magic".to_owned()])),
        "disabled out-of-line modules exclude their files and descendants but preserve siblings",
    );

    let key = |path: &str, name: &str| (path.to_owned(), name.to_owned());
    let launcher = "crates/blaze-cli-source/src/launcher_stub.rs";
    let inventory = parse_rows(include_str!("../../layouts.txt")).unwrap_or_else(|e| fail(SCRIPT, &e));
    let slug = "crates/blaze-ui/src/slug.rs";
    expect(
        inventory.get(&key(slug, "BZG1_MAGIC")) == Some(&Verdict::Untested)
            && inventory.get(&key(slug, "BZG1_VERSION")) == Some(&Verdict::Untested),
        "the persisted glyph table decoder checks both BZG1 header fields",
    );
    expect(
        inventory.get(&key(launcher, "GEOM_MAGIC")) == Some(&Verdict::Untested)
            && inventory.get(&key(launcher, "JIT_MANIFEST_VERSION")) == Some(&Verdict::Untested)
            && inventory.get(&key(launcher, "MH_MAGIC_64")) == Some(&Verdict::NotPersisted("Mach-O 64-bit executable header magic".to_owned())),
        "launcher geometry sidecars and embedded JIT manifests are persisted formats",
    );
    let manifests: BTreeSet<String> = ["crates/a".to_owned(), "crates/a/sub".to_owned()].into_iter().collect();
    expect(
        crate_of("crates/a/sub/src/x.rs", &manifests).map(String::as_str) == Some("crates/a/sub")
            && crate_of("crates/a/src/x.rs", &manifests).map(String::as_str) == Some("crates/a")
            && crate_of("crates/b/src/x.rs", &manifests).is_none(),
        "a file's crate is the nearest directory with a manifest",
    );
    let head = Head {
        consts: [
            (key("crates/a/src/disk.rs", "MAGIC"), vec!["*b\"BLZD2\"".to_owned()]),
            (key("crates/a/src/disk.rs", "LAYOUT"), vec!["2".to_owned()]),
            (key("crates/a/src/wire.rs", "SCHEMA"), vec!["4".to_owned()]),
        ]
        .into_iter()
        .collect(),
        tests: [("crates/a".to_owned(), ["a_previous_layout_is_refused".to_owned()].into_iter().collect())].into_iter().collect(),
        manifests,
    };
    let rows = parse_rows(
        "# head\ncrates/a/src/disk.rs\tMAGIC\tnone\ncrates/a/src/disk.rs\tLAYOUT\ttest a_previous_layout_is_refused\n\
         crates/a/src/wire.rs\tSCHEMA\tnot persisted: the socket's messages\n",
    )
    .unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e));
    expect(
        rows.get(&key("crates/a/src/wire.rs", "SCHEMA")) == Some(&Verdict::NotPersisted("the socket's messages".to_owned())),
        "a row's verdict is read",
    );
    let same = Base { name: "base".to_owned(), consts: head.consts.clone(), renames: BTreeMap::new(), rows: Some(rows.clone()) };
    expect(problems(&head, &rows, Some(&same)).is_empty(), "the tree as listed, unchanged since the base, holds");

    // Planted: a persisted constant with no test changed.
    let mut was = same.consts.clone();
    was.insert(key("crates/a/src/disk.rs", "MAGIC"), vec!["*b\"BLZD1\"".to_owned()]);
    let changed = Base { name: "base".to_owned(), consts: was, renames: BTreeMap::new(), rows: Some(rows.clone()) };
    let said = problems(&head, &rows, Some(&changed));
    expect(
        matches!(said.as_slice(), [msg] if msg.contains("MAGIC changed from `*b\"BLZD1\"` to `*b\"BLZD2\"`")
            && msg.contains("persisted-state-round-trips")),
        &format!("a changed magic with no previous-layout test is refused, naming both values: {said:?}"),
    );
    // A changed constant whose row names its test holds; one not persisted holds.
    let mut was = same.consts.clone();
    was.insert(key("crates/a/src/disk.rs", "LAYOUT"), vec!["1".to_owned()]);
    was.insert(key("crates/a/src/wire.rs", "SCHEMA"), vec!["3".to_owned()]);
    let tested = Base { name: "base".to_owned(), consts: was, renames: BTreeMap::new(), rows: Some(rows.clone()) };
    expect(problems(&head, &rows, Some(&tested)).is_empty(), "a change with a previous-layout test, or of no persisted layout, holds");
    // Planted: the row turned `not persisted` in the same change.
    let mut dodged = rows.clone();
    dodged.insert(key("crates/a/src/disk.rs", "LAYOUT"), Verdict::NotPersisted("said so".to_owned()));
    let said = problems(&head, &dodged, Some(&tested));
    expect(matches!(said.as_slice(), [msg] if msg.contains("turned `not persisted`")), &format!("a row turned not persisted to pass: {said:?}"));
    // Planted: a constant with no row, a row with no constant, a test the crate lacks, a test
    // whose name says nothing of a layout.
    let mut missing = rows.clone();
    missing.remove(&key("crates/a/src/disk.rs", "MAGIC"));
    missing.insert(key("crates/a/src/gone.rs", "LAYOUT"), Verdict::Untested);
    missing.insert(key("crates/a/src/wire.rs", "SCHEMA"), Verdict::Test("an_old_schema_is_read".to_owned()));
    let said = problems(&head, &missing, None);
    expect(
        said.len() == 3
            && said.iter().any(|it| it.contains("defines MAGIC, a layout constant with no row"))
            && said.iter().any(|it| it.contains("which that file does not define"))
            && said.iter().any(|it| it.contains("an_old_schema_is_read, which no file of crates/a defines")),
        &format!("an unlisted constant, a stale row and a missing test are refused: {said:?}"),
    );
    let mut vague = rows.clone();
    vague.insert(key("crates/a/src/disk.rs", "LAYOUT"), Verdict::Test("it_round_trips".to_owned()));
    let said = problems(&head, &vague, None);
    expect(matches!(said.as_slice(), [msg] if msg.contains("says no earlier layout")), &format!("a test that is not of a previous layout: {said:?}"));
    expect(
        parse_rows("a\tB\n").is_err() && parse_rows("a\tB\tmaybe\n").is_err() && parse_rows("a\tB\tnot persisted\n").is_err()
            && parse_rows("a\tB\ttest \n").is_err() && parse_rows("a\tB\tnone\na\tB\tnone\n").is_err(),
        "a bad row is refused",
    );
    let wire = "crates/a/src/wire.rs";
    let old = "crates/a/src/old.rs";
    let schemas = |second: u8| {
        let source = format!("impl A {{\nconst SCHEMA: u8 = 1;\n}}\nimpl B {{\nconst SCHEMA: u8 = {second};\n}}");
        declarations(&source).consts.remove("SCHEMA").unwrap_or_else(|| fail(SCRIPT, "missing SCHEMA fixture"))
    };
    let mut head = head;
    head.consts.insert(key(wire, "SCHEMA"), schemas(3));
    let mut listed = rows.clone();
    listed.insert(key(wire, "SCHEMA"), Verdict::Untested);
    let mut prior = same;
    prior.consts.insert(key(wire, "SCHEMA"), schemas(2));
    prior.rows = Some(listed.clone());
    let said = problems(&head, &listed, Some(&prior));
    expect(
        matches!(said.as_slice(), [msg] if msg.contains("SCHEMA changed from `1 | 2` to `1 | 3`")),
        &format!("the second definition changes under a single row: {said:?}"),
    );

    prior.renames = parse_renames(&format!("M\0crates/a/src/disk.rs\0R095\0{old}\0{wire}\0"))
        .unwrap_or_else(|e| fail(SCRIPT, &e));
    prior.consts.remove(&key(wire, "SCHEMA"));
    prior.consts.insert(key(old, "SCHEMA"), schemas(2));
    prior.rows = Some(BTreeMap::from([(key(old, "SCHEMA"), Verdict::Untested)]));
    let said = problems(&head, &listed, Some(&prior));
    expect(matches!(said.as_slice(), [msg] if msg.contains("SCHEMA changed")), "a rename cannot hide a changed schema");
    let said = problems(&head, &rows, Some(&prior));
    expect(matches!(said.as_slice(), [msg] if msg.contains("turned `not persisted`")), "a rename preserves the old verdict");
    // A low-similarity move has no Git rename record.
    let new = "crates/a/src/new.rs";
    prior.renames.clear();
    head.consts.remove(&key(wire, "SCHEMA"));
    head.consts.insert(key(new, "SCHEMA"), schemas(3));
    listed.remove(&key(wire, "SCHEMA"));
    listed.insert(key(new, "SCHEMA"), Verdict::Untested);
    let said = problems(&head, &listed, Some(&prior));
    expect(
        matches!(said.as_slice(), [msg] if msg.contains("new.rs: SCHEMA changed from `1 | 2` to `1 | 3`")),
        &format!("a delete and add cannot hide a changed schema: {said:?}"),
    );
    let other = key("crates/a/src/other.rs", "SCHEMA");
    prior.consts.insert(other.clone(), schemas(4));
    prior.rows.get_or_insert_with(BTreeMap::new).insert(other.clone(), Verdict::Untested);
    let said = problems(&head, &listed, Some(&prior));
    expect(
        matches!(said.as_slice(), [msg] if msg.contains("ambiguous move") && msg.contains("SCHEMA")
            && msg.contains(old) && msg.contains("other.rs") && msg.contains(new)),
        "both deleted schemas are possible sources",
    );
    listed.insert(key(new, "SCHEMA"), Verdict::NotPersisted("said so".to_owned()));
    let said = problems(&head, &listed, Some(&prior));
    expect(matches!(said.as_slice(), [msg] if msg.contains("ambiguous move")), "a transient verdict cannot resolve an ambiguous move");
    listed.insert(key(new, "SCHEMA"), Verdict::Untested);
    head.consts.insert(key(new, "SCHEMA"), schemas(4));
    expect(problems(&head, &listed, Some(&prior)).is_empty(), "an unchanged move matches a deleted schema");
    prior.consts.insert(key(old, "SCHEMA"), vec!["1".to_owned()]);
    prior.consts.insert(other.clone(), vec!["2".to_owned()]);
    head.consts.insert(key(new, "SCHEMA"), vec!["2".to_owned()]);
    head.consts.insert(key(wire, "SCHEMA"), vec!["2".to_owned()]);
    listed.insert(key(wire, "SCHEMA"), Verdict::Untested);
    let said = problems(&head, &listed, Some(&prior));
    expect(
        said.len() == 2 && said.iter().all(|msg| msg.contains("ambiguous move of SCHEMA")),
        &format!("two additions cannot claim the same unchanged deletion: {said:?}"),
    );
    let a = key("crates/a/src/a.rs", "SCHEMA");
    let z = key("crates/a/src/z.rs", "SCHEMA");
    let competing = Head {
        consts: BTreeMap::from([(a.clone(), vec!["2".to_owned()]), (z.clone(), vec!["2".to_owned()])]),
        tests: head.tests.clone(),
        manifests: head.manifests.clone(),
    };
    let witness = Verdict::Test("a_previous_layout_is_refused".to_owned());
    let covered = BTreeMap::from([(a.clone(), witness.clone()), (z.clone(), witness)]);
    expect(problems(&competing, &covered, Some(&prior)).is_empty(), "the same test covers either assignment");
    for untested in [a, z] {
        let mut mixed = covered.clone();
        mixed.insert(untested, Verdict::Untested);
        let said = problems(&competing, &mixed, Some(&prior));
        expect(
            said.len() == 2 && said.iter().all(|msg| msg.contains("ambiguous move of SCHEMA")),
            &format!("neither path order can choose the tested destination for the changed move: {said:?}"),
        );
    }
    head.consts.insert(key(wire, "SCHEMA"), vec!["1".to_owned()]);
    expect(problems(&head, &listed, Some(&prior)).is_empty(), "two distinct unchanged moves hold");
    let extra = key("crates/a/src/added.rs", "SCHEMA");
    head.consts.insert(extra.clone(), vec!["3".to_owned()]);
    listed.insert(extra.clone(), Verdict::Untested);
    expect(problems(&head, &listed, Some(&prior)).is_empty(), "an earlier-sorting addition cannot steal either unchanged move");
    head.consts.remove(&extra);
    listed.remove(&extra);
    head.consts.remove(&key(wire, "SCHEMA"));
    listed.remove(&key(wire, "SCHEMA"));
    prior.consts.insert(other.clone(), vec!["X".to_owned()]);
    let transient = Verdict::NotPersisted("in memory".to_owned());
    prior.rows.get_or_insert_with(BTreeMap::new).insert(other, transient.clone());
    listed.insert(key(new, "SCHEMA"), transient);
    let said = problems(&head, &listed, Some(&prior));
    expect(
        matches!(said.as_slice(), [msg] if msg.contains("SCHEMA changed from `1` to `2`") && msg.contains("turned `not persisted`")),
        &format!("an unrelated transient deletion cannot hide a persisted change: {said:?}"),
    );
    listed.insert(key(new, "SCHEMA"), Verdict::Untested);
    prior.consts.retain(|(_, name), _| name != "SCHEMA");
    expect(problems(&head, &listed, Some(&prior)).is_empty(), "a brand-new schema has no prior layout");

    let prior = Base {
        name: "base".to_owned(),
        consts: BTreeMap::from([(key(old, "MAGIC"), vec!["1".to_owned()])]),
        rows: Some(BTreeMap::from([(key(old, "MAGIC"), Verdict::Untested)])),
        renames: BTreeMap::new(),
    };
    let mut head = Head {
        consts: BTreeMap::from([
            (key(new, "MAGIC"), vec!["2".to_owned()]),
            (key(wire, "MAGIC"), vec!["3".to_owned()]),
        ]),
        tests: BTreeMap::new(),
        manifests: BTreeSet::new(),
    };
    let listed = BTreeMap::from([(key(new, "MAGIC"), Verdict::Untested), (key(wire, "MAGIC"), Verdict::Untested)]);
    let said = problems(&head, &listed, Some(&prior));
    expect(
        said.len() == 2 && [(new, "`2`"), (wire, "`3`")].iter().all(|&(path, value)| {
            said.iter().any(|msg| msg.contains("ambiguous move") && msg.contains("MAGIC")
                && msg.contains(old) && msg.contains(path) && msg.contains(value))
        }),
        &format!("both additions compete for one deleted MAGIC: {said:?}"),
    );
    head.consts.insert(key(wire, "MAGIC"), vec!["1".to_owned()]);
    expect(problems(&head, &listed, Some(&prior)).is_empty(), "the unchanged move consumes the only deleted MAGIC");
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
    /// The script's own cases run under `blaze test` too.
    #[test]
    fn the_selftest_holds() {
        super::selftest();
    }
}
