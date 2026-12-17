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
    read_text, toml,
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
            return Some(value.replace("\r\n", "\n"));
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

/// Use one consistent all-features configuration for each originating package.
/// Platform predicates and undeclared features remain indeterminate.
fn eval_cfg(tokens: &[&str], features: Option<&toml::Value>) -> CfgVal {
    use CfgVal::{False, True, Unknown};

    fn eval(tokens: &[&str], depth: usize, features: Option<&toml::Value>) -> CfgVal {
        let Some(next) = depth.checked_sub(1) else { return Unknown };
        let tokens = tokens.strip_suffix(&[","]).unwrap_or(tokens);
        match tokens {
            ["true" | "test"] => True,
            ["false"] => False,
            ["feature", "=", literal] if path_literal(literal)
                .is_some_and(|name| features.and_then(|table| table.get(name.as_str())).is_some()) => True,
            ["not", "(", inner @ .., ")"] => match eval(inner, next, features) {
                True => False,
                False => True,
                Unknown => Unknown,
            },
            [op @ ("any" | "all"), "(", args @ .., ")"] => {
                let (mut result, decisive) = if *op == "any" { (False, True) } else { (True, False) };
                for arg in meta_args(args).filter(|arg| !arg.is_empty()) {
                    let value = eval(arg, next, features);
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

    eval(tokens, 64, features)
}

fn path_literal(literal: &str) -> Option<String> {
    let normalized = literal.replace("\r\n", "\n");
    let literal = normalized.as_str();
    if literal.contains('\r') {
        return None;
    }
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
        if ch != '\\' {
            if ch == '"' {
                return None;
            }
            path.push(ch);
            continue;
        }
        path.push(match chars.next()? {
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            '0' => '\0',
            escaped @ ('\\' | '\'' | '"') => escaped,
            'x' => {
                let high = chars.next()?.to_digit(16)?;
                let low = chars.next()?.to_digit(16)?;
                if high > 7 {
                    return None;
                }
                char::from_u32(high * 16 + low)?
            }
            'u' => {
                chars.next_if_eq(&'{')?;
                let mut value = chars.next()?.to_digit(16)?;
                let mut digits = 1;
                loop {
                    match chars.next()? {
                        '}' => break,
                        '_' => continue,
                        digit if digits < 6 => {
                            value = value * 16 + digit.to_digit(16)?;
                            digits += 1;
                        }
                        _ => return None,
                    }
                }
                char::from_u32(value)?
            }
            '\n' => {
                while chars.next_if(|&ch| matches!(ch, ' ' | '\t' | '\n')).is_some() {}
                continue;
            }
            _ => return None,
        });
    }
    Some(path)
}

#[derive(Default)]
struct Attributes {
    test: bool,
    disabled: bool,
    indeterminate: bool,
    path: Option<String>,
}

impl Attributes {
    fn apply(&mut self, attr: &[&str], depth: usize, features: Option<&toml::Value>) {
        match attr {
            ["cfg", "(", condition @ .., ")"] => match eval_cfg(condition, features) {
                CfgVal::True => {}
                CfgVal::False => self.disabled = true,
                CfgVal::Unknown => self.indeterminate = true,
            },
            ["cfg_attr", "(", args @ .., ")"] => {
                let mut parts = meta_args(args);
                let condition = parts.next().map_or(CfgVal::Unknown, |arg| eval_cfg(arg, features));
                if condition != CfgVal::False {
                    let Some(next) = depth.checked_sub(1) else {
                        self.indeterminate = true;
                        return;
                    };
                    for nested in parts {
                        if condition == CfgVal::True {
                            self.apply(nested, next, features);
                        } else {
                            // An unknown lint attribute is harmless. An unknown path,
                            // gate or test attribute makes the item's reachability uncertain.
                            let mut branch = Attributes::default();
                            branch.apply(nested, next, features);
                            self.indeterminate |= branch.disabled || branch.indeterminate
                                || branch.path.is_some() || branch.test;
                        }
                    }
                }
            }
            ["path", "=", literal] => {
                self.path = path_literal(literal);
                self.disabled |= self.path.is_none();
            }
            _ => self.test |= test_attribute(attr),
        }
    }
}

#[derive(Default)]
struct Declarations {
    feature_origin: Option<String>,
    indeterminate: bool,
    consts: BTreeMap<String, Vec<String>>,
    test_fns: BTreeSet<String>,
    enabled_mods: Vec<ModuleFile>,
}

enum ModuleFile {
    Explicit(ModulePath),
    Inferred(ModulePath),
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
fn declarations(text: &str, features: Option<&toml::Value>) -> Declarations {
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
                    attrs.apply(&attr, 64, features);
                    if let Some(Scope::Module { disabled, .. }) = scopes.last_mut() {
                        out.indeterminate |= !*disabled && !attrs.disabled && attrs.indeterminate;
                        *disabled |= attrs.disabled || attrs.indeterminate;
                    }
                } else {
                    pending.apply(&attr, 64, features);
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
            out.indeterminate |= !*parent_disabled && !pending.disabled && pending.indeterminate;
            let disabled = pending.disabled || pending.indeterminate || *parent_disabled;
            let segment = pending.path.as_deref().map_or(name, |target| target);
            // A file-level #[path] changes the base for the entire inline subtree.
            let module = match dir {
                ModulePath::SourceRelative(base) => ModulePath::SourceRelative(base.join(segment)),
                ModulePath::ModuleRelative(_) if pending.path.is_some() && scopes.len() == 1 => {
                    ModulePath::SourceRelative(PathBuf::from(segment))
                }
                ModulePath::ModuleRelative(base) => ModulePath::ModuleRelative(base.join(segment)),
            };
            if code.next_if(|(_, word, _)| *word == "{").is_some() {
                scopes.push(Scope::Module { dir: module, disabled });
            } else if !disabled && matches!(code.peek(), Some((_, ";", _))) {
                out.enabled_mods.push(if pending.path.is_some() {
                    ModuleFile::Explicit(module)
                } else {
                    ModuleFile::Inferred(module)
                });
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
        if (pending.test || pending.disabled || pending.indeterminate || pending.path.is_some()) && piece == "pub" {
            if code.next_if(|(_, word, _)| *word == "(").is_some() {
                group(&mut code).for_each(drop);
            }
            continue;
        }
        if (pending.test || pending.disabled || pending.indeterminate) && matches!(piece, "async" | "unsafe") {
            continue;
        }
        if (pending.test || pending.indeterminate) && !pending.disabled && piece == "fn"
            && matches!(scopes.last(), Some(Scope::Module { disabled: false, .. }))
            && let Some((TokenKind::Ident | TokenKind::RawIdent, name, _)) = code.next()
            && matches!(code.peek(), Some((TokenKind::OpenParen | TokenKind::Lt, _, _)))
        {
            let name = name.strip_prefix("r#").unwrap_or(name);
            if says_earlier(name) {
                if pending.indeterminate {
                    out.indeterminate = true;
                } else {
                    out.test_fns.insert(name.to_owned());
                }
            }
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
    Path::new(path).ancestors().skip(1).find_map(|dir| manifests.get(dir.to_str()?))
}

/// What the tree says at head.
#[derive(Default)]
struct Head {
    ambiguous: Vec<String>,
    indeterminate: BTreeMap<String, BTreeSet<PathBuf>>,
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
    let mut out = head.ambiguous.clone();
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
            if let Some(files) = head.indeterminate.get(krate) {
                out.push(format!("{LIST}: {name} of {path} names {test}, not proven reachable in {krate}: indeterminate cfg or cfg_attr in {files:?}"));
            } else {
                out.push(format!("{LIST}: the row of {name} of {path} names {test}, which no file of {krate} defines"));
            }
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
    let tracked = git(root, &["ls-files", "-z"]).unwrap_or_else(|e| fail(SCRIPT, &e));
    let files: Vec<String> = split_z(&tracked)
        .into_iter()
        .filter(|path| !path.split('/').any(|part| part == "target" || part == "vendor"))
        .collect();
    head_from_files(&files, |path| match std::fs::read_to_string(root.join(path)) {
        Ok(raw) => Some(raw),
        // A tracked file deleted in the working tree is gone.
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => fail(SCRIPT, &format!("{path}: {e}")),
    })
}

/// Resolve both manifest and module paths without walking above the checkout.
fn repository_path(path: &Path) -> Option<PathBuf> {
    let mut result = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir if result.pop() => {}
            Component::Normal(name) => result.push(name),
            Component::Prefix(_) | Component::RootDir | Component::ParentDir => return None,
        }
    }
    (!result.as_os_str().is_empty()).then_some(result)
}

/// Cache by repository path, including empty files (which can make a module
/// ambiguous). Read non-Rust extensions only when reached through a target or path.
struct Sources<'a, F> {
    tracked: BTreeMap<PathBuf, &'a str>,
    cache: BTreeMap<PathBuf, Option<Declarations>>,
    read: F,
}

impl<F: FnMut(&str) -> Option<String>> Sources<'_, F> {
    fn load(&mut self, path: &Path, origin: Option<(&str, &toml::Table)>) -> Option<&mut Declarations> {
        let name = *self.tracked.get(path)?;
        // Only feature-dependent files need a fresh interpretation across packages.
        if let Some((krate, _)) = origin
            && let Some(Some(found)) = self.cache.get(path)
            && found.feature_origin.as_deref().is_some_and(|prior| prior != krate)
        {
            self.cache.remove(path);
        }
        self.cache.entry(path.to_owned()).or_insert_with(|| {
            let text = (self.read)(name)?;
            let has_earlier = EARLIER.iter().any(|w| text.contains(w)) && WHAT.iter().any(|w| text.contains(w));
            if !has_earlier && !text.contains("mod") && !(scanned(name) && text.contains("const") && layout_name(&text)) {
                return Some(Declarations::default());
            }
            let mut found = declarations(&text, origin.and_then(|(_, doc)| doc.get("features")));
            if text.contains("feature") {
                found.feature_origin = origin.map(|(krate, _)| krate.to_owned());
            }
            Some(found)
        }).as_mut()
    }
}

/// Test-bearing targets, including explicit paths and Cargo's single-file and directory forms.
fn test_roots(
    doc: &toml::Table, krate: &Path, edition: &str, tracked: &BTreeMap<PathBuf, &str>, ambiguous: &mut Vec<String>,
) -> BTreeSet<PathBuf> {
    let Some(package) = doc.get("package") else { return BTreeSet::new() };
    let package = |key: &str| package.get(key);
    let enabled = |key: &str, default| package(key).and_then(toml::Value::as_bool).unwrap_or(default);
    let tested = |target: &toml::Value, default: bool| {
        target.get("test").and_then(toml::Value::as_bool).unwrap_or(default)
            && target.get("harness").and_then(toml::Value::as_bool) != Some(false)
    };
    let mut resolve = |kind: &str, name: &str, paths: &[&Path], test: bool| {
        if let [first, second, ..] = paths {
            ambiguous.push(format!("{}: ambiguous {kind} target `{name}`: both {} and {} exist",
                krate.display(), first.display(), second.display()));
            None
        } else {
            paths.first().filter(|_| test).map(|path| path.to_path_buf())
        }
    };
    let mut roots = BTreeSet::new();
    let lib = doc.get("lib");
    if lib.map_or_else(|| enabled("autolib", true), |lib| tested(lib, true)) {
        if let Some(path) = lib.and_then(|lib| lib.get("path")).and_then(toml::Value::as_str) {
            roots.extend(repository_path(&krate.join(path)));
        } else {
            let name = lib.and_then(|lib| lib.get("name")).or_else(|| package("name"))
                .and_then(toml::Value::as_str).unwrap_or("lib");
            let paths: Vec<_> = ["src/lib.bl", "src/lib.rs"].into_iter()
                .filter_map(|file| tracked.get_key_value(&krate.join(file)).map(|(path, _)| path.as_path()))
                .collect();
            roots.extend(resolve("lib", name, &paths, true));
        }
    }
    for (kind, auto, folder, default_test) in [
        ("bin", "autobins", "src/bin", true),
        ("test", "autotests", "tests", true),
        ("example", "autoexamples", "examples", false),
        ("bench", "autobenches", "benches", false),
    ] {
        let folder = krate.join(folder);
        let targets = doc.get(kind).and_then(toml::Value::as_list).unwrap_or_default();
        let discover = enabled(auto, edition != "2015" || targets.is_empty());
        // Written paths claim both their file and name within this kind.
        // A name alone needs inference even when discovery is disabled.
        let mut claimed = BTreeSet::new();
        let mut named = BTreeMap::new();
        for target in targets {
            let Some(name) = target.get("name").and_then(toml::Value::as_str).filter(|name| !name.is_empty()) else {
                continue;
            };
            let explicit = target.get("path").and_then(toml::Value::as_str);
            let test = tested(target, default_test);
            if let Some(path) = explicit.and_then(|path| repository_path(&krate.join(path))) {
                if test {
                    roots.insert(path.clone());
                }
                claimed.insert(path);
            }
            named.insert(name, explicit.is_none().then_some(test));
        }
        let mut inferred: BTreeMap<&str, Vec<&Path>> = BTreeMap::new();
        if kind == "bin" && let Some(name) = package("name").and_then(toml::Value::as_str) {
            for file in ["src/main.bl", "src/main.rs"] {
                if let Some((main, _)) = tracked.get_key_value(&krate.join(file)) && !claimed.contains(main) {
                    inferred.entry(name).or_default().push(main);
                }
            }
        }
        for (path, _) in tracked.range(folder.clone()..) {
            let Ok(file) = path.strip_prefix(&folder) else { break };
            if claimed.contains(path) || file.as_os_str().as_encoded_bytes().starts_with(b".") {
                continue;
            }
            let name = if file.components().count() == 1 && file.extension().is_some_and(|ext| ext == "rs" || ext == "bl") {
                file.file_stem()
            } else if file.components().count() == 2 && (file.ends_with("main.rs") || file.ends_with("main.bl")) {
                file.parent().and_then(Path::file_name)
            } else {
                None
            };
            if let Some(name) = name.and_then(|name| name.to_str()) {
                inferred.entry(name).or_default().push(path);
            }
        }
        for (name, paths) in inferred {
            let Some(test) = named.get(name).copied().unwrap_or(discover.then_some(default_test)) else { continue };
            roots.extend(resolve(kind, name, &paths, test));
        }
    }
    roots
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Lookup {
    Exact(PathBuf),
    Inferred(PathBuf),
}

/// Keep the originating target's package throughout the walk, even across package boundaries.
fn reachable_tests(
    doc: &toml::Table, krate: &str, edition: &str, sources: &mut Sources<'_, impl FnMut(&str) -> Option<String>>, head: &mut Head,
) {
    let mut tests = BTreeSet::new();
    let origin = Some((krate, doc));
    let roots = test_roots(doc, Path::new(krate), edition, &sources.tracked, &mut head.ambiguous);
    let mut pending: Vec<_> = roots.into_iter().map(Lookup::Exact).collect();
    let mut visited = BTreeSet::new();
    while let Some(entry) = pending.pop() {
        if !visited.insert(entry.clone()) {
            continue;
        }
        let (source, dir) = match entry {
            Lookup::Exact(path) => {
                let dir = path.with_file_name("");
                (path, dir)
            }
            Lookup::Inferred(dir) => {
                let candidates = [
                    dir.with_extension("bl"),
                    dir.with_extension("rs"),
                    dir.join("mod.bl"),
                    dir.join("mod.rs"),
                ];
                let existing: Vec<PathBuf> = candidates
                    .into_iter()
                    .filter(|candidate| sources.load(candidate, origin).is_some())
                    .collect();
                let source = match existing.as_slice() {
                    [] => continue,
                    [only] => only.clone(),
                    [first, second, ..] => {
                        head.ambiguous.push(format!(
                            "{krate}: ambiguous module: both {} and {} exist",
                            first.display(),
                            second.display()
                        ));
                        continue;
                    }
                };
                (source, dir)
            }
        };
        let Some(found) = sources.load(&source, origin) else { continue };
        if found.indeterminate {
            head.indeterminate.entry(krate.to_owned()).or_default().insert(source.clone());
        }
        tests.extend(found.test_fns.iter().cloned());
        for file in &found.enabled_mods {
            let (ModuleFile::Explicit(module) | ModuleFile::Inferred(module)) = file;
            let joined = match module {
                ModulePath::SourceRelative(path) => source.with_file_name(path),
                ModulePath::ModuleRelative(path) => dir.join(path),
            };
            if let Some(path) = repository_path(&joined) {
                pending.push(match file {
                    ModuleFile::Explicit(_) => Lookup::Exact(path),
                    ModuleFile::Inferred(_) => Lookup::Inferred(path),
                });
            }
        }
    }
    if !tests.is_empty() {
        head.tests.insert(krate.to_owned(), tests);
    }
}

fn head_from_files(files: &[String], read: impl FnMut(&str) -> Option<String>) -> Head {
    let mut head = Head::default();
    let mut sources = Sources {
        tracked: files.iter().map(|path| (PathBuf::from(path), path.as_str())).collect(),
        cache: BTreeMap::new(),
        read,
    };
    // Index workspace defaults before visiting members, independent of file order.
    let mut manifests = BTreeMap::new();
    let mut pending: BTreeSet<_> = files.iter()
        .filter(|path| path.as_str() == "Cargo.toml" || (path.starts_with("crates/") && path.ends_with("/Cargo.toml")))
        .map(PathBuf::from).collect();
    while let Some(path) = pending.pop_first() {
        let Some(&name) = sources.tracked.get(&path) else { continue };
        let Some(text) = (sources.read)(name) else { continue };
        let doc = toml::parse(&text).unwrap_or_else(|error| fail(SCRIPT, &format!("{name}: {}", error.display(&text))));
        let dir = path.with_file_name("");
        let workspace = doc.get("package").and_then(|p| p.get("workspace")).and_then(toml::Value::as_str)
            .map(|root| repository_path(&dir.join(root).join("Cargo.toml"))
                .unwrap_or_else(|| fail(SCRIPT, &format!("{name}: workspace outside checkout"))));
        if let Some(root) = &workspace && root != &path && !manifests.contains_key(root) {
            pending.insert(root.clone());
        }
        manifests.insert(path, (doc, workspace));
    }
    for (path, (doc, workspace)) in &manifests {
        let Some(krate) = path.to_str().and_then(|s| s.strip_suffix("/Cargo.toml")).filter(|s| s.starts_with("crates/")) else { continue };
        head.manifests.insert(krate.to_owned());
        let Some(package) = doc.get("package") else { continue };
        let edition = match package.get("edition") {
            None => "2015",
            Some(value) if value.get("workspace").and_then(toml::Value::as_bool) == Some(true) => {
                let defaults = |path: &Path| manifests.get(path).and_then(|(doc, _)| doc.get("workspace"));
                let root = match workspace {
                    Some(path) => defaults(path),
                    None => Path::new(krate).ancestors().find_map(|dir| defaults(&dir.join("Cargo.toml"))),
                };
                root.and_then(|w| w.get("package")).and_then(|p| p.get("edition")).and_then(toml::Value::as_str)
                    .unwrap_or_else(|| fail(SCRIPT, &format!("{krate}/Cargo.toml: missing inherited workspace.package.edition")))
            }
            Some(value) => value.as_str().unwrap_or_else(|| fail(SCRIPT, &format!("{krate}/Cargo.toml: invalid package.edition"))),
        };
        reachable_tests(doc, krate, edition, &mut sources, &mut head);
    }
    // Constants are inventoried independently of configuration and reachability.
    for path in files.iter().filter(|path| scanned(path)) {
        if let Some(found) = sources.load(Path::new(path), None) {
            for (name, value) in std::mem::take(&mut found.consts) {
                head.consts.insert((path.clone(), name), value);
            }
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
        git(root, &["cat-file", "blob", spec.as_str()]).unwrap_or_else(|e| fail(SCRIPT, &e))
    };
    let rows = there.contains(LIST).then(|| parse_rows(&show(LIST).replace("\r\n", "\n")).unwrap_or_else(|e| fail(SCRIPT, &format!("at {base}: {e}"))));
    // Deleted files need not appear in either the head inventory or Git's renames.
    let old_paths = rows.iter().flat_map(|list| list.keys().map(|(path, _)| path));
    let sources: BTreeSet<_> = paths.iter().copied()
        .chain(paths.iter().filter_map(|path| renames.get(*path)))
        .chain(old_paths)
        .collect();
    let mut consts = BTreeMap::new();
    for path in sources.into_iter().filter(|path| there.contains(path.as_str())) {
        for (name, value) in declarations(&show(path), None).consts {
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
    let declarations = |text: &str| declarations(text, None);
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
    let text = "pub const MAGIC: [u8; 7] = *b\"BLZ;X\\\"1\";\n\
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
        "#[test] fn r#previous_layout_is_refused() {}",
        "#[cfg_attr(test, test)] fn previous_layout_is_refused() {}",
        "#[cfg_attr(any(false, test), ignore, cfg_attr(test, test),)] fn previous_layout_is_refused() {}",
        "#[cfg(not(any()))] #[test] fn previous_layout_is_refused() {}",
        "#[cfg(any(false, all(test, true),))] #[test] fn previous_layout_is_refused() {}",
        "mod tests { #[test] fn previous_layout_is_refused() {} }",
        "#[test] #[should_panic] fn // comment\n previous_layout_is_refused() {}",
        "#[blaze::test] #[ignore] #[cfg(test)] /// docs\n pub(crate) fn /* comment */\n previous_layout_is_refused() {}",
        "#[::blaze::test(seed = 3)] fn previous_layout_is_refused() {}",
    ] {
        expect(declarations(source).test_fns.contains("previous_layout_is_refused"), "test attributes survive comments and other attributes");
    }
    assert_eq!(path_literal(r#""a\\b\"c.rs""#).as_deref(), Some("a\\b\"c.rs"));
    assert_eq!(path_literal(r#""\x63us\u{74}om.rs""#).as_deref(), Some("custom.rs"));
    assert_eq!(path_literal(r#""\xFF.rs""#), None);
    assert_eq!(path_literal(r###"r##"a\b"c.rs"##"###).as_deref(), Some("a\\b\"c.rs"));
    for prefix in ["", "r"] {
        assert_eq!(path_literal(&format!("{prefix}\"a\r\nb\"")).as_deref(), Some("a\nb"));
        assert_eq!(path_literal(&format!("{prefix}\"a\rb\"")), None);
        assert_eq!(path_literal(&format!("{prefix}\"a\r\r\nb\"")), None);
    }
    assert_eq!(path_literal("\"a\\\r\n \r\nb\"").as_deref(), Some("ab"));
    assert_eq!(path_literal("\"a\\\n \rb\""), None);
    let discover = |sources: &[(&str, &str)]| {
        let paths: Vec<_> = sources.iter().map(|(path, _)| (*path).to_owned()).collect();
        head_from_files(&paths, |path| {
            sources.iter().find(|(file, _)| *file == path).map(|(_, source)| (*source).to_owned())
        })
    };
    for (workspace, package, tests, bins) in [
        ("2024", "edition = '2015'", false, false),
        ("2015", "edition.workspace = true", false, false),
        ("2024", "edition.workspace = true", true, true),
        ("2015", "workspace = '../../apps'\nedition.workspace = true", true, true),
        ("2024", "edition = '2015'\nautotests = true", true, false),
        ("2015", "edition = '2024'\nautotests = false", false, true),
    ] {
        let found = discover(&[
            ("Cargo.toml", &format!("[workspace.package]\nedition = '{workspace}'")),
            ("apps/Cargo.toml", "[workspace.package]\nedition = '2024'"),
            ("crates/p/Cargo.toml", &format!(
                "[package]\nname = 'p'\n{package}\n[[test]]\nname = 'one'\n[[bin]]\nname = 'two'"
            )),
            ("crates/p/tests/one.rs", "#[test] fn old_layout() {}"),
            ("crates/p/src/bin/two.rs", "#[test] fn old_magic() {}"),
            ("crates/p/tests/extra.rs", "#[test] fn old_format() {}"),
            ("crates/p/src/main.rs", "#[test] fn old_version() {}"),
        ]);
        let credited = |name: &str| found.tests.get("crates/p").is_some_and(|names| names.contains(name));
        assert!(credited("old_layout") && credited("old_magic"));
        assert_eq!((credited("old_format"), credited("old_version")), (tests, bins), "{workspace} {package}");
    }
    for kind in ["bin", "test", "example", "bench"] {
        for name in ["", "name = ''", "name = 42"] {
            let found = discover(&[
                ("crates/p/Cargo.toml", &format!(
                    "[package]\nname = 'p'\n[[{kind}]]\n{name}\npath = 'custom.bl'\ntest = true"
                )),
                ("crates/p/custom.bl", "#[test] fn old_layout() {}"),
            ]);
            assert!(found.tests.is_empty(), "{kind} {name}");
        }
    }
    for stem in ["src/lib", "src/main", "src/bin/tool", "src/bin/tool/main", "tests/read", "tests/read/main"] {
        let manifest = ("crates/p/Cargo.toml", "[package]\nname = 'p'");
        let bl = format!("crates/p/{stem}.bl");
        let rs = format!("crates/p/{stem}.rs");
        let target = (bl.as_str(), "#[test] fn old_layout() {}");
        let found = discover(&[manifest, target]);
        assert_eq!(found.tests.get("crates/p"), Some(&BTreeSet::from(["old_layout".to_owned()])), "{stem}");
        let collision = discover(&[manifest, target, (&rs, "")]);
        assert!(collision.tests.is_empty(), "{stem}");
        assert!(matches!(collision.ambiguous.as_slice(), [issue] if issue.contains(&bl) && issue.contains(&rs)));
    }
    for (target, resolved) in [
        ("", false),
        ("[[test]]\nname = 'read'", false),
        ("[[test]]\nname = 'read'\npath = 'tests/read.rs'", true),
    ] {
        let found = discover(&[
            ("crates/p/Cargo.toml", &format!("[package]\nname = 'p'\nedition = '2024'\n{target}")),
            ("crates/p/tests/read.rs", "#[test] fn old_layout() {}"),
            ("crates/p/tests/read/main.rs", "#[test] fn old_magic() {}"),
        ]);
        if resolved {
            assert!(found.ambiguous.is_empty());
            assert_eq!(found.tests.get("crates/p"), Some(&BTreeSet::from(["old_layout".to_owned()])));
        } else {
            assert!(matches!(found.ambiguous.as_slice(), [issue] if issue.contains("read")));
            assert!(found.tests.is_empty());
        }
    }
    let sources = [
        ("crates/origin/Cargo.toml", r#"
            [package]
            name = "origin"
            [features]
            records = []
            [lib]
            path = "./src/../src/lib.rs"
            [[bin]]
            name = "disabled"
            path = "src/lib.rs"
            test = false
            [[test]]
            name = "enabled"
            path = "tests/shared.rs"
            [[test]]
            name = "disabled_alias"
            path = "./tests/shared.rs"
            test = false
            [[test]]
            name = "disabled"
            path = "./tests/../tests/disabled.rs"
            test = false
            [[example]]
            name = "reader"
            test = true
            [[bench]]
            name = "check"
            path = "./benches/check.rs"
            test = true
            [[bench]]
            name = "manual"
            test = true
            harness = false
        "#),
        ("crates/origin/src/lib.rs", r#"
            const MAGIC: u8 = 1;
            #[path = "../../shared/src/cases.inc"] mod shared;
            #[cfg(unix)] mod platform;
            #[cfg_attr(unix, path = "alternate.rs")] mod selected;
            mod ambiguous;
        "#),
        ("crates/shared/Cargo.toml", "[package]\nname = 'shared'"),
        ("crates/shared/src/lib.rs", r#"#[path = "cases.inc"] mod cases;"#),
        ("crates/shared/src/cases.inc", r#"#[cfg(feature = "records")] #[test] fn previous_layout() {}"#),
        ("crates/origin/src/platform.rs", "#[cfg(not(unix))] #[test] fn old_magic() {}"),
        ("crates/origin/src/selected.rs", "#[cfg(unix)] #[test] fn old_schema() {}"),
        ("crates/origin/src/alternate.rs", "#[test] fn old_version() {}"),
        ("crates/origin/src/ambiguous.rs", ""),
        ("crates/origin/src/ambiguous/mod.rs", "#[test] fn old_layout() {}"),
        ("crates/origin/tests/disabled.rs", "#[test] fn old_formats() {}"),
        ("crates/origin/tests/shared.rs", "#[test] fn previous_version() {}"),
        ("crates/origin/tests/.hidden.rs", "#[test] fn old_versions() {}"),
        ("crates/origin/src/bin/.hidden/main.rs", "#[test] fn old_schemas() {}"),
        ("crates/origin/examples/reader/main.rs", "#[test] fn previous_format() {}"),
        ("crates/origin/benches/check.rs", "#[test] fn previous_schema() {}"),
        ("crates/origin/benches/manual.rs", "#[test] fn old_format() {}"),
        ("crates/paired/Cargo.toml", "[package]\nname = 'paired'"),
        ("crates/paired/src/lib.rs", "#[cfg(test)] mod tests; #[cfg(not(test))] mod tests;"),
        ("crates/paired/src/tests.rs", "#[test] fn old_format() {}"),
        ("crates/raw/Cargo.toml", "[package]\nname = 'raw'"),
        ("crates/raw/src/lib.rs", r##"#[cfg(any())] #[path = r#"custom.rs"#] mod tests;"##),
        ("crates/raw/src/custom.rs", "#[test] fn old_format() {}"),
        ("crates/parent/Cargo.toml", "[package]\nname = 'parent'"),
        ("crates/parent/src/lib.rs", r#"#[cfg(any())] #[path = "../custom.rs"] mod tests;"#),
        ("crates/parent/custom.rs", "#[test] fn old_format() {}"),
        ("crates/directory/Cargo.toml", "[package]\nname = 'directory'"),
        ("crates/directory/src/lib.rs", r##"#[cfg(any())] #[path = r#"../legacy/mod.rs"#] mod legacy;"##),
        ("crates/directory/legacy/mod.rs", "mod checks; #[test] fn old_version() {}"),
        ("crates/directory/legacy/checks.rs", "#[test] fn old_format() {}"),
        ("crates/a/Cargo.toml", "[package]\nname = 'a'"),
        ("crates/b/Cargo.toml", "[package]\nname = 'b'"),
        ("crates/b/src/lib.rs", r#"mod outer; mod tests; #[cfg(any())] #[path = "\x63ustom.rs"] mod tests;"#),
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
        ("crates/a/src/tests.rs", "mod nested; #[test] fn previous_layout_is_refused() {}"),
        ("crates/a/src/tests/nested.rs", "#[test] fn old_schema() {}"),
        ("crates/a/src/outer/child/mod.rs", "#[test] fn old_format() {}"),
        ("crates/a/src/disk.rs", "#[cfg(not(test))] mod tests;"),
        ("crates/a/src/disk/tests.rs", "#[test] fn old_version() {}"),
        ("crates/a/src/lib.rs", "mod disk; mod tests_extra; #[cfg(any())] mod tests; #[cfg(not(test))] mod outer { mod child; }"),
        ("crates/a/src/tests_extra.rs", "#[test] fn previous_magic() {}"),
        ("crates/a/src/orphan.rs", "mod nested; #[test] fn old_layout() {}"),
        ("crates/a/src/orphan/nested.rs", "#[test] fn old_schema() {}"),
        ("crates/targets/Cargo.toml", "[package]\nname = 'targets'\nautobins = false\n[lib]\npath = 'source/root.rs'\n"),
        ("crates/targets/source/root.rs", r#"#[path = "\x63ustom.rs"] mod checks;"#),
        ("crates/targets/source/custom.rs", "#[test] fn r#old_layout() {}"),
        ("crates/targets/src/lib.rs", "#[test] fn old_version() {}"),
        ("crates/targets/src/bin/orphan.rs", "#[test] fn old_schema() {}"),
        ("crates/targets/tests/read.rs", "mod cases;"),
        ("crates/targets/tests/cases/mod.rs", "#[test] fn old_format() {}"),
    ];
    let discovered = discover(&sources);
    assert_eq!(discovered.tests.get("crates/paired"), Some(&BTreeSet::from(["old_format".to_owned()])));
    assert_eq!(discovered.tests.get("crates/origin"), Some(&BTreeSet::from([
        "previous_layout".to_owned(), "previous_format".to_owned(), "previous_schema".to_owned(), "previous_version".to_owned(),
    ])));
    assert!(!discovered.tests.contains_key("crates/shared"));
    assert!(discovered.indeterminate.contains_key("crates/origin"));
    assert!(matches!(discovered.ambiguous.as_slice(), [issue] if issue.contains("ambiguous module")));
    let uncertain = BTreeMap::from([(
        ("crates/origin/src/lib.rs".to_owned(), "MAGIC".to_owned()),
        Verdict::Test("old_magic".to_owned()),
    )]);
    assert!(problems(&discovered, &uncertain, None).iter().any(|msg| msg.contains("indeterminate cfg")));
    assert!(!discovered.tests.contains_key("crates/raw"));
    assert!(!discovered.tests.contains_key("crates/parent"));
    assert!(!discovered.tests.contains_key("crates/directory"));
    assert_eq!(discovered.tests.get("crates/b"), Some(&BTreeSet::from(["old_format".to_owned()])));
    assert_eq!(discovered.tests.get("crates/targets"), Some(&BTreeSet::from(["old_layout".to_owned(), "old_format".to_owned()])));
    expect(
        discovered.tests.get("crates/a") == Some(&BTreeSet::from(["previous_magic".to_owned()])),
        "disabled and orphan modules exclude their descendants but preserve declared siblings",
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
        ..Head::default()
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
        ..Head::default()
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
        ..Head::default()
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
