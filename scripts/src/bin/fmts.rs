//! fmts: blaze's own code formats text through blaze-text, and what still goes through
//! `core::fmt` only goes down, per crate (AGENTS.md bump-allocate, rule 11; D-row "blaze's own
//! code formats through blaze-text"). `DOC` below is what its usage error prints; it says what
//! is counted, what the token scan misses, which code is a test's, and the bridge exempted.
//!
//!     blaze run -q -p scripts --bin fmts -- '{"command": "check", "base": "origin/main"}'
//!     blaze run -q -p scripts --bin fmts -- '{"command": "write"}'
//!     blaze run -q -p scripts --bin fmts -- selftest
//!
//! Why (2026-11-27): crates/blaze-text (re-exported by bstd) replaces `core::fmt`: `Put` sinks,
//! `Writes` chains, `Show` in place of `Display`, `Writes::debug`/`Dbg`/`DebugForm` in place of
//! `derive(Debug)` (read by compile-time reflection), `text_in` in place of `format!`,
//! `show_with` in place of `format_args!`, and `adapt::Shown` / `PutDisplay::put_display` as the
//! only bridges to `core::fmt`. The owner asked that day whether the tree should be using bstd's
//! debug and display; the answer was yes, with about 14,500 `Display`/`Debug` impls and derives
//! in crates/ against 4 `Shown` bridges and nothing holding the number down. This holds it.
//!
//! Test code, the walk (`CrateScope::AllDirs`), the comparison of one column with its rows and
//! the base's (`ratchet::problems`, called once a column) and the diff's added lines are
//! `blaze_script::ratchet`'s; the five-column list and its base read are this file's, as
//! untyped.rs's are its own.

/// What the usage error prints.
const DOC: &str = r#"fmts: what still formats through `core::fmt` only goes down, per crate (AGENTS.md bump-allocate, rule 11).

    blaze run -q -p scripts --bin fmts -- '{"command": "check", "base": "<rev>"}'
    blaze run -q -p scripts --bin fmts -- '{"command": "write"}'
    blaze run -q -p scripts --bin fmts -- selftest

    command   check   each crate's count in each column equals its row's in the list: one over
                      is refused (its new sites named given `base`), one under must be lowered
                      with `write`; a crate with no row is held to 0 in every column; with
                      `base`, no column of a row is above the base's (CI)
              write   write the list from the tree as it is
    root      the checkout (".")
    base      the commit the change is against, or null: its list (`git show`) holds every
              row down, and the lines added since it (`git diff --unified=0`) name a crate's
              new sites

The list's row is `<crate><TAB><display><TAB><debug_impl><TAB><debug_derive><TAB><macros><TAB><fmt_paths>`,
of `.rs` files under crates/ (a directory named `target` is not read). Read from the tokens
(comments, strings, raw and byte strings and character literals skipped), counted at a line:
  display       `impl .. Display for ..` (the `impl`'s line), the trait written `Display`,
                `fmt::Display` or `core::fmt::Display` (`std`, `alloc` alike), its `for` the
                first at the header's top level that is not `for<..>`
  debug_impl    `impl .. Debug for ..`, likewise
  debug_derive  each `Debug` (or `fmt::Debug`, `core::fmt::Debug`) in a `derive(..)`, in an
                attribute or a `cfg_attr`'s (the `Debug`'s line)
  macros        `format!`, `write!`, `writeln!`, `format_args!`, `print!`, `println!`,
                `eprint!`, `eprintln!` (any path before them), and `panic!` whose format
                string has an argument: a `,` at its top level, or a `{` (not `{{`) in its
                first literal (`panic!("bare")` is not counted)
  fmt_paths     each `core::fmt`, `std::fmt` or `alloc::fmt` path, each `fmt` in a group
                after `core::`, `std::` or `alloc::` (`use std::{fmt, io}`), and each `fmt::`
                not after `::` (`fmt::Formatter`, `fmt::Write`) in a file that has one of the
                first two
One site can count in two columns (`impl fmt::Display for` is a `display` and a `fmt_paths`):
the columns are held apart, and both fall when the impl becomes a `Show`.
The count is read from tokens, with no names resolved, so it differs from a lint's:
  missed  `fmt` brought in by a glob (`use super::*`) or a re-export, then named bare; a
          `Display`/`Debug` imported under another name; a macro a macro builds from tokens
  over    a crate's own trait named `Display` or `Debug`; a crate's own `mod fmt` named bare
          in a file that also names `core::fmt` (blaze-lower, blaze-build have one)

The bridge is exempt by path: crates/blaze-text/src/adapt.rs, and any file under
crates/blaze-text/src/adapt/ (`Shown`, `PutDisplay`: the one module that names `core::fmt`).

A site in test code is not counted. Test code is, and nothing else is:
  - a file under a directory named `tests` or `benches`, or named `tests.rs` or `test.rs`;
  - a file that says `#![cfg(test)]`;
  - the item after `#[cfg(test)]` or `#[cfg(all(test, ...))]`, or after `#[test]` or another
    attribute whose path ends in the word `test` (`#[tokio::test]`, not `#[test_case]`), from
    the attribute's line to the line of the `}` or `;` that ends the item; an attribute whose
    item does not end before its block does covers its own line only;
  - the file of a module declared out of line in test code (`#[cfg(test)] mod t;`, or any
    `mod m;` in a test file): `m.rs` or `m/mod.rs` beside a crate root (`lib.rs`, `main.rs`,
    `mod.rs`, `build.rs`, a file of a `bin` directory), else in the directory named for the
    declaring file. A `#[path]` is not followed, so such a module counts.
Everything else counts, build scripts and binaries included.

A crate is the nearest directory above the file, under crates/, that holds a Cargo.toml, named
by its path under crates/ (`blaze-cargo`, `harness/harness-native`).
"#;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    path::{Path, PathBuf},
};

use blaze_script::{
    TempDir, fail, git,
    input::{self, Fields, Input, InputError},
    ratchet::{self, CrateScope, Hit, MovedCount, Moves, Policy, Tests, comment_end, ident_len, quote_end, string_end, word_end},
    read_text,
};

const SCRIPT: &str = "fmts";
/// The list, from the root.
const LIST: &str = "tools/ratchets/fmt.txt";
/// The bridge to `core::fmt`, exempt: this file, and every file under the directory of its name.
const BRIDGE: [&str; 4] = ["crates", "blaze-text", "src", "adapt.rs"];
/// The format macros counted whatever their arguments.
const MACROS: [&str; 8] = ["format", "write", "writeln", "format_args", "print", "println", "eprint", "eprintln"];
/// The path roots whose `fmt` is `core::fmt`.
const ROOTS: [&str; 3] = ["core", "std", "alloc"];
/// What every message about a crate over its row ends with.
const RULE: &str = "AGENTS.md bump-allocate (rule 11): text goes through blaze-text, never `core::fmt`, whose \
                    `fmt::Arguments`, `dyn Write` and function pointer per argument are slow, large and opaque";
/// The list's first lines.
const HEADER: &str = "# What still formats through `core::fmt` outside test code, by crate (its directory under\n\
                      # crates/), read from the tokens: `impl .. Display for` and `impl .. Debug for` (the trait\n\
                      # `core|std::fmt`'s), `Debug` in a `derive(..)`, the macros `format!`, `write!`, `writeln!`,\n\
                      # `format_args!`, `print!`, `println!`, `eprint!`, `eprintln!` and `panic!` with a format\n\
                      # argument, and paths naming `core::fmt` or `std::fmt` (in a `use` or inline: `fmt::Formatter`).\n\
                      # crates/blaze-text/src/adapt.rs, the one bridge, is exempt by path. Only falls; a crate with\n\
                      # no row is held to 0 in every column. The way down: `Show` for `Display`, `Writes::debug` or\n\
                      # `DebugForm` for `Debug`, `text_in` for `format!`, `show_with` for `format_args!`, and\n\
                      # `Shown` only at a foreign border (AGENTS.md bump-allocate; crates/blaze-text).\n\
                      # Written by scripts/src/bin/fmts.rs (`scripts fmts '{\"command\":\"write\"}'`), checked in CI.\n\
                      # crate\tdisplay\tdebug_impl\tdebug_derive\tmacros\tfmt_paths\n";

struct Args {
    command: String,
    root: String,
    base: Option<String>,
}

impl Input for Args {
    const FIELDS: &'static [&'static str] = &["command", "root", "base"];

    fn parse(f: &Fields<'_>) -> Result<Args, InputError> {
        Ok(Args {
            command: f.one_of("command", &["check", "write"], None)?,
            root: f.str("root", Some("."))?,
            base: f.str_or_null("base")?,
        })
    }
}

/// What a site is: the list's columns, in their order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    /// `impl .. Display for ..`.
    Display,
    /// `impl .. Debug for ..`.
    DebugImpl,
    /// `Debug` in a `derive(..)`.
    DebugDerive,
    /// A format macro.
    Macro,
    /// A path naming `core::fmt`.
    FmtPath,
}

const KINDS: [Kind; 5] = [Kind::Display, Kind::DebugImpl, Kind::DebugDerive, Kind::Macro, Kind::FmtPath];

impl Kind {
    /// Its column in a row, from 0.
    const fn column(self) -> usize {
        match self {
            Kind::Display => 0,
            Kind::DebugImpl => 1,
            Kind::DebugDerive => 2,
            Kind::Macro => 3,
            Kind::FmtPath => 4,
        }
    }

    /// Its column's name in the header and in messages.
    const fn name(self) -> &'static str {
        match self {
            Kind::Display => "display",
            Kind::DebugImpl => "debug_impl",
            Kind::DebugDerive => "debug_derive",
            Kind::Macro => "macros",
            Kind::FmtPath => "fmt_paths",
        }
    }

    /// What its sites are, for a message: `<n> <what>`.
    const fn what(self) -> &'static str {
        match self {
            Kind::Display => "`impl Display` blocks",
            Kind::DebugImpl => "`impl Debug` blocks",
            Kind::DebugDerive => "`derive(Debug)`s",
            Kind::Macro => "`core::fmt` macros (`format!`, `write!`, `println!`, `panic!` with arguments, ..)",
            Kind::FmtPath => "paths naming `core::fmt`",
        }
    }

    /// What to write instead, for a message.
    const fn instead(self) -> &'static str {
        match self {
            Kind::Display => {
                "`impl Show for T` (`fn show<P: Put + ?Sized>(&self, out: &mut P)`, a `Writes` chain into the caller's \
                 sink); where a foreign API needs `Display` (`core::error::Error`), one bridging impl through \
                 `blaze_text::adapt::Shown`"
            }
            Kind::DebugImpl => {
                "`impl DebugForm for T` for a form of its own, or nothing: `out.debug(&x)` reads any type by \
                 compile-time reflection with no impl and no bound"
            }
            Kind::DebugDerive => {
                "drop the derive: `out.debug(&x)` (`Writes::debug`, `Dbg`) reads the type by compile-time reflection; \
                 `DebugForm` where its form must differ"
            }
            Kind::Macro => {
                "a `Writes` chain into the caller's `Put` (`out.str(\"x = \").int(x)`); `text_in(alloc, |out| ..)` for \
                 `format!`, `show_with(|out| ..)` for `format_args!`, bstd's `out.line_with(cx, |o| ..)` for \
                 `println!`; a `panic!` with a bare literal"
            }
            Kind::FmtPath => {
                "blaze-text's names (`Put`, `Writes`, `Show`, `DebugForm`) in place of `fmt::Formatter`, `fmt::Write`, \
                 `fmt::Display`; `core::fmt` only in crates/blaze-text/src/adapt.rs"
            }
        }
    }
}

/// A crate's counts, by [`Kind::column`].
type Row = [usize; 5];

type Site = Hit<Kind>;

/// The counts of `sites`, by kind.
fn tally(sites: &[Site]) -> Row {
    let mut row = [0; 5];
    for it in sites {
        row[it.what.column()] += 1;
    }
    row
}

/// The list read wrong: where, and what is wrong there.
#[derive(Debug, Clone, PartialEq, Eq)]
enum ListError {
    /// A line (from 1) that is not a row, a comment or blank.
    NotARow { line: usize, text: String },
    /// A crate's second row, at its line (from 1).
    TwoRows { line: usize, krate: String },
}

impl fmt::Display for ListError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ListError::NotARow { line, text } => write!(
                f,
                "{LIST}:{line}: {text:?} is not `<crate><TAB><display><TAB><debug_impl><TAB><debug_derive><TAB><macros><TAB><fmt_paths>`"
            ),
            ListError::TwoRows { line, krate } => write!(f, "{LIST}:{line}: `{krate}` has two rows"),
        }
    }
}

/// The base could not be read: which base, and what of it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum BaseError {
    /// The base's list does not read.
    List { base: String, error: ListError },
    /// Git or its diff failed (`blaze_script::ratchet::BaseError`).
    Ratchet(ratchet::BaseError),
}

impl fmt::Display for BaseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BaseError::List { base, error } => write!(f, "at the base {base}: {error}"),
            BaseError::Ratchet(error) => fmt::Display::fmt(error, f),
        }
    }
}

impl core::error::Error for ListError {}
impl core::error::Error for BaseError {}

/// What a token is, as [`sites`] reads them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tok {
    /// An identifier or keyword (a raw one, `r#fn`, whole).
    Word,
    /// A string literal of any kind (`"..."`, `r#"..."#`, `b"..."`, `c"..."`) or a byte literal.
    Str,
    /// `::`.
    Path,
    /// `->` or `=>`: never an angle bracket.
    Arrow,
    /// Any other ASCII punctuation, one byte.
    Punct(u8),
}

/// One token: what it is, its bytes in the text, and its line (from 1).
#[derive(Debug, Clone, Copy)]
struct Token {
    tok: Tok,
    at: usize,
    end: usize,
    line: usize,
}

/// The tokens of `text`, comments, character literals, lifetimes' ticks, numbers and whitespace
/// left out, as `blaze_script::ratchet::item_end` reads them. A byte that is not ASCII outside
/// a literal or a comment is no token.
fn tokens(text: &str) -> Vec<Token> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    // The line of byte `counted`, kept up to date as tokens are pushed.
    let mut line = 1;
    let mut counted = 0;
    let mut at = 0;
    // Bounded: every turn moves `at` forward, to the end of the text at most.
    while at < bytes.len() {
        let byte = bytes[at];
        let next = bytes.get(at + 1).copied();
        let (tok, end) = match byte {
            b'/' if next == Some(b'/') => (None, text[at..].find('\n').map_or(bytes.len(), |n| at + n)),
            b'/' if next == Some(b'*') => (None, comment_end(bytes, at)),
            b'"' => (Some(Tok::Str), string_end(bytes, at + 1)),
            b'\'' => (None, quote_end(text, at)),
            b':' if next == Some(b':') => (Some(Tok::Path), at + 2),
            b'-' | b'=' if next == Some(b'>') => (Some(Tok::Arrow), at + 2),
            b'_' | b'a'..=b'z' | b'A'..=b'Z' => {
                let end = word_end(text, at);
                // A prefixed literal (`r"..."`, `b'x'`) holds a quote; a raw identifier does not.
                let literal = text[at..end].contains(['"', '\'']);
                (Some(if literal { Tok::Str } else { Tok::Word }), end)
            }
            // A number's digits and suffix (`1u8`, `0x1F`): never the start of a word.
            b'0'..=b'9' => (None, at + ident_len(&bytes[at..])),
            _ if byte.is_ascii_whitespace() || !byte.is_ascii() => (None, at + 1),
            _ => (Some(Tok::Punct(byte)), at + 1),
        };
        if let Some(tok) = tok {
            line += bytes[counted..at].iter().filter(|b| **b == b'\n').count();
            counted = at;
            out.push(Token { tok, at, end, line });
        }
        at = end.max(at + 1);
    }
    out
}

/// The word token `i` of `toks` is, or `None`.
fn word<'t>(text: &'t str, toks: &[Token], i: usize) -> Option<&'t str> {
    toks.get(i).filter(|it| it.tok == Tok::Word).map(|it| &text[it.at..it.end])
}

fn is(toks: &[Token], i: usize, tok: Tok) -> bool {
    toks.get(i).is_some_and(|it| it.tok == tok)
}

/// The index of the token that closes the bracket at `open` (`(`, `[` or `{`), every kind
/// nested; `None` when the text ends first.
fn close(toks: &[Token], open: usize) -> Option<usize> {
    let mut depth: usize = 0;
    for (i, it) in toks.iter().enumerate().skip(open) {
        match it.tok {
            Tok::Punct(b'(' | b'[' | b'{') => depth += 1,
            Tok::Punct(b')' | b']' | b'}') => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether the word at `i` (`Display`, `Debug`) is `core::fmt`'s as written: bare, or after
/// `fmt::`, or after `core::fmt::` (`std`, `alloc` alike; a leading `::` allowed).
fn names_fmt(text: &str, toks: &[Token], i: usize) -> bool {
    let mut segments: Vec<&str> = Vec::new();
    let mut j = i;
    // Bounded: `j` falls by two a turn.
    while j >= 2 && is(toks, j - 1, Tok::Path) {
        let Some(segment) = word(text, toks, j - 2) else { break };
        segments.push(segment);
        j -= 2;
    }
    match segments.as_slice() {
        [] | ["fmt"] => true,
        ["fmt", root] => ROOTS.contains(root),
        _ => false,
    }
}

/// The trait word of the `impl` at `i` when it is `impl .. <Trait> for ..`: the last word at the
/// top level between the `impl`'s generics and its first top-level `for` that is not `for<..>`;
/// `None` for an inherent impl, an `impl Trait` type (no `for` before a `{`, `;`, `where` or a
/// bracket closing around it) or the text's end.
fn impl_trait(text: &str, toks: &[Token], i: usize) -> Option<usize> {
    let mut j = i + 1;
    if is(toks, j, Tok::Punct(b'<')) {
        let mut angle: usize = 0;
        // Bounded: `j` rises a turn, to the end of the tokens at most.
        while j < toks.len() {
            match toks[j].tok {
                Tok::Punct(b'<') => angle += 1,
                Tok::Punct(b'>') => {
                    angle = angle.saturating_sub(1);
                    if angle == 0 {
                        break;
                    }
                }
                _ => {}
            }
            j += 1;
        }
        j += 1;
    }
    let (mut angle, mut brackets, mut last): (usize, usize, Option<usize>) = (0, 0, None);
    // Bounded: `j` rises a turn, to the end of the tokens at most.
    while j < toks.len() {
        match toks[j].tok {
            Tok::Punct(b'{' | b';') if brackets == 0 => return None,
            Tok::Punct(b'(' | b'[') => brackets += 1,
            Tok::Punct(b')' | b']') => brackets = brackets.checked_sub(1)?,
            Tok::Punct(b'<') => angle += 1,
            Tok::Punct(b'>') => angle = angle.saturating_sub(1),
            Tok::Word if angle == 0 && brackets == 0 => match word(text, toks, j) {
                Some("for") if !is(toks, j + 1, Tok::Punct(b'<')) => return last,
                Some("where") => return None,
                _ => last = Some(j),
            },
            _ => {}
        }
        j += 1;
    }
    None
}

/// Whether the `panic!` whose group opens at `open` has a format argument: a `,` at the group's
/// top level, or a `{` that is not `{{` in a literal that is its first token.
fn panic_has_argument(text: &str, toks: &[Token], open: usize) -> bool {
    let Some(end) = close(toks, open) else { return false };
    let mut depth: usize = 0;
    for it in &toks[open + 1..end] {
        match it.tok {
            Tok::Punct(b'(' | b'[' | b'{') => depth += 1,
            Tok::Punct(b')' | b']' | b'}') => depth = depth.saturating_sub(1),
            Tok::Punct(b',') if depth == 0 => return true,
            _ => {}
        }
    }
    toks.get(open + 1).is_some_and(|first| first.tok == Tok::Str && text[first.at..first.end].replace("{{", "").contains('{'))
}

/// The sites of `text`, as (line from 1, kind), sorted by line then column, test code included:
/// `ratchet::walk_with` takes it out.
fn sites(text: &str) -> Vec<(usize, Kind)> {
    let toks = tokens(text);
    let mut out: Vec<(usize, Kind)> = Vec::new();
    // The `fmt` words already counted as a group's member (`use std::{fmt, io}`).
    let mut members: BTreeSet<usize> = BTreeSet::new();
    // Whether the file names `core::fmt` by a rooted path or a group: then a bare `fmt::` is it.
    let mut imports = false;
    for i in 0..toks.len() {
        let Some(name) = word(text, &toks, i) else { continue };
        let line = toks[i].line;
        match name {
            "impl" => {
                if let Some(at) = impl_trait(text, &toks, i) {
                    let kind = match word(text, &toks, at) {
                        Some("Display") => Some(Kind::Display),
                        Some("Debug") => Some(Kind::DebugImpl),
                        _ => None,
                    };
                    if let Some(kind) = kind.filter(|_| names_fmt(text, &toks, at)) {
                        out.push((line, kind));
                    }
                }
            }
            "derive" if is(&toks, i + 1, Tok::Punct(b'(')) => {
                let end = close(&toks, i + 1).unwrap_or(toks.len());
                for j in i + 2..end {
                    if word(text, &toks, j) == Some("Debug") && names_fmt(text, &toks, j) {
                        out.push((toks[j].line, Kind::DebugDerive));
                    }
                }
            }
            _ if is(&toks, i + 1, Tok::Punct(b'!')) && matches!(toks.get(i + 2).map(|it| it.tok), Some(Tok::Punct(b'(' | b'[' | b'{'))) => {
                if MACROS.contains(&name) || (name == "panic" && panic_has_argument(text, &toks, i + 2)) {
                    out.push((line, Kind::Macro));
                }
            }
            _ if ROOTS.contains(&name) && is(&toks, i + 1, Tok::Path) => {
                if word(text, &toks, i + 2) == Some("fmt") {
                    imports = true;
                    out.push((line, Kind::FmtPath));
                } else if is(&toks, i + 2, Tok::Punct(b'{')) {
                    let end = close(&toks, i + 2).unwrap_or(toks.len());
                    let mut depth: usize = 0;
                    for j in i + 2..end {
                        match toks[j].tok {
                            Tok::Punct(b'{') => depth += 1,
                            Tok::Punct(b'}') => depth = depth.saturating_sub(1),
                            Tok::Word
                                if depth == 1
                                    && word(text, &toks, j) == Some("fmt")
                                    && matches!(toks[j - 1].tok, Tok::Punct(b'{' | b',')) =>
                            {
                                imports = true;
                                members.insert(j);
                                out.push((toks[j].line, Kind::FmtPath));
                            }
                            _ => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }
    // A bare `fmt::`, once the file is known to bring `core::fmt` in.
    if imports {
        for i in 0..toks.len() {
            let bare = word(text, &toks, i) == Some("fmt")
                && is(&toks, i + 1, Tok::Path)
                && (i == 0 || !is(&toks, i - 1, Tok::Path))
                && !members.contains(&i);
            if bare {
                out.push((toks[i].line, Kind::FmtPath));
            }
        }
    }
    out.sort();
    out
}

/// Whether the file `parts` is the bridge, exempt: crates/blaze-text/src/adapt.rs or a file
/// under crates/blaze-text/src/adapt/.
fn bridge(parts: &[String]) -> bool {
    let dir = BRIDGE[3].trim_end_matches(".rs");
    match parts {
        [a, b, c, file] => [a, b, c, file].iter().zip(BRIDGE).all(|(part, want)| *part == want),
        [a, b, c, d, _, ..] => [a, b, c].iter().zip(BRIDGE).all(|(part, want)| *part == want) && d == dir,
        _ => false,
    }
}

/// Each crate's sites outside test code and the bridge, in file and line order; a crate with
/// none is absent.
fn count(tests: &Tests, root: &Path) -> BTreeMap<String, Vec<Site>> {
    ratchet::walk_with(SCRIPT, root, CrateScope::AllDirs, tests, |file| bridge(file.parts), |file, emit| {
        for (line, kind) in sites(file.text) {
            emit(line, kind);
        }
    })
}

/// The list as `write` writes it: the header, then a row for each crate with a site, sorted.
fn render(counts: &BTreeMap<String, Vec<Site>>) -> String {
    let mut out = HEADER.to_owned();
    for (krate, sites) in counts.iter().filter(|(_, sites)| !sites.is_empty()) {
        let [display, debug_impl, debug_derive, macros, paths] = tally(sites);
        out.push_str(&format!("{krate}\t{display}\t{debug_impl}\t{debug_derive}\t{macros}\t{paths}\n"));
    }
    out
}

/// The list's rows.
fn parse_rows(text: &str) -> Result<BTreeMap<String, Row>, ListError> {
    let mut rows = BTreeMap::new();
    for (at, line) in text.split('\n').enumerate() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        let row = match fields.as_slice() {
            [krate, rest @ ..] if !krate.is_empty() && rest.len() == 5 => {
                let mut n: Row = [0; 5];
                let read = rest.iter().zip(&mut n).all(|(field, slot)| field.parse::<usize>().map(|it| *slot = it).is_ok());
                read.then_some((*krate, n))
            }
            _ => None,
        };
        let Some((krate, n)) = row else {
            return Err(ListError::NotARow { line: at + 1, text: line.to_owned() });
        };
        if rows.insert(krate.to_owned(), n).is_some() {
            return Err(ListError::TwoRows { line: at + 1, krate: krate.to_owned() });
        }
    }
    Ok(rows)
}

/// What `base` says: its rows (none when it has no list, before the ratchet began), and what
/// changed since it under crates/ (the lines added, the files renamed).
fn at_base(root: &Path, base: &str) -> Result<(Option<BTreeMap<String, Row>>, ratchet::Since), BaseError> {
    let root_arg = root.to_string_lossy();
    let dir = root_arg.as_ref();
    let commit = format!("{base}^{{commit}}");
    git(root, &["-C", dir, "rev-parse", "--verify", "--quiet", commit.as_str()])
        .map_err(|why| BaseError::Ratchet(ratchet::BaseError::NoCommit { base: base.to_owned(), why }))?;
    let failed = |what: &'static str| move |why: String| BaseError::Ratchet(ratchet::BaseError::Git { base: base.to_owned(), what, why });
    let listed = git(root, &["-C", dir, "ls-tree", "--name-only", base, "--", LIST]).map_err(failed("list its tree"))?;
    let rows = if listed.trim().is_empty() {
        None
    } else {
        let spec = format!("{base}:{LIST}");
        let text = git(root, &["-C", dir, "show", spec.as_str()]).map_err(failed("show the list"))?;
        Some(parse_rows(&text).map_err(|error| BaseError::List { base: base.to_owned(), error })?)
    };
    Ok((rows, ratchet::since(root, base).map_err(BaseError::Ratchet)?))
}

fn named(it: &Site) -> String {
    format!("{}:{}", it.path, it.line)
}

/// The rows of one column, every crate with a row kept (a 0 included).
fn column_rows(rows: &BTreeMap<String, Row>, kind: Kind) -> BTreeMap<String, usize> {
    rows.iter().map(|(krate, row)| (krate.clone(), row[kind.column()])).collect()
}

/// What is wrong, column by column, each column compared by `ratchet::problems` (the one home of
/// "only falls"): `counts` the tree's sites by crate, `rows` the list's, `base_rows` the base's
/// list (when it had one), `added` the lines added since the base (when one was given), `moves`
/// the files moved whole between crates since it (`ratchet::Moves`), each column's share passed
/// to its comparison.
fn problems(
    counts: &BTreeMap<String, Vec<Site>>,
    rows: &BTreeMap<String, Row>,
    base_rows: Option<&BTreeMap<String, Row>>,
    added: Option<&BTreeMap<String, BTreeSet<usize>>>,
    moves: &Moves<5>,
) -> Vec<String> {
    let mut out = Vec::new();
    for kind in KINDS {
        let list = format!("{LIST} (column `{}`)", kind.name());
        let policy = Policy { list: &list, noun: kind.what(), instead: kind.instead(), rule: RULE, at_zero: &[] };
        let sites: BTreeMap<String, Vec<Site>> = counts
            .iter()
            .map(|(krate, sites)| (krate.clone(), sites.iter().filter(|it| it.what == kind).cloned().collect::<Vec<Site>>()))
            .filter(|(_, sites)| !sites.is_empty())
            .collect();
        let base = base_rows.map(|it| column_rows(it, kind));
        let c = kind.column();
        let column_moves = Moves {
            files: moves
                .files
                .iter()
                .map(|it| MovedCount { moved: it.moved.clone(), then: [it.then[c]], now: [it.now[c]] })
                .filter(|it| it.then != [0] || it.now != [0])
                .collect(),
        };
        out.extend(ratchet::problems(&policy, &sites, &column_rows(rows, kind), base.as_ref(), added, &column_moves, named));
    }
    out
}

/// The tree's counts, by kind.
fn total(counts: &BTreeMap<String, Vec<Site>>) -> Row {
    let mut row = [0; 5];
    for sites in counts.values() {
        for (sum, n) in row.iter_mut().zip(tally(sites)) {
            *sum += n;
        }
    }
    row
}

/// `counts`' totals, for a line of output.
fn summary(counts: &BTreeMap<String, Vec<Site>>) -> String {
    let [display, debug_impl, debug_derive, macros, paths] = total(counts);
    format!(
        "{display} `impl Display`, {debug_impl} `impl Debug`, {debug_derive} `derive(Debug)`, {macros} format macros and \
         {paths} `core::fmt` paths, outside tests, in {} crates",
        counts.len()
    )
}

fn main_with(tests: &Tests, it: &Args) {
    // `Path(root).resolve()`.
    let root: PathBuf =
        std::fs::canonicalize(&it.root).unwrap_or_else(|_| std::env::current_dir().unwrap_or_default().join(&it.root));
    if !root.join("crates").is_dir() {
        fail(SCRIPT, &format!("{} has no crates/ directory", root.display()));
    }
    let counts = count(tests, &root);
    let text = render(&counts);
    if it.command == "write" {
        if let Err(e) = std::fs::write(root.join(LIST), &text) {
            fail(SCRIPT, &format!("{LIST} is not written: {e}"));
        }
        println!("{SCRIPT}: wrote {LIST}: {}", summary(&counts));
        return;
    }
    let Some(listed) = read_text(&root.join(LIST)) else {
        fail(SCRIPT, &format!("{LIST} could not be read: every crate is held to its row there (command `write` makes it)"))
    };
    let rows = parse_rows(&listed).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
    let (base_rows, since, moves) = match &it.base {
        Some(base) => {
            let (rows, since) = at_base(&root, base).unwrap_or_else(|e| fail(SCRIPT, &e.to_string()));
            let moves = match rows {
                Some(_) => ratchet::moves_since(&root, base, &since, &ratchet::by_file(&counts, |it| it.column()), |at| {
                    ratchet::by_file(&count(tests, at), |it| it.column())
                })
                .unwrap_or_else(|e| fail(SCRIPT, &e.to_string())),
                None => {
                    println!("{SCRIPT}: {base} has no {LIST}: the list begins with this change, so no row is compared with the base");
                    Moves::none()
                }
            };
            (rows, Some(since), moves)
        }
        None => (None, None, Moves::none()),
    };
    let mut wrong = problems(&counts, &rows, base_rows.as_ref(), since.as_ref().map(|it| &it.added), &moves);
    if wrong.is_empty() && listed != text {
        wrong.push(format!(
            "{LIST} is not as command `write` writes it (its header, then a sorted `<crate><TAB><display><TAB><debug_impl><TAB><debug_derive><TAB><macros><TAB><fmt_paths>` row per crate with a site): run it"
        ));
    }
    if !wrong.is_empty() {
        let lines: Vec<String> = wrong.iter().map(|w| format!("{SCRIPT}: {w}")).collect();
        eprintln!("{}", lines.join("\n"));
        std::process::exit(1);
    }
    println!("{SCRIPT}: {}, each crate at its row in {LIST}", summary(&counts));
}

fn expect(holds: bool, what: &str) {
    blaze_script::expect(SCRIPT, holds, what);
}

/// One file's sites, for a selftest's expectation.
fn sites_of(path: &str, lines: &[(usize, Kind)]) -> Vec<Site> {
    lines.iter().map(|(line, what)| Site { path: path.to_owned(), line: *line, what: *what }).collect()
}

/// The selftest's file of crate `a`. Line by line, what each site is:
/// - 1, `use core::fmt;`: a path;
/// - 2, `use std::{fmt::Write as _, io};`: `fmt` a group's member, one path (not again as bare);
/// - 4, `derive(Clone, Debug, PartialEq)`: one derive;
/// - 6, `impl fmt::Display for A`: a `display` and a bare `fmt::` path;
/// - 7, `fn fmt(` is no path; `fmt::Formatter`, `fmt::Result`: two paths; `write!`: a macro;
/// - 9, `impl<T: core::fmt::Debug> core::fmt::Debug for B<T>`: a `debug_impl` (the generics'
///   bound is skipped) and two rooted paths;
/// - 10, `impl Show for A`, `format!` in a string, `println!` in a comment: nothing;
/// - 11, `panic!("bare")`: not counted; `panic!("x = {x}")`, `panic!("{}", x)`: two macros;
/// - 12, `-> impl Display {`: no `for`, nothing;
/// - 13, `impl Debug` in a block comment: nothing; `cfg_attr(.., derive(Debug))`: one derive;
/// - 14, `format_in!` is not a format macro; `std::format!`: one macro, and no path;
/// - 15-16, `mod fmt { .. }` and `own::fmt::X`: not bare, nothing;
/// - 19, in `#[cfg(test)] mod tests`: test code;
/// - 22, after `#[test]`: test code.
const FIXTURE: &str = r#"use core::fmt;
use std::{fmt::Write as _, io};
use crate::text::Show;
#[derive(Clone, Debug, PartialEq)]
struct A;
impl fmt::Display for A {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "a") }
}
impl<T: core::fmt::Debug> core::fmt::Debug for B<T> { }
impl Show for A { fn show(&self) { let _ = "format!(\"x\")"; } } // println!("{}", 1)
fn p(x: u8) { panic!("bare"); panic!("x = {x}"); panic!("{}", x); }
fn q() -> impl Display { 1 }
/* impl Debug for C {} */ #[cfg_attr(feature = "x", derive(Debug))] struct C;
fn r() { let s = format_in!(a, "x"); let t = std::format!("{s}"); }
mod own { pub mod fmt { pub struct X; } }
fn s(_: own::fmt::X) {}
#[cfg(test)]
mod tests {
    #[derive(Debug)] struct T;
}
#[test]
fn t() { println!("{}", 1); }
"#;

/// [`FIXTURE`]'s sites outside its test code, in [`sites`]' order.
const FIXTURE_SITES: [(usize, Kind); 15] = [
    (1, Kind::FmtPath),
    (2, Kind::FmtPath),
    (4, Kind::DebugDerive),
    (6, Kind::Display),
    (6, Kind::FmtPath),
    (7, Kind::Macro),
    (7, Kind::FmtPath),
    (7, Kind::FmtPath),
    (9, Kind::DebugImpl),
    (9, Kind::FmtPath),
    (9, Kind::FmtPath),
    (11, Kind::Macro),
    (11, Kind::Macro),
    (13, Kind::DebugDerive),
    (14, Kind::Macro),
];

fn selftest(tests: &Tests) {
    let live = |text: &str| -> Vec<(usize, Kind)> {
        let found = tests.of(text);
        if found.whole {
            return Vec::new();
        }
        sites(text).into_iter().filter(|(line, _)| !found.test.get(line - 1).copied().unwrap_or(false)).collect()
    };

    // One file: every case of [`FIXTURE`], test code in, then out.
    let all = sites(FIXTURE);
    let mut want: Vec<(usize, Kind)> = FIXTURE_SITES.to_vec();
    want.extend([(19, Kind::DebugDerive), (22, Kind::Macro)]);
    want.sort();
    expect(all == want, &format!("the fixture's sites, test code in: found {all:?}, wanted {want:?}"));
    let found = live(FIXTURE);
    expect(found == FIXTURE_SITES, &format!("the fixture's sites outside test code: {found:?}"));
    // Planted: the test module's attribute, then the test's, removed (the line kept): each is a site.
    let planted = live(&FIXTURE.replace("#[cfg(test)]\n", "\n"));
    expect(planted.contains(&(19, Kind::DebugDerive)), &format!("`T` outside test code is a site: {planted:?}"));
    let planted = live(&FIXTURE.replace("#[test]\n", "\n"));
    expect(planted.contains(&(22, Kind::Macro)), &format!("`t` without `#[test]` is a site: {planted:?}"));
    // Planted: a bare `fmt::` counts only in a file that brings `core::fmt` in.
    let own = "mod fmt { pub struct X; }\nfn f(_: fmt::X) {}\n";
    expect(sites(own).is_empty(), &format!("a crate's own `fmt` is no site: {:?}", sites(own)));
    let both = format!("use core::fmt::Write;\n{own}");
    let said = sites(&both);
    expect(said == [(1, Kind::FmtPath), (3, Kind::FmtPath)], &format!("with `core::fmt` named, a bare `fmt::` is: {said:?}"));
    // Planted: a bare literal's `{` makes a `panic!` a site; a `{{` does not.
    expect(sites("fn f() { panic!(\"{{}}\"); }\n").is_empty(), "`panic!(\"{{}}\")` has no argument");
    expect(sites("fn f() { panic!(\"{x:?}\"); }\n") == [(1, Kind::Macro)], "`panic!(\"{x:?}\")` has one");
    // Planted: another crate's `Display` and a `for<'a>` bound are not core's impl or its `for`.
    let other = "impl other::Display for A {}\nimpl<F> Debug for W<F> where for<'a> F: Fn(&'a u8) {}\n";
    expect(sites(other) == [(2, Kind::DebugImpl)], &format!("only core's trait, before `where`: {:?}", sites(other)));

    // A tree: a crate, a test file, and blaze-text with its bridge, exempt by path.
    let tmp = TempDir::new("fmts-selftest-").unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    let put = |path: &str, text: &str| {
        let full = tmp.path().join(path);
        let made = full.parent().map_or(Ok(()), std::fs::create_dir_all).and_then(|()| std::fs::write(&full, text));
        made.unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &format!("{path} is not written: {e}")));
    };
    let one = "pub fn f(x: u8) -> String { format!(\"{x}\") }\n";
    put("crates/a/Cargo.toml", "[package]\nname = \"a\"\n");
    put("crates/a/src/lib.rs", FIXTURE);
    put("crates/a/tests/it.rs", one);
    put("crates/blaze-text/Cargo.toml", "[package]\nname = \"blaze-text\"\n");
    put("crates/blaze-text/src/lib.rs", one);
    put("crates/blaze-text/src/adapt.rs", one);
    put("crates/blaze-text/src/adapt/more.rs", one);
    put("crates/blaze-text/src/adapter.rs", one);
    let counts = count(tests, tmp.path());
    let mut text = sites_of("crates/blaze-text/src/adapter.rs", &[(1, Kind::Macro)]);
    text.extend(sites_of("crates/blaze-text/src/lib.rs", &[(1, Kind::Macro)]));
    let want = BTreeMap::from([("a".to_owned(), sites_of("crates/a/src/lib.rs", &FIXTURE_SITES)), ("blaze-text".to_owned(), text)]);
    expect(counts == want, &format!("the tree's sites (the bridge exempt, `adapter.rs` not): {counts:?}"));

    // The ratchet. As recorded, nothing is wrong, and the list reads back as it was written.
    let rows = parse_rows(&render(&counts)).unwrap_or_else(|e| fail(&format!("{SCRIPT} selftest"), &e.to_string()));
    expect(rows == BTreeMap::from([("a".to_owned(), [1, 1, 2, 4, 7]), ("blaze-text".to_owned(), [0, 0, 0, 2, 0])]), &format!("the rows: {rows:?}"));
    let none = Moves::none();
    expect(problems(&counts, &rows, Some(&rows), None, &none).is_empty(), "the tree as recorded is right");
    // Planted: one macro added. Named by its crate, its column, its place (given the base's
    // diff), what to write instead and the rule.
    let mut fewer = rows.clone();
    fewer.insert("a".to_owned(), [1, 1, 2, 3, 7]);
    let added = BTreeMap::from([("crates/a/src/lib.rs".to_owned(), BTreeSet::from([14]))]);
    let said = problems(&counts, &fewer, None, Some(&added), &none);
    expect(
        said.len() == 1
            && said[0].contains("`a` has 4 `core::fmt` macros")
            && said[0].contains("(column `macros`)")
            && said[0].contains("new: crates/a/src/lib.rs:14)")
            && said[0].contains("text_in")
            && said[0].contains("bump-allocate"),
        &format!("one macro added is caught and named: {said:?}"),
    );
    // Planted: one impl removed. Its column must come down.
    let mut more = rows.clone();
    more.insert("a".to_owned(), [2, 1, 2, 4, 7]);
    let said = problems(&counts, &more, None, None, &none);
    expect(said.len() == 1 && said[0].contains("(column `display`)") && said[0].contains("lower it to 1"), &format!("one impl removed: {said:?}"));
    // Planted: a crate with no row is held to 0 in every column; a row raised above the base's
    // is caught even where the tree matches it.
    let said = problems(&counts, &BTreeMap::from([("a".to_owned(), [1, 1, 2, 4, 7])]), None, None, &none);
    expect(said.len() == 1 && said[0].contains("`blaze-text` has 2") && said[0].contains("held"), &format!("a new crate starts at 0: {said:?}"));
    let said = problems(&counts, &rows, Some(&fewer), None, &none);
    expect(said.len() == 1 && said[0].contains("the row `a` is 4 and was 3 at the base"), &format!("a row raised: {said:?}"));
    expect(
        parse_rows("a\t1\t2\t3\t4\n").is_err_and(|e| e == ListError::NotARow { line: 1, text: "a\t1\t2\t3\t4".to_owned() })
            && parse_rows("a\t0\t0\t0\t0\t1\na\t0\t0\t0\t0\t2\n").is_err_and(|e| matches!(e, ListError::TwoRows { line: 2, .. }))
            && parse_rows("a\t0\t0\t0\t0\tx\n").is_err()
            && parse_rows("\t0\t0\t0\t0\t1\n").is_err(),
        "a bad row is refused, naming its line",
    );
    // The header names its own command, so the list says how it is made.
    expect(HEADER.contains("scripts fmts") && HEADER.ends_with("\tfmt_paths\n"), "the header names `write` and the columns");
    println!("{SCRIPT} selftest: ok");
}

pub(crate) fn run_cli(args: &[String]) {
    let tests = Tests::new(SCRIPT);
    match args {
        [one] if one == "selftest" => selftest(&tests),
        [one] => main_with(&tests, &input::parse::<Args>(one, SCRIPT)),
        _ => {
            eprintln!("usage: {SCRIPT} '<json>' | selftest\n\n{DOC}");
            std::process::exit(1);
        }
    }
}

#[allow(dead_code, reason = "entry point when built standalone; unused when included in blaze-scripts")]
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    run_cli(&args);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The script's own cases run under `blaze test` too: one that fails ends the test process
    /// with status 1, which fails the run.
    #[test]
    fn the_selftest_holds() {
        selftest(&Tests::new(SCRIPT));
    }
}
