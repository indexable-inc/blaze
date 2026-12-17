//! What a per-crate ratchet of scripts/ shares: reading Rust as text (comments, strings and
//! characters skipped), which code is a test's, the walk of crates/, the list of rows and the
//! comparison with a base (AGENTS.md one-concept-one-home). `recursion`, `stops`, `casts`,
//! `clones`, `allocs` and `untyped` are built on it; `ambient` still holds its own walk.
//!
//! Against a base, every ratchet holds its rows by one rule, [`Moves`]'s: a crate's row only
//! falls, except by a file moved in whole from another crate (a rename git finds, read from the
//! tree, never declared), counted as it stood at the base and debited from the crate it left;
//! a moved file may not grow in the same change. So a crate can be split without a raise, and
//! the tree's sum never rises.
//!
//! What test code is, in every ratchet that uses this:
//!   - a file under a directory named `tests` or `benches`, or named `tests.rs` or `test.rs`;
//!   - a file that says `#![cfg(test)]`;
//!   - the item after `#[cfg(test)]` or `#[cfg(all(test, ...))]`, or after `#[test]` or another
//!     attribute whose path ends in the word `test` (`#[tokio::test]`, not `#[test_case]`), from
//!     the attribute's line to the line of the `}` or `;` that ends the item; an attribute whose
//!     item does not end before its block does (a match arm, a field) covers its own line only;
//!   - the file of a module declared out of line in test code (`#[cfg(test)] mod t;`, or any
//!     `mod m;` in a test file): `m.rs` or `m/mod.rs` beside a crate root (`lib.rs`, `main.rs`,
//!     `mod.rs`, `build.rs`, a file of a `bin` directory), else in the directory named for the
//!     declaring file. A `#[path]` is not followed.
//! A crate is the nearest directory above a file, under crates/, that holds a Cargo.toml, named
//! by its path under crates/; a directory named `target` is not read.

mod archive;
mod diff;
mod workspace;

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    path::Path,
};

use crate::{fail, git, regex::Regex};

use self::archive::untar;
pub use self::archive::{BaseTree, base_tree};
pub use self::diff::{Since, added_lines, since, since_of};
pub use self::workspace::{
    APPS_MANIFEST, CrateScope, File, Members, Workspaces, crate_dir_of, crate_of, glob_matches,
    module_files, package_name_of_manifest, package_of, rust_files, test_path, walk, walk_with,
};

/// The patterns that find test code, compiled once.
pub struct Tests {
    cfg_test: Regex,
    /// `#[test]`, or an attribute whose path ends in the word `test` (`#[tokio::test]`), when
    /// enabled (`None` for [`Tests::cfg_test_only`]).
    test_fn: Option<Regex>,
    inner_cfg_test: Regex,
    /// `mod <name>;`, attributes before it on the line allowed.
    module: Regex,
}

/// What one file says of test code.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct FileTests {
    /// Whether each line (from 0) is test code.
    pub test: Vec<bool>,
    /// Each `mod <name>;` it declares, and whether test code declares it.
    pub mods: Vec<(String, bool)>,
    /// `#![cfg(test)]`: the whole file is test code.
    pub whole: bool,
}

impl Tests {
    pub fn new(script: &str) -> Tests {
        Tests::make(script, true)
    }

    /// As [`Tests::new`], without matching `#[test]` / `#[*::test]` attributes (only
    /// `#[cfg(test)]`, `#[cfg(all(test, ...))]` and `#![cfg(test)]`).
    pub fn cfg_test_only(script: &str) -> Tests {
        Tests::make(script, false)
    }

    fn make(script: &str, test_fns: bool) -> Tests {
        let re = |pattern: &str| Regex::new(pattern).unwrap_or_else(|e| fail(script, &e.to_string()));
        Tests {
            cfg_test: re(r"\A\s*#\[cfg\((?:test|all\(test\b[^\]]*)\)\]"),
            // To the attribute's `]`, so that the item read after it starts after the attribute.
            test_fn: test_fns.then(|| re(r"\A\s*#\[(?:\w+::)*test\b[^\]]*\]")),
            inner_cfg_test: re(r"\A\s*#!\[cfg\((?:test|all\(test\b[^\]]*)\)\]"),
            module: re(r"\A\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?mod\s+(?:r#)?(\w+)\s*;"),
        }
    }

    /// The test code of one file's text.
    pub fn of(&self, text: &str) -> FileTests {
        let lines: Vec<&str> = text.split('\n').collect();
        let mut out = FileTests { test: vec![false; lines.len()], ..FileTests::default() };
        // The byte where line `at` starts.
        let mut start = 0;
        let mut cursor = 0;
        let bytes = text.as_bytes();
        for (at, line) in lines.iter().enumerate() {
            let trimmed = line.trim_start();
            // A marker inside a multiline literal or comment is data, not an attribute.
            while cursor < start {
                cursor = match bytes[cursor] {
                    b'/' if bytes.get(cursor + 1) == Some(&b'/') => text[cursor..].find('\n').map_or(bytes.len(), |n| cursor + n),
                    b'/' if bytes.get(cursor + 1) == Some(&b'*') => comment_end(bytes, cursor),
                    b'"' => string_end(bytes, cursor + 1),
                    b'\'' => quote_end(text, cursor),
                    b'_' | b'a'..=b'z' | b'A'..=b'Z' => word_end(text, cursor),
                    _ => cursor + 1,
                };
            }
            if cursor > start {
                start += line.len() + 1;
                continue;
            }
            if trimmed.starts_with("#![cfg(") && trimmed.contains("test") && self.inner_cfg_test.is_match(line) {
                out.whole = true;
            }
            if !out.test[at] && trimmed.starts_with("#[") && trimmed.contains("test") {
                let found = if trimmed.starts_with("#[cfg(") { self.cfg_test.find(line) } else { None }
                    .or_else(|| self.test_fn.as_ref().and_then(|re| re.find(line)));
                if let Some(found) = found {
                    // The item runs from after the attribute to its `}` or `;`, on the line of that byte.
                    let last = match item_end(text, start + found.end()) {
                        Some(end) => at + text[start..end - 1].matches('\n').count(),
                        None => at,
                    };
                    for it in &mut out.test[at..=last] {
                        *it = true;
                    }
                }
            }
            if (trimmed.starts_with("mod") || trimmed.starts_with("pub") || trimmed.starts_with("#["))
                && trimmed.contains("mod")
                && trimmed.contains(';')
            {
                if let Some(found) = self.module.captures(line) {
                    out.mods.push((found[1].to_owned(), out.test[at]));
                }
            }
            start += line.len() + 1;
        }
        if out.whole {
            for it in &mut out.mods {
                it.1 = true;
            }
        }
        out
    }
}

/// One counted site: its file from the root, its line from 1, and what the ratchet says of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hit<T> {
    pub path: String,
    pub line: usize,
    pub what: T,
}

/// Each crate's counted sites outside test code, in file and line order.
pub type Counts<T> = BTreeMap<String, Vec<Hit<T>>>;

pub fn is_ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// The byte after the `}` or `;` that ends the item starting at byte `from` of `text`: the
/// first `;` outside brackets, or the `}` that closes its first brace; `None` when a closing
/// bracket comes first (the item is part of a larger one) or the text ends. Comments, strings
/// (raw and byte strings too) and character literals are skipped.
pub fn item_end(text: &str, from: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth: usize = 0;
    let mut at = from;
    // Bounded: every turn moves `at` forward, to the end of the text at most.
    while at < bytes.len() {
        let byte = bytes[at];
        let next = bytes.get(at + 1).copied();
        at = match byte {
            b'/' if next == Some(b'/') => text[at..].find('\n').map_or(bytes.len(), |n| at + n),
            b'/' if next == Some(b'*') => comment_end(bytes, at),
            b'"' => string_end(bytes, at + 1),
            b'\'' => quote_end(text, at),
            b'{' | b'(' | b'[' => {
                depth += 1;
                at + 1
            }
            b'}' | b')' | b']' => {
                depth = depth.checked_sub(1)?;
                if byte == b'}' && depth == 0 {
                    return Some(at + 1);
                }
                at + 1
            }
            b';' if depth == 0 => return Some(at + 1),
            b'_' | b'a'..=b'z' | b'A'..=b'Z' => word_end(text, at),
            _ => at + 1,
        };
    }
    None
}

/// The byte of the bracket that closes the one at `open` (`(`, `[` or `{`), brackets of every
/// kind nested, comments, strings and characters skipped; `None` when the text ends first.
pub fn close_of(text: &str, open: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth: usize = 0;
    let mut at = open;
    // Bounded: every turn moves `at` forward, to the end of the text at most.
    while at < bytes.len() {
        let byte = bytes[at];
        let next = bytes.get(at + 1).copied();
        at = match byte {
            b'/' if next == Some(b'/') => text[at..].find('\n').map_or(bytes.len(), |n| at + n),
            b'/' if next == Some(b'*') => comment_end(bytes, at),
            b'"' => string_end(bytes, at + 1),
            b'\'' => quote_end(text, at),
            b'{' | b'(' | b'[' => {
                depth += 1;
                at + 1
            }
            b'}' | b')' | b']' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(at);
                }
                at + 1
            }
            b'_' | b'a'..=b'z' | b'A'..=b'Z' => word_end(text, at),
            _ => at + 1,
        };
    }
    None
}

/// The byte after the block comment that opens at `from`, comments nested in it included.
pub fn comment_end(bytes: &[u8], from: usize) -> usize {
    let mut depth: usize = 0;
    let mut at = from;
    while at < bytes.len().saturating_sub(1) {
        match (bytes[at], bytes[at + 1]) {
            (b'/', b'*') => {
                depth += 1;
                at += 2;
            }
            (b'*', b'/') => {
                depth = depth.saturating_sub(1);
                at += 2;
                if depth == 0 {
                    return at;
                }
            }
            _ => at += 1,
        }
    }
    bytes.len()
}

/// The byte after the `"` that closes a string whose text starts at `from`.
pub fn string_end(bytes: &[u8], from: usize) -> usize {
    let mut at = from;
    while at < bytes.len() {
        match bytes[at] {
            b'\\' => at += 2,
            b'"' => return at + 1,
            _ => at += 1,
        }
    }
    bytes.len()
}

/// The byte after the character literal at the `'` at `at`, or after the `'` alone when it opens
/// a lifetime or a label.
pub fn quote_end(text: &str, at: usize) -> usize {
    if text.as_bytes().get(at) != Some(&b'\'') {
        return text.len();
    }
    let rest = &text[at + 1..];
    if rest.starts_with('\\') {
        // An escape (`'\n'`, `'\''`, `'\u{7f}'`): closed by the next quote after the escaped one.
        return rest.get(2..).and_then(|it| it.find('\'')).map_or(text.len(), |n| at + 3 + n + 1);
    }
    match rest.chars().next() {
        Some(c) if rest[c.len_utf8()..].starts_with('\'') => at + 1 + c.len_utf8() + 1,
        Some(_) | None => at + 1,
    }
}

/// The length of the identifier (or number) `bytes` starts with: ASCII letters, digits and `_`.
pub fn ident_len(bytes: &[u8]) -> usize {
    bytes.iter().take_while(|b| is_ident(**b)).count()
}

/// The byte after the word at `at`, after the literal it prefixes (`r#"..."#`, `b"..."`,
/// `br"..."`, `c"..."`, `b'x'`), or after the raw identifier it starts (`r#fn`, read whole so
/// that its word is no keyword).
pub fn word_end(text: &str, at: usize) -> usize {
    let bytes = text.as_bytes();
    if !text.is_char_boundary(at) {
        return text.len();
    }
    let end = at + ident_len(&bytes[at..]);
    let Some(&next) = bytes.get(end) else { return end };
    match (&text[at..end], next) {
        ("r" | "br" | "cr", b'#' | b'"') => raw_end(bytes, end),
        ("b" | "c", b'"') => string_end(bytes, end + 1),
        ("b", b'\'') => quote_end(text, end),
        _ => end,
    }
}

/// The byte after the raw string whose `#`s or `"` start at `from`; for a raw identifier
/// (`r#as`), the byte after its identifier.
pub fn raw_end(bytes: &[u8], from: usize) -> usize {
    let Some(rest) = bytes.get(from..) else { return bytes.len() };
    let hashes = rest.iter().take_while(|b| **b == b'#').count();
    let open = from + hashes;
    if bytes.get(open) != Some(&b'"') {
        return open + ident_len(&bytes[open..]);
    }
    let mut at = open + 1;
    while at < bytes.len() {
        if bytes[at] == b'"' && bytes[at + 1..].iter().take_while(|b| **b == b'#').take(hashes).count() == hashes {
            return at + 1 + hashes;
        }
        at += 1;
    }
    bytes.len()
}

/// A list read wrong: which list, where, and what is wrong there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ListError {
    /// A line (from 1) that is not a row, a comment or blank.
    NotARow { list: String, line: usize, text: String },
    /// A crate's second row, at its line (from 1).
    TwoRows { list: String, line: usize, krate: String },
}

impl fmt::Display for ListError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ListError::NotARow { list, line, text } => write!(f, "{list}:{line}: {text:?} is not `<crate><TAB><count>`"),
            ListError::TwoRows { list, line, krate } => write!(f, "{list}:{line}: `{krate}` has two rows"),
        }
    }
}

/// The base could not be read: which base, and what of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BaseError {
    /// `base` names no commit of the checkout; `why` is git's message.
    NoCommit { base: String, why: String },
    /// A git command about `base` failed: `what` it was to do, and git's message.
    Git { base: String, what: &'static str, why: String },
    /// The base's list does not read.
    List { base: String, error: ListError },
    /// A hunk header of git's diff that is not one.
    Hunk { text: String },
    /// A path git's diff quoted (a byte it does not print bare), which is not read.
    Quoted { text: String },
    /// A `rename to` line of git's diff with no `rename from` before it.
    Rename { text: String },
    /// A potential rename source could not be checked in the working tree.
    Source { path: String, why: String },
    /// The base's tree, archived, could not be written out: why.
    Archive { base: String, why: String },
}

impl fmt::Display for BaseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BaseError::NoCommit { base, why } => write!(f, "the base {base} is no commit here (fetch it): {why}"),
            BaseError::Git { base, what, why } => write!(f, "git could not {what} at the base {base}: {why}"),
            BaseError::List { base, error } => write!(f, "at the base {base}: {error}"),
            BaseError::Hunk { text } => write!(f, "git diff's hunk {text:?} is not `@@ -<line>[,<n>] +<line>[,<n>] @@`"),
            BaseError::Quoted { text } => {
                write!(f, "git diff quoted the path {text}: a path under crates/ with a byte git does not print bare is not read; rename it")
            }
            BaseError::Rename { text } => write!(f, "git diff's {text:?} has no `rename from` line before it"),
            BaseError::Source { path, why } => write!(f, "cannot check rename source {path}: {why}"),
            BaseError::Archive { base, why } => write!(f, "the tree of the base {base}, archived, is not written out: {why}"),
        }
    }
}

impl std::error::Error for ListError {}
impl std::error::Error for BaseError {}

/// The list as `write` writes it: `header`, then `<crate><TAB><count>` for each crate with a
/// site, sorted, less the crates of `at_zero` (held at 0, so never given a row).
pub fn render<T>(header: &str, counts: &BTreeMap<String, Vec<Hit<T>>>, at_zero: &[&str]) -> String {
    let mut out = header.to_owned();
    for (krate, sites) in counts.iter().filter(|(krate, sites)| !sites.is_empty() && !at_zero.contains(&krate.as_str())) {
        out.push_str(&format!("{krate}\t{}\n", sites.len()));
    }
    out
}

/// The rows of the list `list` (its path, for an error), from its text.
pub fn parse_rows(list: &str, text: &str) -> Result<BTreeMap<String, usize>, ListError> {
    let mut rows = BTreeMap::new();
    for (at, line) in text.split('\n').enumerate() {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let row = match line.split('\t').collect::<Vec<&str>>().as_slice() {
            [krate, n] if !krate.is_empty() => n.parse::<usize>().ok().map(|n| (*krate, n)),
            _ => None,
        };
        let Some((krate, n)) = row else {
            return Err(ListError::NotARow { list: list.to_owned(), line: at + 1, text: line.to_owned() });
        };
        if rows.insert(krate.to_owned(), n).is_some() {
            return Err(ListError::TwoRows { list: list.to_owned(), line: at + 1, krate: krate.to_owned() });
        }
    }
    Ok(rows)
}

// Pass only a resolved commit to Git subcommands, never an option or revision range.
fn commit_id(root: &Path, base: &str) -> Result<String, BaseError> {
    let spec = format!("{base}^{{commit}}");
    let id = git(root, &["rev-parse", "--verify", "--end-of-options", &spec])
        .map_err(|why| BaseError::NoCommit { base: base.to_owned(), why })?;
    Ok(id.trim().to_owned())
}

/// A file moved whole from one crate to another since a base: git finds it renamed, and the
/// crate of its path at the base (in the base's tree) is not the crate of its path now.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Moved {
    pub from: String,
    pub from_crate: String,
    pub to: String,
    pub to_crate: String,
}

/// A ratchet's count of each file outside test code, by column, by its path from the root.
pub type FileCounts<const N: usize> = BTreeMap<String, [usize; N]>;

/// [`FileCounts`] of a ratchet's sites, `column` giving each site's column.
pub fn by_file<T, const N: usize>(counts: &Counts<T>, column: impl Fn(&T) -> usize) -> FileCounts<N> {
    let mut out: FileCounts<N> = BTreeMap::new();
    for it in counts.values().flatten() {
        out.entry(it.path.clone()).or_insert([0; N])[column(&it.what)] += 1;
    }
    out
}

/// A moved file's counts: as it stood at the base, and now.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MovedCount<const N: usize> {
    pub moved: Moved,
    pub then: [usize; N],
    pub now: [usize; N],
}

/// The files moved whole between crates since a base, each with its counts then and now.
///
/// The one rule of every per-crate ratchet over its base, stated here once: against the base, a
/// crate's row may rise only by what files moved in whole from other crates held at the base,
/// and must fall by what files moved out of it held there ([`Moves::allowed`]); a moved file may
/// not hold more than it held at the base ([`Moves::grown`]). A move is what git finds a rename
/// (not declared by hand), so the tree's sum never rises, and a file that is only alike (no
/// rename by git's rule) is credited nothing: its sites are new. A crate a ratchet holds at 0
/// whatever its row (a policy's `at_zero`) is held there by its own check,
/// which no move reaches.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Moves<const N: usize> {
    pub files: Vec<MovedCount<N>>,
}

#[derive(Clone, Copy, Default)]
struct Transfer {
    incoming: usize,
    outgoing: usize,
}

impl Transfer {
    fn allowed(self, then: usize) -> Option<usize> {
        then.checked_add(self.incoming)?.checked_sub(self.outgoing)
    }
}

impl<const N: usize> Moves<N> {
    // Bulk comparisons visit each file once, including when every move crosses a different crate.
    fn transfers(&self) -> BTreeMap<&str, [Transfer; N]> {
        let mut totals = BTreeMap::new();
        for it in &self.files {
            let incoming = totals.entry(it.moved.to_crate.as_str()).or_insert([Transfer::default(); N]);
            for (slot, count) in incoming.iter_mut().zip(it.then) {
                slot.incoming = slot.incoming.checked_add(count).expect("incoming site count overflow");
            }
            let outgoing = totals.entry(it.moved.from_crate.as_str()).or_insert([Transfer::default(); N]);
            for (slot, count) in outgoing.iter_mut().zip(it.then) {
                slot.outgoing = slot.outgoing.checked_add(count).expect("outgoing site count overflow");
            }
        }
        totals
    }

    /// No file moved (no base given, or none crossed a crate).
    pub fn none() -> Moves<N> {
        Moves { files: Vec::new() }
    }

    /// The moves of `moved`, each with its count at the base (`then`, the ratchet's count of the
    /// base's tree) and now (`now`, of the tree's); a moved file with no site then or now is
    /// left out.
    pub fn of(moved: Vec<Moved>, then: &FileCounts<N>, now: &FileCounts<N>) -> Moves<N> {
        let files = moved
            .into_iter()
            .map(|moved| {
                let at_base = then.get(&moved.from).copied().unwrap_or([0; N]);
                let at_head = now.get(&moved.to).copied().unwrap_or([0; N]);
                MovedCount { moved, then: at_base, now: at_head }
            })
            .filter(|it| it.then != [0; N] || it.now != [0; N])
            .collect();
        Moves { files }
    }

    /// What the files moved into `krate` held in `column` at the base.
    pub fn into(&self, krate: &str, column: usize) -> usize {
        self.files.iter().filter(|it| it.moved.to_crate == krate).map(|it| it.then[column])
            .try_fold(0usize, usize::checked_add).expect("moved site count overflow")
    }

    /// What the files moved out of `krate` held in `column` at the base.
    pub fn out_of(&self, krate: &str, column: usize) -> usize {
        self.files.iter().filter(|it| it.moved.from_crate == krate).map(|it| it.then[column])
            .try_fold(0usize, usize::checked_add).expect("moved site count overflow")
    }

    /// Every crate a move left or reached.
    pub fn crates(&self) -> BTreeSet<String> {
        self.files.iter().flat_map(|it| [it.moved.from_crate.clone(), it.moved.to_crate.clone()]).collect()
    }

    /// The most the row of `krate` may be in `column` when its base's row was `then`: `then`,
    /// plus what moved in, less what moved out; `None` when more moved out than `then` and the
    /// moves in hold (the moved sites were not counted in it at the base: test code then, or a
    /// crate not counted), which no row satisfies.
    pub fn allowed(&self, krate: &str, column: usize, then: usize) -> Option<usize> {
        Transfer { incoming: self.into(krate, column), outgoing: self.out_of(krate, column) }.allowed(then)
    }

    /// The refusal of the row of `krate` (`now` in `column`, named `name` for a list of more
    /// than one column) over what its base's row `then` and the moves allow, or none: a line of
    /// `list`, the rule `rule` named.
    pub fn rise(&self, list: &str, krate: &str, column: usize, name: Option<&str>, now: usize, then: usize, rule: &str) -> Option<String> {
        let transfer = Transfer { incoming: self.into(krate, column), outgoing: self.out_of(krate, column) };
        Self::rise_with(transfer, list, krate, name, now, then, rule)
    }

    fn rise_with(transfer: Transfer, list: &str, krate: &str, name: Option<&str>, now: usize, then: usize, rule: &str) -> Option<String> {
        let allowed = transfer.allowed(then);
        if allowed.is_some_and(|most| now <= most) {
            return None;
        }
        let row = match name {
            Some(name) => format!("the row `{krate}`'s `{name}`"),
            None => format!("the row `{krate}`"),
        };
        let Transfer { incoming: into, outgoing: out } = transfer;
        let moved = match allowed {
            Some(_) if into == 0 && out == 0 => String::new(),
            Some(most) => format!(
                ", {into} moved in and {out} moved out with whole files between crates (as each stood at the base), so it may be {most}"
            ),
            None if then.checked_add(into).is_none() => format!(", and adding {into} incoming sites overflows the base count"),
            None => format!(
                ", and files moved out of it held {out} at the base, more than its {then} and the {into} moved in: their sites were \
                 not counted in it there (test code then, or a crate not counted)"
            ),
        };
        Some(format!(
            "{list}: {row} is {now} and was {then} at the base{moved}: the list only shrinks, except by a file moved in whole from \
             another crate, counted as it stood at the base ({rule})"
        ))
    }

    /// The refusal of each moved file that holds more now than it held at the base, column by
    /// column (`names` the list's columns, one name for a list of one): a line of `list`.
    pub fn grown(&self, list: &str, names: &[&str], rule: &str) -> Vec<String> {
        let mut out = Vec::new();
        for it in &self.files {
            let Moved { from, from_crate, to, to_crate } = &it.moved;
            for column in 0..N {
                let (now, then) = (it.now[column], it.then[column]);
                if now > then {
                    let name = names.get(column).map_or(String::new(), |name| format!(" `{name}`"));
                    out.push(format!(
                        "{list}: {to}, moved whole from `{from_crate}` ({from}) into `{to_crate}`, has {now}{name} where it had {then} at \
                         the base, {} over: a moved file is credited as it stood at the base, so it may not grow in the same change; \
                         move it unchanged, or count the new sites down first ({rule})",
                        now - then
                    ));
                }
            }
        }
        out
    }

    /// For a `write` that never raises a row: each crate files moved into held at the greater
    /// of its row in `rows` and what the base's row in `base_rows` and the moves allow it, so
    /// the write keeps the lower of that and its count.
    pub fn raise_rows(&self, rows: &mut BTreeMap<String, [usize; N]>, base_rows: &BTreeMap<String, [usize; N]>) {
        let transfers = self.transfers();
        let into: BTreeSet<&str> = self.files.iter().map(|it| it.moved.to_crate.as_str()).collect();
        for krate in into {
            let then = base_rows.get(krate).copied().unwrap_or([0; N]);
            let row = rows.entry(krate.to_owned()).or_insert([0; N]);
            for (column, slot) in row.iter_mut().enumerate() {
                if let Some(most) = transfers[krate][column].allowed(then[column]) {
                    *slot = (*slot).max(most);
                }
            }
        }
        rows.retain(|_, row| *row != [0; N]);
    }
}

/// The files moved whole between crates since `base` ([`Moved`]), with what each held then and
/// holds now: `since` the tree's diff, `now` the ratchet's count of the tree by file, and
/// `count_base` the ratchet's own count run on a checkout (given the base's, extracted only
/// when a rename leaves its crate's directory). A rename inside one crate's directory is no move.
pub fn moves_since<const N: usize>(
    root: &Path,
    base: &str,
    since: &Since,
    now: &FileCounts<N>,
    count_base: impl FnOnce(&Path) -> FileCounts<N>,
) -> Result<Moves<N>, BaseError> {
    let split = |path: &str| -> Vec<String> { path.split('/').map(str::to_owned).collect() };
    let mut manifests: BTreeMap<Vec<String>, bool> = BTreeMap::new();
    let mut leaving: Vec<(String, String, String)> = Vec::new();
    for (from, to) in &since.renamed {
        // Breaking rewrites also lets git pick a rewritten source. Only transfer
        // a file's counts when its old path actually disappeared.
        if root.join(from).try_exists().map_err(|e| BaseError::Source { path: from.to_owned(), why: e.to_string() })? {
            continue;
        }
        let to_parts = split(to);
        let to_crate = crate_of(root, &to_parts, &mut manifests);
        let to_dir = crate_dir_of(root, &to_parts, &mut manifests);
        let inside = match to_dir {
            Some(ref dir) => from.strip_prefix(dir.as_str()).is_some_and(|rest| rest.starts_with('/')),
            None => from.strip_prefix("crates/").and_then(|rest| rest.strip_prefix(to_crate.as_str())).is_some_and(|rest| rest.starts_with('/')),
        };
        if !inside {
            leaving.push((from.clone(), to.clone(), to_crate));
        }
    }
    if leaving.is_empty() {
        return Ok(Moves::none());
    }
    let tree = base_tree(root, base)?;
    let at = tree.root();
    let mut at_base: BTreeMap<Vec<String>, bool> = BTreeMap::new();
    let mut moved = Vec::new();
    for (from, to, to_crate) in leaving {
        let from_crate = crate_of(&at, &split(&from), &mut at_base);
        if from_crate != to_crate {
            moved.push(Moved { from, from_crate, to, to_crate });
        }
    }
    if moved.is_empty() {
        return Ok(Moves::none());
    }
    Ok(Moves::of(moved, &count_base(&at), now))
}

/// The cases of the move rule ([`Moves`]) through [`problems`] under `policy`, each site's
/// `what` being `what`, for a ratchet's selftest; and of the pieces under it, git's diff of a
/// rename read ([`since_of`]) and an archive written out (`untar`). Each case that fails is a
/// line of the result. A crate `a` had 5 sites at the base, 3 of them in `crates/a/src/m.rs`,
/// which moves whole to the crate `b`:
///   - moved unchanged: passes; the move taken away, `b`'s 3 are a rise from 0;
///   - moved and grown by one: refused, naming the file and its 1 over;
///   - the 3 moved out and one site added in `a`: refused, `a` may be 2;
///   - a new file (no rename) in a new crate with 2 sites: refused, as before;
///   - moved into a crate of `policy.at_zero` (when it has one): refused, held at 0.
pub fn move_cases<T: Clone>(policy: &Policy<'_>, what: T) -> Vec<String> {
    let mut failed = Vec::new();
    let hits = |path: &str, n: usize| -> Vec<Hit<T>> { (1..=n).map(|line| Hit { path: path.to_owned(), line, what: what.clone() }).collect() };
    let (from, to) = ("crates/a/src/m.rs", "crates/b/src/m.rs");
    let moved = |to: &str, to_crate: &str| vec![Moved { from: from.to_owned(), from_crate: "a".to_owned(), to: to.to_owned(), to_crate: to_crate.to_owned() }];
    let base = BTreeMap::from([("a".to_owned(), 5)]);
    let then: FileCounts<1> = BTreeMap::from([(from.to_owned(), [3])]);
    let named = |it: &Hit<T>| format!("{}:{}", it.path, it.line);
    let check = |counts: &Counts<T>, moves: &Moves<1>| -> Vec<String> {
        let rows: BTreeMap<String, usize> =
            counts.iter().filter(|(krate, _)| !policy.at_zero.contains(&krate.as_str())).map(|(krate, sites)| (krate.clone(), sites.len())).collect();
        problems(policy, counts, &rows, Some(&base), None, moves, named)
    };
    let moves_of = |counts: &Counts<T>, to: &str, to_crate: &str| Moves::of(moved(to, to_crate), &then, &by_file(counts, |_| 0));

    let counts = BTreeMap::from([("a".to_owned(), hits("crates/a/src/lib.rs", 2)), ("b".to_owned(), hits(to, 3))]);
    let said = check(&counts, &moves_of(&counts, to, "b"));
    if !said.is_empty() {
        failed.push(format!("a file moved whole from `a` to `b` unchanged is refused: {said:?}"));
    }
    let said = check(&counts, &Moves::none());
    if !said.iter().any(|it| it.contains("the row `b` is 3 and was 0 at the base")) {
        failed.push(format!("the move taken away, `b`'s 3 are not refused as a rise from 0: {said:?}"));
    }

    let counts = BTreeMap::from([("a".to_owned(), hits("crates/a/src/lib.rs", 2)), ("b".to_owned(), hits(to, 4))]);
    let said = check(&counts, &moves_of(&counts, to, "b"));
    if !said.iter().any(|it| it.contains("crates/b/src/m.rs, moved whole from `a` (crates/a/src/m.rs)") && it.contains("1 over")) {
        failed.push(format!("a file moved and grown by one is not refused by name: {said:?}"));
    }

    let counts = BTreeMap::from([("a".to_owned(), hits("crates/a/src/lib.rs", 3)), ("b".to_owned(), hits(to, 3))]);
    let said = check(&counts, &moves_of(&counts, to, "b"));
    if !said.iter().any(|it| it.contains("the row `a` is 3 and was 5 at the base") && it.contains("so it may be 2")) {
        failed.push(format!("a site added where a moved file left is not refused: {said:?}"));
    }

    let counts = BTreeMap::from([("a".to_owned(), hits("crates/a/src/lib.rs", 5)), ("b".to_owned(), hits("crates/b/src/new.rs", 2))]);
    let said = check(&counts, &Moves::none());
    if !said.iter().any(|it| it.contains("the row `b` is 2 and was 0 at the base")) {
        failed.push(format!("a new crate's new file with 2 sites is not refused: {said:?}"));
    }

    if let Some(zero) = policy.at_zero.first() {
        let into = format!("crates/{zero}/src/m.rs");
        let counts = BTreeMap::from([("a".to_owned(), hits("crates/a/src/lib.rs", 2)), ((*zero).to_owned(), hits(&into, 3))]);
        let said = check(&counts, &moves_of(&counts, &into, zero));
        if !said.iter().any(|it| it.contains(&format!("`{zero}` is held at 0"))) {
            failed.push(format!("a file moved into `{zero}`, held at 0, is not refused: {said:?}"));
        }
    }

    // git's diff of a file moved with one line changed, and of one moved unchanged.
    let diff = "diff --git a/crates/a/src/m.rs b/crates/b/src/m.rs\nsimilarity index 90%\nrename from crates/a/src/m.rs\n\
        rename to crates/b/src/m.rs\nindex 1..2 100644\n--- a/crates/a/src/m.rs\n+++ b/crates/b/src/m.rs\n@@ -4 +4 @@\n-old\n+new\n\
        diff --git a/crates/a/src/n.rs b/crates/c/src/n.rs\nsimilarity index 100%\nrename from crates/a/src/n.rs\nrename to crates/c/src/n.rs\n";
    let want = Since {
        added: BTreeMap::from([("crates/b/src/m.rs".to_owned(), BTreeSet::from([4]))]),
        renamed: vec![("crates/a/src/m.rs".to_owned(), "crates/b/src/m.rs".to_owned()), ("crates/a/src/n.rs".to_owned(), "crates/c/src/n.rs".to_owned())],
    };
    match since_of(diff) {
        Ok(found) if found == want => {}
        other => failed.push(format!("git's diff of two renames reads as {other:?}, not {want:?}")),
    }
    if !since_of("rename from \"crates/a\\tb.rs\"\n").is_err_and(|e| matches!(e, BaseError::Quoted { .. })) {
        failed.push("a path git quoted is not refused".to_owned());
    }

    // An archive as `git archive` writes one: a pax header giving the next entry's path, the
    // file, a ustar header with a prefix, and the end.
    let header = |name: &str, prefix: &str, kind: u8, size: usize| -> Vec<u8> {
        let mut block = vec![0u8; 512];
        block[..name.len()].copy_from_slice(name.as_bytes());
        let size = format!("{size:011o}");
        block[124..124 + size.len()].copy_from_slice(size.as_bytes());
        block[156] = kind;
        block[257..262].copy_from_slice(b"ustar");
        block[345..345 + prefix.len()].copy_from_slice(prefix.as_bytes());
        block
    };
    let padded = |data: &[u8]| -> Vec<u8> {
        let mut out = data.to_vec();
        out.resize(data.len().div_ceil(512) * 512, 0);
        out
    };
    // 31 bytes: "31 " 3, "path=" 5, the path 22, the newline 1.
    let record = "31 path=crates/long/src/lib.rs\n";
    let mut tar = header("pax_global_header", "", b'g', 0);
    tar.extend(header("PaxHeaders/x", "", b'x', record.len()));
    tar.extend(padded(record.as_bytes()));
    tar.extend(header("short", "", b'0', 3));
    tar.extend(padded(b"one"));
    tar.extend(header("lib.rs", "crates/b/src", b'0', 3));
    tar.extend(padded(b"two"));
    tar.extend(vec![0u8; 1024]);
    let read = BaseTree::new().map_err(|e| e.to_string()).and_then(|tree| {
        let path = tree.dir.join("t.tar");
        std::fs::write(&path, &tar).map_err(|e| e.to_string())?;
        untar(&path, &tree.dir.join("out"))?;
        let text = |at: &str| std::fs::read_to_string(tree.dir.join("out").join(at)).map_err(|e| format!("{at}: {e}"));
        Ok((text("crates/long/src/lib.rs")?, text("crates/b/src/lib.rs")?))
    });
    if read != Ok(("one".to_owned(), "two".to_owned())) {
        failed.push(format!("an archive's files read back as {read:?}"));
    }
    failed
}

/// What `base` says of the list `list`: its rows (none when it has no list, before the ratchet
/// began), and the tree against it under crates/ ([`Since`]).
pub fn at_base(root: &Path, base: &str, list: &str) -> Result<(Option<BTreeMap<String, usize>>, Since), BaseError> {
    let id = commit_id(root, base)?;
    let failed = |what: &'static str| move |why: String| BaseError::Git { base: base.to_owned(), what, why };
    let listed = git(root, &["--literal-pathspecs", "ls-tree", "--name-only", &id, "--", list]).map_err(failed("list its tree"))?;
    let rows = if listed.trim().is_empty() {
        None
    } else {
        let spec = format!("{id}:{list}");
        let text = git(root, &["cat-file", "blob", spec.as_str()]).map_err(failed("show the list"))?;
        Some(parse_rows(list, &text).map_err(|error| BaseError::List { base: base.to_owned(), error })?)
    };
    Ok((rows, since(root, &id)?))
}

/// How a ratchet's list is held: the list's path, what a site is (plural, for a message), what
/// to write instead and the rule, and the crates held at 0 whatever the list says.
pub struct Policy<'a> {
    pub list: &'a str,
    pub noun: &'a str,
    pub instead: &'a str,
    pub rule: &'a str,
    pub at_zero: &'a [&'a str],
}

/// What is wrong: `counts` the tree's sites by crate, `rows` the list's, `base_rows` the base's
/// list (when it had one), `added` the lines added since the base (when one was given),
/// `moves` the files moved whole between crates since it ([`Moves`]), and `named` a site as a
/// message names it. A crate with no row is held to 0; a crate of `policy.at_zero` is held to
/// 0 whatever its row, every site named, moved in or not.
pub fn problems<T>(
    policy: &Policy<'_>,
    counts: &BTreeMap<String, Vec<Hit<T>>>,
    rows: &BTreeMap<String, usize>,
    base_rows: Option<&BTreeMap<String, usize>>,
    added: Option<&BTreeMap<String, BTreeSet<usize>>>,
    moves: &Moves<1>,
    named: impl Fn(&Hit<T>) -> String,
) -> Vec<String> {
    let Policy { list, noun, instead, rule, at_zero } = policy;
    let mut out = Vec::new();
    let crates: BTreeSet<&String> = counts.keys().chain(rows.keys()).collect();
    for krate in crates {
        let sites = counts.get(krate).map_or(&[][..], Vec::as_slice);
        let now = sites.len();
        if at_zero.contains(&krate.as_str()) {
            if now > 0 {
                let each: Vec<String> = sites.iter().map(&named).collect();
                out.push(format!("`{krate}` is held at 0 {noun} and has {now}: {}: {instead} ({rule})", each.join(", ")));
            }
            if rows.contains_key(krate) {
                out.push(format!("{list}: `{krate}` is held at 0 and has no row: remove it"));
            }
            continue;
        }
        let row = rows.get(krate).copied();
        let held = row.unwrap_or(0);
        if now > held {
            let shown = match row {
                Some(_) => format!("its row's {held}"),
                None => "0, as a crate with no row is held".to_owned(),
            };
            let new = match added {
                Some(added) => {
                    let new: Vec<String> =
                        sites.iter().filter(|it| added.get(&it.path).is_some_and(|lines| lines.contains(&it.line))).map(&named).collect();
                    if new.is_empty() {
                        "none is on a line added since the base: a site moved in from another crate, or a file git does not track".to_owned()
                    } else {
                        format!("new: {}", new.join(", "))
                    }
                }
                None => "give `base`, the commit the change is against, to have the new ones named".to_owned(),
            };
            out.push(format!("`{krate}` has {now} {noun} outside tests, over {shown} in {list} ({new}): {instead} ({rule})"));
        } else if now < held {
            let lower = if now == 0 { "remove the row".to_owned() } else { format!("lower it to {now}") };
            out.push(format!("`{krate}` has {now} {noun} outside tests, under its row's {held} in {list}: {lower} (command `write`); the list only shrinks"));
        }
    }
    if let Some(base) = base_rows {
        let transfers = moves.transfers();
        let crates: BTreeSet<String> = rows.keys().cloned().chain(moves.crates()).filter(|it| !at_zero.contains(&it.as_str())).collect();
        for krate in &crates {
            let now = rows.get(krate).copied().unwrap_or(0);
            let then = base.get(krate).copied().unwrap_or(0);
            let transfer = transfers.get(krate.as_str()).map_or(Transfer::default(), |columns| columns[0]);
            out.extend(Moves::<1>::rise_with(transfer, list, krate, None, now, then, rule));
        }
        out.extend(moves.grown(list, &[], rule));
    }
    out
}

/// One run of a ratchet's `write` or `check`: the script, its policy and list header, the root,
/// which command, the base (for `check`), and the line that sums the tree up.
pub struct Run<'a> {
    pub script: &'a str,
    pub policy: &'a Policy<'a>,
    pub header: &'a str,
    pub root: &'a Path,
    pub write: bool,
    pub base: Option<&'a str>,
    pub summary: &'a str,
}

/// `write` and `check` of a ratchet over `counts`, as every one of them runs them: `write`
/// writes [`render`] to the list; `check` compares the list (and the base's, when `base` is
/// given, with the files moved between crates since it, `count` the ratchet's count of a
/// checkout run on the base's) and ends the process with status 1, every problem printed, when
/// one is found.
pub fn write_or_check<T>(
    run: &Run<'_>,
    counts: &BTreeMap<String, Vec<Hit<T>>>,
    named: impl Fn(&Hit<T>) -> String,
    count: impl FnOnce(&Path) -> Counts<T>,
) {
    let Run { script, policy, header, root, write, base, summary } = *run;
    let list = policy.list;
    let text = render(header, counts, policy.at_zero);
    if write {
        if let Err(e) = std::fs::write(root.join(list), &text) {
            fail(script, &format!("{list} is not written: {e}"));
        }
        println!("{script}: wrote {list}: {summary}");
        return;
    }
    let Some(listed) = crate::read_text(&root.join(list)) else {
        fail(script, &format!("{list} could not be read: every crate is held to its row there (command `write` makes it)"))
    };
    let rows = parse_rows(list, &listed).unwrap_or_else(|e| fail(script, &e.to_string()));
    let (base_rows, since, moves) = match base {
        Some(base) => {
            let (rows, since) = at_base(root, base, list).unwrap_or_else(|e| fail(script, &e.to_string()));
            let moves = match rows {
                Some(_) => moves_since(root, base, &since, &by_file(counts, |_| 0), |at| by_file(&count(at), |_| 0))
                    .unwrap_or_else(|e| fail(script, &e.to_string())),
                None => {
                    println!("{script}: {base} has no {list}: the list begins with this change, so no row is compared with the base");
                    Moves::none()
                }
            };
            (rows, Some(since), moves)
        }
        None => (None, None, Moves::none()),
    };
    let added = since.as_ref().map(|it| &it.added);
    let mut wrong = problems(policy, counts, &rows, base_rows.as_ref(), added, &moves, named);
    if wrong.is_empty() && listed != text {
        wrong.push(format!("{list} is not as command `write` writes it (its header, then a sorted `<crate><TAB><count>` row per crate with a site): run it"));
    }
    if !wrong.is_empty() {
        let lines: Vec<String> = wrong.iter().map(|w| format!("{script}: {w}")).collect();
        eprintln!("{}", lines.join("\n"));
        crate::exit(1);
    }
    println!("{script}: {summary}, each crate at its row in {list}");
}

#[cfg(test)]
mod tests;
